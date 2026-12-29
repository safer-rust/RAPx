//! Trace returned values read through raw pointers to call arguments.

use std::collections::HashSet;

use rustc_hir::def_id::DefId;
use rustc_middle::{
    mir::{Body, Local, Operand, ProjectionElem, RETURN_PLACE, Rvalue, Statement, StatementKind},
    ty::{TyCtxt, TyKind},
};

#[cfg(not(rapx_ty_kind_ref))]
use crate::compat::TyKindRef as _;
use crate::compat::{FxHashMap, FxHashSet};
use crate::def_ids::diagnostic_api;
use crate::util::mir_utils;

use crate::analysis::dataflow::pointer_flow;

/// Argument supplying the pointer read to produce the return value.
pub(crate) fn read_source_arg(tcx: TyCtxt<'_>, callee: DefId) -> Option<usize> {
    if diagnostic_api::is_ptr_read(tcx, callee) {
        return Some(0);
    }
    if !tcx.is_mir_available(callee) {
        return None;
    }
    let body = tcx.optimized_mir(callee);
    let mut source = None;
    for block in body.basic_blocks.iter() {
        for statement in &block.statements {
            let StatementKind::Assign(assign) = &statement.kind else {
                continue;
            };
            let (destination, value) = &**assign;
            if destination.local != RETURN_PLACE || !destination.projection.is_empty() {
                continue;
            }
            let Rvalue::Use(Operand::Copy(place), _) = value else {
                return None;
            };
            if !matches!(place.projection.first(), Some(ProjectionElem::Deref))
                || !matches!(body.local_decls[place.local].ty.kind(), TyKind::RawPtr(..))
            {
                return None;
            }
            let candidate = pointer_flow::trace_source_arg(
                tcx,
                body,
                place.local,
                &mut HashSet::new(),
                crate::limit::POINTER_SOURCE_DEPTH,
            )?;
            if source.is_some_and(|previous| previous != candidate) {
                return None;
            }
            source = Some(candidate);
        }
    }
    source
}

/// First read in each block reachable through stable shared copies of a
/// view argument, and whether these reads cover all referent accesses.
pub(crate) fn slice_read_blocks<'tcx>(
    tcx: TyCtxt<'tcx>,
    callee: DefId,
    body: &Body<'tcx>,
    view_args: &[usize],
) -> (FxHashMap<usize, usize>, bool) {
    let bindings = mir_utils::LocalBindings::collect(body);
    let mut copies: FxHashMap<Local, Vec<Local>> = FxHashMap::default();
    for statement in body.basic_blocks.iter().flat_map(|bb| &bb.statements) {
        if let Some((src, dst)) = shared_ref_copy(tcx, body, statement) {
            copies.entry(src).or_default().push(dst);
        }
    }

    let mut views = FxHashSet::default();
    let mut pending: Vec<_> = body
        .args_iter()
        .enumerate()
        .filter_map(|(i, arg)| view_args.contains(&i).then_some(arg))
        .collect();
    while let Some(local) = pending.pop() {
        if bindings.is_stable(local, &[])
            && matches!(
                body.local_decls[local].ty.kind_ref(),
                TyKind::Ref(_, _, rustc_middle::ty::Mutability::Not)
            )
            && views.insert(local)
            && let Some(children) = copies.get(&local)
        {
            pending.extend(children);
        }
    }

    let reads_view = |stmt: &Statement<'tcx>| {
        slice_read_base(tcx, body, stmt).is_some_and(|base| views.contains(&base))
    };
    let blocks = body
        .basic_blocks
        .iter_enumerated()
        .filter_map(|(block, data)| {
            data.statements
                .iter()
                .position(reads_view)
                .map(|stmt| (block.as_usize(), stmt))
        })
        .collect();
    let covered = crate::analysis::dataflow::mir_effects::referent_access_is_covered(
        tcx,
        callee,
        body,
        &|stmt| reads_view(stmt) || shared_ref_copy(tcx, body, stmt).is_some(),
    );
    (blocks, covered)
}

fn slice_read_base<'tcx>(
    tcx: TyCtxt<'tcx>,
    body: &Body<'tcx>,
    statement: &Statement<'tcx>,
) -> Option<Local> {
    let StatementKind::Assign(assign) = &statement.kind else {
        return None;
    };
    if assign.0.as_local().is_none() {
        return None;
    }
    let Rvalue::Use(Operand::Copy(place), ..) = &assign.1 else {
        return None;
    };
    let (prefix, ProjectionElem::Index(_) | ProjectionElem::ConstantIndex { .. }) =
        place.as_ref().last_projection()?
    else {
        return None;
    };
    if !matches!(prefix.ty(body, tcx).ty.kind(), TyKind::Slice(..))
        || !matches!(prefix.projection, [ProjectionElem::Deref])
    {
        return None;
    }

    Some(place.local)
}

/// A shared reference copied without indexing into any referent.
fn shared_ref_copy<'tcx>(
    tcx: TyCtxt<'tcx>,
    body: &Body<'tcx>,
    statement: &Statement<'tcx>,
) -> Option<(Local, Local)> {
    let StatementKind::Assign(assign) = &statement.kind else {
        return None;
    };
    let local = assign.0.as_local()?;
    let shared = |ty: rustc_middle::ty::Ty<'tcx>| {
        matches!(
            ty.kind_ref(),
            TyKind::Ref(_, _, rustc_middle::ty::Mutability::Not)
        )
    };
    let source = match &assign.1 {
        Rvalue::Use(Operand::Copy(source), ..) | Rvalue::CopyForDeref(source) => source,
        _ => return None,
    };
    (shared(body.local_decls[local].ty)
        && source.iter_projections().all(|(prefix, projection)| {
            matches!(projection, ProjectionElem::Deref) && shared(prefix.ty(body, tcx).ty)
        }))
    .then_some((source.local, local))
}
