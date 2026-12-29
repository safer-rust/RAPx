//! Trace returned values read through raw pointers to call arguments.

use std::collections::HashSet;

use rustc_hir::def_id::DefId;
use rustc_middle::{
    mir::{Body, Local, Operand, ProjectionElem, RETURN_PLACE, Rvalue, Statement, StatementKind},
    ty::{TyCtxt, TyKind},
};

#[cfg(not(rapx_ty_kind_ref))]
use crate::compat::TyKindRef as _;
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

/// Identify the argument behind a direct slice element read into a local.
pub(crate) fn slice_element_read_arg<'tcx>(
    tcx: TyCtxt<'tcx>,
    body: &Body<'tcx>,
    statement: &Statement<'tcx>,
    bindings: &mir_utils::LocalBindings,
) -> Option<usize> {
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

    let mut local = place.local;
    // Only follow stable copies of shared references, including loads through
    // other shared references. A mutable slot could point elsewhere by the read.
    for _ in 0..5 {
        if !bindings.is_stable(local, &[])
            || !matches!(
                body.local_decls[local].ty.kind_ref(),
                TyKind::Ref(_, _, rustc_middle::ty::Mutability::Not)
            )
        {
            return None;
        }
        if let Some(arg) = mir_utils::arg_of_local(local, body.arg_count) {
            return Some(arg);
        }
        local = shared_ref_copy_source(tcx, body, local)?;
    }
    None
}

fn shared_ref_copy_source<'tcx>(
    tcx: TyCtxt<'tcx>,
    body: &Body<'tcx>,
    local: Local,
) -> Option<Local> {
    body.basic_blocks
        .iter()
        .flat_map(|block| &block.statements)
        .find_map(|statement| {
            let StatementKind::Assign(assign) = &statement.kind else {
                return None;
            };
            if assign.0.as_local() != Some(local) {
                return None;
            }
            shared_ref_copy(tcx, body, statement).map(|source| source.local)
        })
}

/// A shared reference copied without indexing into any referent.
pub(crate) fn shared_ref_copy<'tcx>(
    tcx: TyCtxt<'tcx>,
    body: &Body<'tcx>,
    statement: &Statement<'tcx>,
) -> Option<rustc_middle::mir::Place<'tcx>> {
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
    .then_some(*source)
}
