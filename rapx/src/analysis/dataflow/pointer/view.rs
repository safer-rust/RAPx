//! Track possible view bindings separately from proven address derivations.
use super::{effect::pointer_result_source_arg, flow::return_reference_source_arg};
use crate::analysis::dataflow::mir_effects::call_uses_only_argument_storage;
use crate::compat::MirTerminatorExt as _;
use crate::util::mir_utils::{self, operand_mir_place};
use rustc_hir::def_id::DefId;
use rustc_middle::mir::{
    BasicBlock, Body, Local, Operand, Place, ProjectionElem, Rvalue, StatementKind, TerminatorKind,
};
use rustc_middle::ty::{TyCtxt, TyKind};
use std::collections::HashSet;

/// Track whole-local replacement. Writing through a reference keeps its binding.
pub(crate) fn transfer<'tcx>(
    body: &Body<'tcx>,
    statement: &StatementKind<'tcx>,
    locals: &mut HashSet<Local>,
) {
    match statement {
        StatementKind::StorageLive(l) | StatementKind::StorageDead(l) => {
            locals.remove(l);
        }
        StatementKind::Assign(assign) => {
            let Some(dest) = assign.0.as_local() else {
                return;
            };
            if view_address_source(body, &assign.0, &assign.1, true)
                .is_some_and(|src| locals.contains(&src))
            {
                locals.insert(dest);
            } else {
                locals.remove(&dest);
            }
        }
        _ => {}
    }
}

/// Join possible views at block entry. Calls update their destination only on
/// the normal edge. A fresh invocation in a loop seeds the same view again.
pub(crate) fn view_entries<'tcx>(
    tcx: TyCtxt<'tcx>,
    body: &Body<'tcx>,
    start: BasicBlock,
    view: Local,
    extra: impl Fn(&TerminatorKind<'tcx>) -> bool,
) -> Vec<HashSet<Local>> {
    let mut entries = vec![HashSet::new(); body.basic_blocks.len()];
    let mut work = Vec::new();
    let term = body.basic_blocks[start].rapx_terminator();
    for next in term.successors() {
        if matches!(term.kind, TerminatorKind::Call { target, .. } if target != Some(next)) {
            continue;
        }
        entries[next.as_usize()].insert(view);
        work.push(next);
    }
    while let Some(block) = work.pop() {
        let data = &body.basic_blocks[block];
        let mut locals = entries[block.as_usize()].clone();
        for stmt in &data.statements {
            transfer(body, &stmt.kind, &mut locals);
        }
        let term = data.rapx_terminator();
        for next in term.successors() {
            let mut out = locals.clone();
            if let TerminatorKind::Call {
                func,
                args,
                target: Some(target),
                destination,
                ..
            } = &term.kind
                && *target == next
                && let Some(dest) = destination.as_local()
            {
                out.remove(&dest);
                let ty = body.local_decls[dest].ty;
                let returns_view = || {
                    if !ty.is_ref() {
                        return false;
                    }
                    let source = mir_utils::dep_callee_def_id(func)
                        .and_then(|id| return_reference_source_arg(tcx, id));
                    args.iter().enumerate().any(|(i, arg)| {
                        let Some(src) = arg.node.place().and_then(|p| p.as_local()) else {
                            return false;
                        };
                        if !locals.contains(&src) {
                            return false;
                        }
                        if let Some(index) = source {
                            return index == i;
                        }
                        // If MIR is opaque an optional payload may still escape.
                        matches!(body.local_decls[src].ty.kind(), TyKind::Adt(adt, params)
                            if crate::def_ids::diagnostic_api::is_option(tcx, adt.did())
                                && params.type_at(0) == ty)
                    })
                };
                if block == start || extra(&term.kind) || returns_view() {
                    out.insert(dest);
                }
            }
            let entry = &mut entries[next.as_usize()];
            let before = entry.len();
            entry.extend(out);
            if entry.len() != before {
                work.push(next);
            }
        }
    }
    entries
}

fn view_address_source<'tcx>(
    body: &Body<'tcx>,
    target: &Place<'tcx>,
    rvalue: &Rvalue<'tcx>,
    allow_payload: bool,
) -> Option<Local> {
    let target = target.as_local()?;
    if !matches!(
        body.local_decls[target].ty.kind(),
        TyKind::Ref(..) | TyKind::RawPtr(..)
    ) {
        return None;
    }
    let source = match rvalue {
        Rvalue::BinaryOp(rustc_middle::mir::BinOp::Offset, args) => operand_mir_place(&args.0),
        _ => mir_utils::rvalue_source_place(rvalue),
    };
    let source = source?;
    let derives_address = match rvalue {
        Rvalue::Ref(..) | Rvalue::RawPtr(..) => {
            matches!(source.projection.as_slice(), [ProjectionElem::Deref, rest @ ..]
                if !rest.contains(&ProjectionElem::Deref))
        }
        _ => {
            source.projection.is_empty()
                || allow_payload
                    && matches!(
                        source.projection.as_slice(),
                        [ProjectionElem::Downcast(..), ProjectionElem::Field(..)]
                    )
        }
    };
    derives_address.then_some(source.local)
}

/// Track addresses derived from this view through stable MIR locals.
pub(crate) fn view_derived_locals<'tcx>(
    tcx: TyCtxt<'tcx>,
    caller: DefId,
    body: &Body<'tcx>,
    view: Local,
) -> HashSet<Local> {
    let bindings = mir_utils::LocalBindings::collect(body);
    let stable = |local: Local| bindings.is_stable(local, &[]);
    if !stable(view) {
        return HashSet::new();
    }

    let mut derived: HashSet<_> = [view].into_iter().collect();
    loop {
        let before = derived.len();
        for data in body.basic_blocks.iter() {
            for statement in &data.statements {
                let StatementKind::Assign(assign) = &statement.kind else {
                    continue;
                };
                let Some(dest) = assign.0.as_local().filter(|&local| stable(local)) else {
                    continue;
                };
                if !matches!(
                    assign.1,
                    Rvalue::Use(..)
                        | Rvalue::Cast(rustc_middle::mir::CastKind::PtrToPtr, ..)
                        | Rvalue::Ref(..)
                        | Rvalue::RawPtr(..)
                        | Rvalue::BinaryOp(rustc_middle::mir::BinOp::Offset, _)
                ) {
                    continue;
                }
                let source = view_address_source(body, &assign.0, &assign.1, false);
                if source.is_some_and(|source| derived.contains(&source)) {
                    derived.insert(dest);
                }
            }
            let terminator = &data.rapx_terminator().kind;
            if let TerminatorKind::Call { destination, .. } = terminator
                && let Some(dest) = destination.as_local().filter(|&local| stable(local))
                && view_call_source(tcx, caller, body, terminator, |local| {
                    derived.contains(&local)
                })
                .is_some()
            {
                derived.insert(dest);
            }
        }
        if derived.len() == before {
            return derived;
        }
    }
}

pub(crate) fn view_call_source<'tcx>(
    tcx: TyCtxt<'tcx>,
    caller: DefId,
    body: &Body<'tcx>,
    terminator: &TerminatorKind<'tcx>,
    is_view: impl Fn(Local) -> bool,
) -> Option<Local> {
    let TerminatorKind::Call { func, args, .. } = terminator else {
        return None;
    };
    let local_arg = |arg: &Operand<'tcx>| operand_mir_place(arg).and_then(|place| place.as_local());
    if !args
        .iter()
        .any(|arg| local_arg(&arg.node).is_some_and(&is_view))
    {
        return None;
    }
    let callee = mir_utils::dep_callee_def_id(func)?;
    let index = pointer_result_source_arg(tcx, callee)?;
    let source = local_arg(&args.get(index)?.node)?;
    (is_view(source)
        && args.iter().enumerate().all(|(arg_index, arg)| {
            let ty = arg.node.ty(body, tcx);
            arg_index == index || ty.is_integral() || ty.is_bool()
        })
        && call_uses_only_argument_storage(tcx, caller, func, args, true))
    .then_some(source)
}
