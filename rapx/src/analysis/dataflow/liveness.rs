//! MIR local liveness and use queries.

use crate::compat::MirTerminatorExt as _;
use crate::util::mir_utils::rvalue_any_place_matching;
use rustc_hir::def_id::DefId;
use rustc_middle::mir::{BasicBlock, Local, Operand, Place, StatementKind, TerminatorKind};
use rustc_middle::ty::TyCtxt;
use std::collections::HashSet;

/// Estimate live locals at a MIR location by scanning blocks in reverse
/// postorder. Parameters and moves are handled according to the caller's
/// policy. This does not compute a fixed point over predecessor states.
pub(crate) fn live_locals_at(
    tcx: TyCtxt<'_>,
    caller: DefId,
    call_block: BasicBlock,
    stmt_index: usize,
    seed_params: bool,
    track_moves: bool,
) -> HashSet<Local> {
    let body = tcx.optimized_mir(caller);
    // Parameters (`_1..=arg_count`) are live on entry and have no explicit
    // `StorageLive`; seed them so a `&self`/`String`/`Box` parameter is treated
    // as live until its `StorageDead`.
    let mut live: HashSet<Local> = if seed_params {
        (1..=body.arg_count).map(Local::from_usize).collect()
    } else {
        HashSet::new()
    };
    for (block, data) in rustc_middle::mir::traversal::reverse_postorder(body) {
        let reached = block == call_block;
        for (i, statement) in data.statements.iter().enumerate() {
            if reached && i >= stmt_index {
                break;
            }
            match &statement.kind {
                StatementKind::StorageLive(local) => {
                    live.insert(*local);
                }
                StatementKind::StorageDead(local) => {
                    live.remove(local);
                }
                StatementKind::Assign(assign) if track_moves => {
                    // A move out of a local (`std::mem::forget(data)` inlined as
                    // `_x = move data`) consumes it even without a `StorageDead`.
                    let (_, rvalue) = &**assign;
                    if let rustc_middle::mir::Rvalue::Use(operand, ..) = rvalue
                        && let Operand::Move(place) = operand
                    {
                        live.remove(&place.local);
                    }
                }
                _ => {}
            }
        }
        if reached {
            break;
        }
        // A call that *moves* a local out (`Box::into_raw(value)`) consumes it,
        // even though its `StorageDead` may only appear at the end of the body.
        if track_moves && let TerminatorKind::Call { args, .. } = &data.rapx_terminator().kind {
            for arg in args {
                if let Operand::Move(place) = &arg.node {
                    live.remove(&place.local);
                }
            }
        }
    }
    live
}

pub(crate) fn statement_uses_any_local(
    statement: &rustc_middle::mir::Statement<'_>,
    matches: impl Fn(Local) -> bool,
) -> bool {
    let StatementKind::Assign(assign) = &statement.kind else {
        return false;
    };
    let (target, rvalue) = assign.as_ref();
    (!target.projection.is_empty() && matches(target.local))
        || rvalue_any_place_matching(rvalue, &mut |place| matches(place.local))
}

pub(crate) fn terminator_uses_any_local(
    terminator: &TerminatorKind<'_>,
    matches: impl Fn(Local) -> bool,
) -> bool {
    terminator_uses_place(terminator, |place| matches(place.local))
}

fn terminator_uses_place<'tcx>(
    terminator: &TerminatorKind<'tcx>,
    matches: impl Fn(&Place<'tcx>) -> bool,
) -> bool {
    match terminator {
        TerminatorKind::Call { args, .. } => args.iter().any(|arg| match &arg.node {
            Operand::Copy(place) | Operand::Move(place) => matches(place),
            Operand::Constant(_) => false,
            Operand::RuntimeChecks(_) => false,
        }),
        TerminatorKind::SwitchInt { discr, .. } | TerminatorKind::Assert { cond: discr, .. } => {
            match discr {
                Operand::Copy(place) | Operand::Move(place) => matches(place),
                Operand::Constant(_) => false,
                Operand::RuntimeChecks(_) => false,
            }
        }
        TerminatorKind::Drop { place, .. } => matches(place),
        _ => false,
    }
}
