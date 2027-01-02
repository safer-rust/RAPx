//! MIR local liveness and use queries.

use crate::compat::MirTerminatorExt as _;
use crate::util::mir_utils::rvalue_any_place_matching;
use rustc_hir::def_id::DefId;
use rustc_middle::mir::{
    BasicBlock, Local, Location, Operand, Place, START_BLOCK, StatementKind, TerminatorKind,
    visit::Visitor,
};
use rustc_middle::ty::TyCtxt;
use std::collections::{HashSet, VecDeque};

/// A partial move leaves other fields of the owner available.
struct Moves<'a>(&'a mut HashSet<Local>);

impl<'tcx> Visitor<'tcx> for Moves<'_> {
    fn visit_operand(&mut self, operand: &Operand<'tcx>, _: Location) {
        if let Operand::Move(place) = operand
            && let Some(local) = place.as_local()
        {
            self.0.remove(&local);
        }
    }
}

/// Locals that may still be live immediately before the requested location.
/// Join predecessor states by union, including backedges to the query block.
pub(crate) fn live_locals_at(
    tcx: TyCtxt<'_>,
    caller: DefId,
    call_block: BasicBlock,
    stmt_index: usize,
    seed_params: bool,
    track_moves: bool,
) -> HashSet<Local> {
    let body = tcx.optimized_mir(caller);
    let mut entry = HashSet::new();
    if seed_params {
        entry.extend(body.args_iter());
    }
    let mut entries = vec![None; body.basic_blocks.len()];
    entries[START_BLOCK.as_usize()] = Some(entry);
    let mut work = VecDeque::from([START_BLOCK]);
    let mut result = HashSet::new();
    while let Some(block) = work.pop_front() {
        let data = &body.basic_blocks[block];
        let mut live = entries[block.as_usize()].as_ref().unwrap().clone();
        for (i, statement) in data.statements.iter().enumerate() {
            if block == call_block && i == stmt_index {
                result.clone_from(&live);
            }
            match &statement.kind {
                // Storage exists before initialization. On unwind a call's
                // destination may never receive a value.
                StatementKind::StorageLive(local) if track_moves => {
                    live.remove(local);
                }
                StatementKind::StorageLive(local) => {
                    live.insert(*local);
                }
                StatementKind::StorageDead(local) => {
                    live.remove(local);
                }
                StatementKind::Assign(assign) if track_moves => {
                    let (target, value) = assign.as_ref();
                    Moves(&mut live).visit_rvalue(
                        value,
                        Location {
                            block,
                            statement_index: i,
                        },
                    );
                    if let Some(local) = target.as_local() {
                        live.insert(local);
                    }
                }
                _ => {}
            }
        }
        if block == call_block && stmt_index >= data.statements.len() {
            result.clone_from(&live);
        }
        let term = data.rapx_terminator();
        if track_moves {
            Moves(&mut live).visit_terminator(term, body.terminator_loc(block));
            if let TerminatorKind::Drop { place, .. } = &term.kind
                && let Some(local) = place.as_local()
            {
                live.remove(&local);
            }
        }
        for successor in term.successors() {
            let entry = &mut entries[successor.as_usize()];
            let first = entry.is_none();
            let state = entry.get_or_insert_with(HashSet::new);
            let before = state.len();
            state.extend(&live);
            // A call only initializes its destination on normal return.
            if track_moves
                && let TerminatorKind::Call {
                    destination,
                    target: Some(target),
                    ..
                } = &term.kind
                && *target == successor
                && let Some(local) = destination.as_local()
            {
                state.insert(local);
            }
            if first || state.len() != before {
                work.push_back(successor);
            }
        }
    }
    result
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
        TerminatorKind::Call { args, .. } | TerminatorKind::TailCall { args, .. } => {
            args.iter().any(|arg| match &arg.node {
                Operand::Copy(place) | Operand::Move(place) => matches(place),
                Operand::Constant(_) => false,
                Operand::RuntimeChecks(_) => false,
            })
        }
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

pub(crate) fn stable_input(
    body: &rustc_middle::mir::Body<'_>,
    bindings: &crate::util::mir_utils::LocalBindings,
    mut local: Local,
) -> Option<Local> {
    use super::pointer_flow::{LocalSource, local_source};
    for _ in 0..body.local_decls.len() {
        if !bindings.is_stable(local, &[]) {
            return None;
        }
        if (1..=body.arg_count).contains(&local.as_usize()) {
            return Some(local);
        }
        let LocalSource::Copy(src) = local_source(body, local)? else {
            return None;
        };
        local = src;
    }
    None
}

/// Resolve reborrows on the actual path, including path-dependent assignments.
pub(crate) fn borrowed_slot(
    body: &rustc_middle::mir::Body<'_>,
    mut local: Local,
    prefix: impl DoubleEndedIterator<Item = BasicBlock>,
) -> Option<Local> {
    use rustc_middle::mir::{ProjectionElem, Rvalue};
    for block in prefix.rev() {
        for stmt in body.basic_blocks[block].statements.iter().rev() {
            let StatementKind::Assign(assign) = &stmt.kind else {
                continue;
            };
            if assign.0.as_local() != Some(local) {
                continue;
            }
            local = match &assign.1 {
                Rvalue::Ref(_, _, p) if p.projection.is_empty() => return Some(p.local),
                Rvalue::Ref(_, _, p)
                    if matches!(p.projection.as_slice(), [ProjectionElem::Deref]) =>
                {
                    p.local
                }
                Rvalue::Use(Operand::Copy(p) | Operand::Move(p), _) => p.as_local()?,
                _ => return None,
            };
        }
    }
    (1..=body.arg_count)
        .contains(&local.as_usize())
        .then_some(local)
}

/// A whole assignment replaces the binding only after its inputs are read.
pub(crate) fn first_slot_access<B>(
    body: &rustc_middle::mir::Body<'_>,
    slot: Local,
    suffix: impl Iterator<Item = (usize, BasicBlock)>,
    mut from: usize,
    condition: B,
) -> Option<(usize, usize, safety_tags::spec::AccessEvent<B>)> {
    use safety_tags::spec::AccessEvent::{Read, Reinitialize};
    let mut suffix = suffix.peekable();
    while let Some((position, block)) = suffix.next() {
        let data = &body.basic_blocks[block];
        for (i, stmt) in data.statements.iter().enumerate().skip(from) {
            if statement_uses_any_local(stmt, |l| l == slot) {
                return Some((position, i, Read(condition)));
            }
            if matches!(&stmt.kind, StatementKind::StorageLive(l) | StatementKind::StorageDead(l) if *l==slot)
            {
                return None;
            }
            if matches!(&stmt.kind, StatementKind::Assign(a) if a.0.as_local() == Some(slot)) {
                return Some((position, i, Reinitialize(condition)));
            }
        }
        from = 0;
        let term = &data.rapx_terminator().kind;
        let end = data.statements.len();
        if terminator_uses_any_local(term, |l| l == slot) {
            return Some((position, end, Read(condition)));
        }
        if let TerminatorKind::Call {
            destination,
            target: Some(target),
            ..
        } = term
            && destination.local == slot
            && suffix.peek().is_some_and(|(_, next)| next == target)
        {
            return Some((
                position,
                end,
                if destination.projection.is_empty() {
                    Reinitialize(condition)
                } else {
                    Read(condition)
                },
            ));
        }
    }
    None
}
