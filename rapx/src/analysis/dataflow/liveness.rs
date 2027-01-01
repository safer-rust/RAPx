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

/// A later use must refer to the current binding. Stop at a whole-local
/// definition and kill a call result only on the normal edge.
pub(crate) fn used_after(
    body: &rustc_middle::mir::Body<'_>,
    start: BasicBlock,
    statement: Option<usize>,
    locals: &HashSet<Local>,
) -> bool {
    let guards = std::cell::LazyCell::new(|| switch_guards(body, start));
    for &local in locals {
        let mut seen = HashSet::new();
        let mut stack = vec![(start, statement.map(|i| i + 1))];
        'visit: while let Some((block, from)) = stack.pop() {
            let data = &body.basic_blocks[block];
            let term = data.rapx_terminator();
            if let Some(from) = from {
                if !seen.insert((block, from)) {
                    continue;
                }
                let Some(rest) = data.statements.get(from..) else {
                    return true;
                };
                for stmt in rest {
                    if statement_uses_any_local(stmt, |l| l == local) {
                        return true;
                    }
                    match &stmt.kind {
                        StatementKind::Assign(a) if a.0.as_local() == Some(local) => {
                            continue 'visit;
                        }
                        StatementKind::StorageDead(l) | StatementKind::StorageLive(l)
                            if *l == local =>
                        {
                            continue 'visit;
                        }
                        _ => {}
                    }
                }
                if terminator_uses_any_local(&term.kind, |l| l == local) {
                    return true;
                }
            }
            if matches!(term.kind, TerminatorKind::SwitchInt { .. })
                && let Some(&next) = guards.get(&block)
            {
                stack.push((next, Some(0)));
                continue;
            }
            for next in term.successors() {
                if let TerminatorKind::Call {
                    target: Some(t),
                    destination,
                    ..
                } = &term.kind
                    && *t == next
                    && destination.as_local() == Some(local)
                {
                    continue;
                }
                stack.push((next, Some(0)));
            }
        }
    }
    false
}

/// A switch edge dominating the access fixes the outcome of a later
/// identical test of the same immutable input, even through MIR copies.
fn switch_guards(
    body: &rustc_middle::mir::Body<'_>,
    access: BasicBlock,
) -> std::collections::HashMap<BasicBlock, BasicBlock> {
    use super::pointer_flow::{LocalSource, local_source};
    let bindings = crate::util::mir_utils::LocalBindings::collect(body);
    let input = |mut local: Local| {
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
    };
    let mut fixed = std::collections::HashMap::new();
    let mut switches = Vec::new();
    let dom = body.basic_blocks.dominators();
    for (bb, data) in rustc_middle::mir::traversal::reverse_postorder(body) {
        let TerminatorKind::SwitchInt { discr, targets } = &data.rapx_terminator().kind else {
            continue;
        };
        let Some(arg) = discr.place().and_then(|p| p.as_local()).and_then(input) else {
            continue;
        };
        let key = (
            arg,
            targets.iter().map(|(value, _)| value).collect::<Vec<_>>(),
        );
        switches.push((bb, key.clone(), targets));
        for (i, &arm) in targets.all_targets().iter().enumerate() {
            if arm != START_BLOCK
                && body.basic_blocks.predecessors()[arm].as_slice() == [bb]
                && dom.dominates(arm, access)
                && targets
                    .all_targets()
                    .iter()
                    .filter(|&&bb| bb == arm)
                    .count()
                    == 1
            {
                fixed.insert(key, i);
                break;
            }
        }
    }
    switches
        .into_iter()
        .filter_map(|(bb, key, targets)| Some((bb, targets.all_targets()[*fixed.get(&key)?])))
        .collect()
}
