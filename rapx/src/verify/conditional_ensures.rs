//! Entry conditions on `ensures` at call sites. Boolean return guards are
//! already part of the exit formula and need no pre-call replay.
//!
//! The VM adds a callee's `ensures` as facts after every call. A conditional
//! `ensures` (`#[rapx::ensures(Q if P)]`) needs a check first: `Q` becomes
//! a fact only if `P` holds on the caller's state before the call. The VM can
//! only add facts, and checking a property needs [`PropertyChecker`], so this
//! check runs here while verify replays a path.
//!
//! Checking premises during a replay is costly, so verify first replays a
//! goal without them, and replays it with them only when a property is left
//! unproved (see `function_verifier/proof.rs`). Conditional `ensures` only add
//! facts, so this second replay can prove more, but never less.

use rustc_hir::def_id::DefId;
use rustc_middle::mir::{Local, TerminatorKind};
use rustc_middle::ty::TyCtxt;

use crate::{
    analysis::path::CallArg,
    compat::{FxHashMap, GenericArgsRef, MirTerminatorExt as _},
    contract::{
        Property,
        place::CallArgBinding,
        registry::{EnsuresClause, get_call_ensures},
    },
    vm::{RelevantItem, VmExecutor, call_arg_binding},
};

use crate::proof::{cache::PropertyCache, checker::PropertyChecker};
use crate::vm::{outcome::ExecutionOutcome, session::CleanupPolicy};

use super::{
    checkpoint::{Checkpoint, CheckpointKind, collect_unsafe_callsites},
    function_verifier::FunctionVerifier,
};

/// Replay `items` like [`VmExecutor::execute_items`], and add the conditional
/// `ensures` of each call whose premise is proved before the call.
pub(crate) fn execute_items<'tcx>(
    tcx: TyCtxt<'tcx>,
    states: Vec<VmExecutor<'tcx>>,
    items: &[RelevantItem<'tcx>],
    cleanup: CleanupPolicy,
    budget: crate::limit::TargetTimeBudget,
) -> ExecutionOutcome<'tcx> {
    let mut replay = ConditionalReplay {
        tcx,
        checkpoints: FxHashMap::default(),
    };
    ExecutionOutcome::new(replay.run(states, items, cleanup, budget))
}

/// The conditional `ensures` clauses of a call to `callee`. Its unconditional
/// ones are added by the VM itself.
fn conditional_clauses<'tcx>(tcx: TyCtxt<'tcx>, callee: DefId) -> Vec<EnsuresClause<'tcx>> {
    get_call_ensures(tcx, callee)
        .into_iter()
        .filter(EnsuresClause::has_entry_premise)
        .collect()
}

/// Whether `items` replay a call with conditional `ensures`.
pub(crate) fn has_conditional_call<'tcx>(tcx: TyCtxt<'tcx>, items: &[RelevantItem<'tcx>]) -> bool {
    items.iter().any(|item| {
        let callee = match item {
            RelevantItem::CalleeEntry { callee, .. } => Some(*callee),
            RelevantItem::Terminator { def_id, block, .. } if tcx.is_mir_available(*def_id) => {
                match &tcx.optimized_mir(*def_id).basic_blocks[*block]
                    .rapx_terminator()
                    .kind
                {
                    TerminatorKind::Call { func, .. } => func.const_fn_def().map(|(id, _)| id),
                    _ => None,
                }
            }
            _ => None,
        };
        callee.is_some_and(|callee| !conditional_clauses(tcx, callee).is_empty())
    })
}

/// The chunk boundaries among `ends` that do not split an inlined call with
/// conditional `ensures`. Its premise is checked at the `CalleeEntry` and its
/// facts are added at the `CalleeExit`, so one chunk must replay both.
pub(crate) fn chunk_ends<'tcx>(
    tcx: TyCtxt<'tcx>,
    items: &[RelevantItem<'tcx>],
    ends: impl Iterator<Item = usize>,
) -> Vec<usize> {
    let mut inside = vec![false; items.len() + 1];
    for (entry, item) in items.iter().enumerate() {
        let RelevantItem::CalleeEntry { callee, .. } = item else {
            continue;
        };
        if conditional_clauses(tcx, *callee).is_empty() {
            continue;
        }
        let exit = matching_exit(items, entry).map_or(items.len(), |(exit, _)| exit);
        inside[entry + 1..=exit].fill(true);
    }
    ends.filter(|end| !inside[*end]).collect()
}

/// A call to a callee with conditional `ensures`, starting at one replay item.
struct CallWithConditionalEnsures<'tcx> {
    site: CallSite<'tcx>,
    clauses: Vec<EnsuresClause<'tcx>>,
    /// The generic arguments of the call, which instantiate the types in its
    /// contract, such as `Self::Output`, as for its unconditional `ensures`.
    /// The VM keeps none for an inlined call.
    generic_args: Option<GenericArgsRef<'tcx>>,
    /// The caller local receiving the result, if the call returns within the
    /// replayed items.
    destination: Option<Local>,
    /// One past the last item that runs the call.
    end: usize,
}

/// Direct calls carry their own query operands. Inlined calls have only
/// argument bindings and must recover their checkpoint by destination.
enum CallSite<'tcx> {
    Direct(Checkpoint<'tcx>),
    Inlined(Vec<CallArg>),
}

struct ConditionalReplay<'tcx> {
    tcx: TyCtxt<'tcx>,
    /// Unsafe call checkpoints of each function body, collected on demand.
    checkpoints: FxHashMap<DefId, Vec<Checkpoint<'tcx>>>,
}

impl<'tcx> ConditionalReplay<'tcx> {
    fn run(
        &mut self,
        mut states: Vec<VmExecutor<'tcx>>,
        items: &[RelevantItem<'tcx>],
        cleanup: CleanupPolicy,
        budget: crate::limit::TargetTimeBudget,
    ) -> Vec<VmExecutor<'tcx>> {
        let mut start = 0;
        let mut index = 0;
        while index < items.len() {
            if budget.expired() {
                // The ordinary replay below marks the unprocessed suffix.
                break;
            }
            let Some(call) = states
                .first()
                .and_then(|state| self.conditional_call(state, items, index))
            else {
                index += 1;
                continue;
            };
            states = VmExecutor::execute_items_with_budget(
                states,
                &items[start..index],
                cleanup,
                Some(budget),
            )
            .into_states();
            let mut next = Vec::new();
            for mut state in states {
                if budget.expired() {
                    state.stop_for_timeout();
                }
                if !state.execution_status().can_continue() {
                    next.push(state);
                    continue;
                }
                let facts = match call.destination {
                    Some(_) => self.proved_facts(&state, &call),
                    None => Vec::new(),
                };
                let bindings = call_bindings(&state, &call.site);
                let after = VmExecutor::execute_items_with_budget(
                    vec![state],
                    &items[index..=index],
                    cleanup,
                    Some(budget),
                )
                .into_states();
                let mut after = self.run(after, &items[index + 1..call.end], cleanup, budget);
                if !budget.expired()
                    && let Some(destination) = call.destination
                {
                    for state in &mut after {
                        if !state.execution_status().can_continue() {
                            continue;
                        }
                        // A fact that cannot be bound is left out, as one
                        // whose premise is unproved.
                        for fact in &facts {
                            state.assert_call_fact(
                                fact.clone(),
                                call.generic_args,
                                &bindings,
                                destination,
                            );
                        }
                    }
                }
                next.extend(after.into_iter().flat_map(VmExecutor::into_alternatives));
            }
            states = next;
            start = call.end;
            index = call.end;
        }
        VmExecutor::execute_items_with_budget(states, &items[start..], cleanup, Some(budget))
            .into_states()
    }

    /// The conditional call starting at `items[index]`. `state` is only used
    /// to read MIR bodies, so it need not have reached `index` yet.
    fn conditional_call(
        &self,
        state: &VmExecutor<'tcx>,
        items: &[RelevantItem<'tcx>],
        index: usize,
    ) -> Option<CallWithConditionalEnsures<'tcx>> {
        match &items[index] {
            RelevantItem::Terminator {
                def_id,
                block,
                switch_succ,
                ..
            } => {
                let body = state.body_for(*def_id);
                let TerminatorKind::Call {
                    func,
                    args,
                    destination,
                    target,
                    ..
                } = &body.basic_blocks[*block].rapx_terminator().kind
                else {
                    return None;
                };
                let (callee, generic_args) = func.const_fn_def()?;
                let clauses = conditional_clauses(self.tcx, callee);
                if clauses.is_empty() {
                    return None;
                }
                // A call that unwinds or diverges does not return, so it promises nothing.
                let returns = target.is_some()
                    && switch_succ.is_none_or(|succ| Some(succ) == *target)
                    && destination.projection.is_empty();
                Some(CallWithConditionalEnsures {
                    // Even safe methods need a query context for the premise. This
                    // temporary checkpoint never becomes an unsafe obligation.
                    site: CallSite::Direct(Checkpoint {
                        caller: *def_id,
                        callee: Some(callee),
                        block: *block,
                        stmt_index: body.basic_blocks[*block].statements.len(),
                        args: args.iter().map(|arg| arg.node.clone()).collect(),
                        destination: Some(destination.local),
                        kind: CheckpointKind::UnsafeCall,
                        is_mut_ref: false,
                        requires: Vec::new(),
                    }),
                    clauses,
                    generic_args: Some(generic_args),
                    destination: returns.then_some(destination.local),
                    end: index + 1,
                })
            }
            RelevantItem::CalleeEntry { callee, args, .. } => {
                let clauses = conditional_clauses(self.tcx, *callee);
                if clauses.is_empty() {
                    return None;
                }
                let exit = matching_exit(items, index);
                Some(CallWithConditionalEnsures {
                    site: CallSite::Inlined(args.clone()),
                    clauses,
                    generic_args: None,
                    destination: exit.map(|(_, dest)| dest),
                    end: exit.map_or(items.len(), |(exit, _)| exit + 1),
                })
            }
            _ => None,
        }
    }

    /// The `ensures` of the clauses whose premise is proved on `state`, just
    /// before the call.
    fn proved_facts(
        &mut self,
        state: &VmExecutor<'tcx>,
        call: &CallWithConditionalEnsures<'tcx>,
    ) -> Vec<Property<'tcx>> {
        let inlined;
        let checkpoint = match &call.site {
            CallSite::Direct(checkpoint) => checkpoint,
            CallSite::Inlined(_) => {
                let Some(checkpoint) = self.checkpoint(call, state.current_def_id()) else {
                    return Vec::new();
                };
                inlined = checkpoint;
                &inlined
            }
        };
        let mut facts = Vec::new();
        // Every premise is checked on this one state, so they share its queries.
        let checks = PropertyCache::default();
        for clause in &call.clauses {
            let proved = clause.site.premise.iter().all(|premise| {
                let premise = FunctionVerifier::bind_property_to_checkpoint(premise, checkpoint);
                PropertyChecker::default()
                    .check(
                        state,
                        &checkpoint.query_context(self.tcx),
                        &premise,
                        &checks,
                    )
                    .is_proved()
            });
            if !proved {
                continue;
            }
            facts.extend(clause.properties.iter().cloned());
        }
        facts
    }

    /// The unsafe call checkpoint of `call` in its caller. An inlined call is
    /// matched by its destination; when that is ambiguous, no checkpoint is
    /// used and the premise counts as unproved.
    fn checkpoint(
        &mut self,
        call: &CallWithConditionalEnsures<'tcx>,
        caller: DefId,
    ) -> Option<Checkpoint<'tcx>> {
        let tcx = self.tcx;
        let checkpoints = self
            .checkpoints
            .entry(caller)
            .or_insert_with(|| collect_unsafe_callsites(tcx, caller));
        let mut matches = checkpoints.iter().filter(|checkpoint| {
            checkpoint.kind == CheckpointKind::UnsafeCall
                && checkpoint.destination == call.destination
        });
        let checkpoint = matches.next()?;
        matches.next().is_none().then(|| checkpoint.clone())
    }
}

/// Bind the call's arguments for its callee contract.
fn call_bindings<'tcx>(state: &VmExecutor<'tcx>, site: &CallSite<'tcx>) -> Vec<CallArgBinding> {
    match site {
        CallSite::Direct(checkpoint) => checkpoint
            .args
            .iter()
            .map(|arg| call_arg_binding(arg, &state.value_of_operand(arg)))
            .collect(),
        CallSite::Inlined(args) => args
            .iter()
            .map(|arg| match arg {
                CallArg::Local(local) => CallArgBinding::Local(Local::from_usize(*local)),
                CallArg::Literal(value) => CallArgBinding::Literal(*value),
                _ => CallArgBinding::Unknown,
            })
            .collect(),
    }
}

/// The `CalleeExit` matching the `CalleeEntry` at `entry`, with its destination.
fn matching_exit(items: &[RelevantItem<'_>], entry: usize) -> Option<(usize, Local)> {
    let mut depth = 0usize;
    for (index, item) in items.iter().enumerate().skip(entry) {
        match item {
            RelevantItem::CalleeEntry { .. } => depth += 1,
            RelevantItem::CalleeExit { dest } => {
                depth -= 1;
                if depth == 0 {
                    return Some((index, Local::from_usize(*dest)));
                }
            }
            _ => {}
        }
    }
    None
}
