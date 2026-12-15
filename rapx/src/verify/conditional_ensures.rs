//! Conditional `ensures` at call sites.
//!
//! The VM adds a callee's `ensures` as facts after every call. A conditional
//! `ensures` (`#[rapx::ensures(Q, when = P)]`) needs a check first: `Q` becomes
//! a fact only if `P` holds on the caller's state before the call. The VM can
//! only add facts, and checking a property needs [`PropertyChecker`], so this
//! check runs here while verify replays a path.
//!
//! Checking premises during a replay is costly, so verify first replays a
//! goal without them, and replays it with them only when a property is left
//! unproved (see `function_verifier/proof.rs`). Conditional `ensures` only add
//! facts, so this second replay can prove more, but never less.

use rustc_hir::def_id::DefId;
use rustc_middle::mir::{BasicBlock, Local, Operand, TerminatorKind};
use rustc_middle::ty::TyCtxt;

use crate::{
    analysis::path::CallArg,
    compat::{FxHashMap, GenericArgsRef, MirTerminatorExt as _},
    contract::{
        Property,
        ensures::{EnsuresClause, get_call_ensures},
        place::CallArgBinding,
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
/// `ensures` of each call whose `when` is proved before the call.
pub(crate) fn execute_items<'z3, 'tcx>(
    tcx: TyCtxt<'tcx>,
    states: Vec<VmExecutor<'z3, 'tcx>>,
    items: &[RelevantItem<'tcx>],
    cleanup: CleanupPolicy,
    budget: crate::limit::TargetTimeBudget,
) -> ExecutionOutcome<'z3, 'tcx> {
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
        .filter(EnsuresClause::is_conditional)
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
    site: CallSite,
    clauses: Vec<EnsuresClause<'tcx>>,
    /// The generic arguments of the call, which instantiate the types in its
    /// contract, such as `Self::Output`, as for its unconditional `ensures`.
    /// The VM keeps none for an inlined call.
    generic_args: Option<GenericArgsRef<'tcx>>,
    args: CallArgs<'tcx>,
    /// The caller local receiving the result, if the call returns within the
    /// replayed items.
    destination: Option<Local>,
    /// One past the last item that runs the call.
    end: usize,
}

/// How to find the call's checkpoint in the caller.
enum CallSite {
    /// A call kept as a terminator item.
    Block { caller: DefId, block: BasicBlock },
    /// An inlined call: the replay items keep no terminator, so the call is
    /// found by the local it writes in the current function.
    Destination,
}

enum CallArgs<'tcx> {
    Operands(Vec<Operand<'tcx>>),
    Inlined(Vec<CallArg>),
}

struct ConditionalReplay<'tcx> {
    tcx: TyCtxt<'tcx>,
    /// Unsafe call checkpoints of each function body, collected on demand.
    checkpoints: FxHashMap<DefId, Vec<Checkpoint<'tcx>>>,
}

impl<'tcx> ConditionalReplay<'tcx> {
    fn run<'z3>(
        &mut self,
        mut states: Vec<VmExecutor<'z3, 'tcx>>,
        items: &[RelevantItem<'tcx>],
        cleanup: CleanupPolicy,
        budget: crate::limit::TargetTimeBudget,
    ) -> Vec<VmExecutor<'z3, 'tcx>> {
        let mut start = 0;
        let mut index = 0;
        while index < items.len() {
            if budget.expired() {
                return Vec::new();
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
            for state in states {
                if budget.expired() {
                    return Vec::new();
                }
                let facts = match call.destination {
                    Some(_) => self.proved_facts(&state, &call),
                    None => Vec::new(),
                };
                let bindings = call_bindings(&state, &call.args);
                let after = VmExecutor::execute_items_with_budget(
                    vec![state],
                    &items[index..=index],
                    cleanup,
                    Some(budget),
                )
                .into_states();
                let mut after = self.run(after, &items[index + 1..call.end], cleanup, budget);
                if budget.expired() {
                    return Vec::new();
                }
                if let Some(destination) = call.destination {
                    for state in &mut after {
                        if state.diagnostics().is_unsupported() {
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
                next.extend(after);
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
    fn conditional_call<'z3>(
        &self,
        state: &VmExecutor<'z3, 'tcx>,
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
                    site: CallSite::Block {
                        caller: *def_id,
                        block: *block,
                    },
                    clauses,
                    generic_args: Some(generic_args),
                    args: CallArgs::Operands(args.iter().map(|arg| arg.node.clone()).collect()),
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
                    site: CallSite::Destination,
                    clauses,
                    generic_args: None,
                    args: CallArgs::Inlined(args.clone()),
                    destination: exit.map(|(_, dest)| dest),
                    end: exit.map_or(items.len(), |(exit, _)| exit + 1),
                })
            }
            _ => None,
        }
    }

    /// The `ensures` of the clauses whose `when` is proved on `state`, just
    /// before the call.
    fn proved_facts<'z3>(
        &mut self,
        state: &VmExecutor<'z3, 'tcx>,
        call: &CallWithConditionalEnsures<'tcx>,
    ) -> Vec<Property<'tcx>> {
        // The premise is checked like a precondition of the call, so it needs
        // the call's checkpoint. Only unsafe calls have one; `ensures` are
        // written on unsafe trait methods and foreign functions, whose calls
        // are unsafe.
        let caller = match call.site {
            CallSite::Block { caller, .. } => caller,
            CallSite::Destination => state.current_def_id(),
        };
        let Some(checkpoint) = self.checkpoint(call, caller) else {
            return Vec::new();
        };
        let mut facts = Vec::new();
        // Every premise is checked on this one state, so they share its queries.
        let checks = PropertyCache::default();
        for clause in &call.clauses {
            let proved = clause.when.iter().all(|premise| {
                let premise = FunctionVerifier::bind_property_to_checkpoint(premise, &checkpoint);
                PropertyChecker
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
            facts.extend(clause.ensures.iter().cloned());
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
                && match call.site {
                    CallSite::Block { block, .. } => checkpoint.block == block,
                    CallSite::Destination => checkpoint.destination == call.destination,
                }
        });
        let checkpoint = matches.next()?;
        matches.next().is_none().then(|| checkpoint.clone())
    }
}

/// Bind the call's arguments for its callee contract.
fn call_bindings<'z3, 'tcx>(
    state: &VmExecutor<'z3, 'tcx>,
    args: &CallArgs<'tcx>,
) -> Vec<CallArgBinding> {
    match args {
        CallArgs::Operands(operands) => operands
            .iter()
            .map(|arg| call_arg_binding(arg, &state.value_of_operand(arg)))
            .collect(),
        CallArgs::Inlined(args) => args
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
