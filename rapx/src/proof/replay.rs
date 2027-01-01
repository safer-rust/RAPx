//! Cached symbolic states for sliced proof goals.

use rustc_hir::def_id::DefId;
use rustc_middle::{mir::Body, ty::TyCtxt};
use std::rc::Rc;

use super::cache::PropertyCache;

use crate::compat::FxHashMap;
use crate::contract::Property;
use crate::limit::{TargetTimeBudget, VM_CACHE_MAX_ENTRIES, VM_PREFIX_STRIDE};
use crate::vm::{
    VmExecutor,
    outcome::ExecutionOutcome,
    prefix_cache::{PrefixItemKey as GoalItemKey, PrefixStateCache, item_keys},
    session::{CleanupPolicy, VmSession},
};

use crate::vm::RelevantItem;

/// Sliced MIR items and the contract facts assumed before execution.
#[derive(Clone)]
pub(crate) struct ProofGoal<'tcx> {
    pub(crate) items: Vec<RelevantItem<'tcx>>,
    pub(crate) entry_facts: Vec<Property<'tcx>>,
}

impl<'tcx> ProofGoal<'tcx> {
    /// The same MIR under different entry assumptions must never share states.
    pub(crate) fn key(&self) -> Vec<GoalItemKey<'tcx>> {
        let mut key = Vec::with_capacity(self.items.len() + 1);
        key.push(GoalItemKey::EntryFacts(self.entry_facts.clone()));
        key.extend(item_keys(&self.items));
        key
    }
}

/// Symbolic states shared by properties that retain the same MIR and entry facts.
pub(crate) struct VmCache<'tcx> {
    pub(crate) budget: TargetTimeBudget,
    session: VmSession<'tcx>,
    /// Shared prefixes with node IDs and VM states, keyed by parent node and next MIR chunk.
    prefixes: PrefixStateCache<'tcx>,
    /// Requested proof prefixes, including incomplete outcomes, and query caches.
    states: FxHashMap<Vec<GoalItemKey<'tcx>>, CachedGoal<'tcx>>,
}

pub(crate) struct CachedGoal<'tcx> {
    outcome: Rc<ExecutionOutcome<'tcx>>,
    checks: Vec<PropertyCache>,
}

impl<'tcx> CachedGoal<'tcx> {
    pub(crate) fn new(outcome: Rc<ExecutionOutcome<'tcx>>) -> Self {
        let checks = outcome
            .states()
            .iter()
            .map(|_| PropertyCache::default())
            .collect();
        Self { outcome, checks }
    }

    pub(crate) fn is_empty(&self) -> bool {
        self.outcome.states().is_empty()
    }

    /// Every surviving state, including incomplete states, paired with its query cache.
    pub(crate) fn iter(&self) -> impl Iterator<Item = (&VmExecutor<'tcx>, &PropertyCache)> {
        self.outcome.states().iter().zip(&self.checks)
    }
}

impl<'tcx> VmCache<'tcx> {
    pub(crate) fn new(tcx: TyCtxt<'tcx>, target: DefId, body: Option<&'tcx Body<'tcx>>) -> Self {
        Self::with_budget(tcx, target, body, TargetTimeBudget::new(0))
    }

    pub(crate) fn with_budget(
        tcx: TyCtxt<'tcx>,
        target: DefId,
        body: Option<&'tcx Body<'tcx>>,
        budget: TargetTimeBudget,
    ) -> Self {
        Self {
            budget,
            session: VmSession::new(tcx, target, body, crate::proof::execution_policy()),
            prefixes: PrefixStateCache::new(),
            states: FxHashMap::default(),
        }
    }

    pub(crate) fn states_for(&mut self, goal: ProofGoal<'tcx>) -> &CachedGoal<'tcx> {
        let budget = self.budget;
        self.states_for_with(
            goal,
            |_, ends| ends,
            |states, items| {
                VmExecutor::execute_items_with_budget(
                    states,
                    items,
                    CleanupPolicy::NormalOnly,
                    Some(budget),
                )
            },
        )
    }

    /// Replay with a caller-owned strategy. The strategy must remain fixed for
    /// this cache's lifetime; use separate caches for different assumptions.
    pub(crate) fn states_for_with(
        &mut self,
        goal: ProofGoal<'tcx>,
        boundaries: impl FnOnce(&[RelevantItem<'tcx>], Vec<usize>) -> Vec<usize>,
        execute: impl FnMut(Vec<VmExecutor<'tcx>>, &[RelevantItem<'tcx>]) -> ExecutionOutcome<'tcx>,
    ) -> &CachedGoal<'tcx> {
        let key = goal.key();
        if self.states.contains_key(&key) {
            return self.states.get(&key).unwrap();
        }
        if self.states.len() >= VM_CACHE_MAX_ENTRIES {
            self.states.clear();
        }
        let chunk_ends = (VM_PREFIX_STRIDE..goal.items.len())
            .step_by(VM_PREFIX_STRIDE)
            .collect::<Vec<_>>();
        let chunk_ends = boundaries(&goal.items, chunk_ends);
        let session = &self.session;
        let outcome = self.prefixes.states_for(
            key[0].clone(),
            &goal.items,
            &chunk_ends,
            || session.initial_states(&goal.entry_facts),
            execute,
        );
        self.states
            .entry(key)
            .or_insert_with(|| CachedGoal::new(outcome))
    }
}
