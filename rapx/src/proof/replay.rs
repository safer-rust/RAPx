//! Cached symbolic states for sliced proof goals.

use rustc_hir::def_id::DefId;
use rustc_middle::{mir::Body, ty::TyCtxt};
use std::rc::Rc;

use super::cache::PropertyCache;

use crate::compat::FxHashMap;
use crate::contract::Property;
use crate::limit::{VM_CACHE_MAX_ENTRIES, VM_PREFIX_STRIDE};
use crate::vm::{
    VmExecutor,
    constructor_policy::ConstructorMirMode,
    outcome::ExecutionOutcome,
    prefix_cache::{PrefixItemKey as GoalItemKey, PrefixStateCache, item_keys},
    session::{CleanupPolicy, ExecutionPolicy, VmSession},
};

use crate::vm::RelevantItem;

/// Sliced MIR items and the contract facts assumed before execution.
#[derive(Clone)]
pub(crate) struct ProofGoal<'tcx> {
    pub(crate) items: Vec<RelevantItem<'tcx>>,
    pub(crate) entry_facts: Vec<Property<'tcx>>,
}

/// Symbolic states shared by properties that retain the same MIR and entry facts.
pub(crate) struct VmCache<'z3, 'tcx> {
    session: VmSession<'z3, 'tcx>,
    /// Shared prefixes with node IDs and VM states, keyed by parent node and next MIR chunk.
    prefixes: PrefixStateCache<'z3, 'tcx>,
    /// Requested proof prefixes, including incomplete outcomes, and query caches.
    states: FxHashMap<Vec<GoalItemKey<'tcx>>, CachedGoal<'z3, 'tcx>>,
}

pub(crate) struct CachedGoal<'z3, 'tcx> {
    outcome: Rc<ExecutionOutcome<'z3, 'tcx>>,
    checks: Vec<PropertyCache<'z3>>,
}

impl<'z3, 'tcx> CachedGoal<'z3, 'tcx> {
    pub(crate) fn new(outcome: Rc<ExecutionOutcome<'z3, 'tcx>>) -> Self {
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
    pub(crate) fn iter(
        &self,
    ) -> impl Iterator<Item = (&VmExecutor<'z3, 'tcx>, &PropertyCache<'z3>)> {
        self.outcome.states().iter().zip(&self.checks)
    }
}

impl<'z3, 'tcx> VmCache<'z3, 'tcx> {
    pub(crate) fn new(
        context: &'z3 z3::Context,
        tcx: TyCtxt<'tcx>,
        target: DefId,
        body: Option<&'tcx Body<'tcx>>,
    ) -> Self {
        Self {
            session: VmSession::new(
                context,
                tcx,
                target,
                body,
                ExecutionPolicy {
                    constructors: ConstructorMirMode::Default,
                    memory_events: false,
                },
            ),
            prefixes: PrefixStateCache::new(),
            states: FxHashMap::default(),
        }
    }

    pub(crate) fn states_for(&mut self, goal: ProofGoal<'tcx>) -> &CachedGoal<'z3, 'tcx> {
        self.states_for_with(
            goal,
            |_, ends| ends,
            |states, items| VmExecutor::execute_items(states, items, CleanupPolicy::NormalOnly),
        )
    }

    /// Replay with a caller-owned strategy. The strategy must remain fixed for
    /// this cache's lifetime; use separate caches for different assumptions.
    pub(crate) fn states_for_with(
        &mut self,
        goal: ProofGoal<'tcx>,
        boundaries: impl FnOnce(&[RelevantItem<'tcx>], Vec<usize>) -> Vec<usize>,
        execute: impl FnMut(
            Vec<VmExecutor<'z3, 'tcx>>,
            &[RelevantItem<'tcx>],
        ) -> ExecutionOutcome<'z3, 'tcx>,
    ) -> &CachedGoal<'z3, 'tcx> {
        // Keep entry facts in the cache key; the remaining keys correspond to MIR items.
        let mut key = vec![GoalItemKey::EntryFacts(goal.entry_facts.clone())];
        key.extend(item_keys(&goal.items));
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
            || vec![session.initial_state(&goal.entry_facts)],
            execute,
        );
        self.states.insert(key.clone(), CachedGoal::new(outcome));
        self.states.get(&key).unwrap()
    }
}
