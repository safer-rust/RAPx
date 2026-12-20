//! Verification replay policies over the shared proof cache.

use super::{conditional_ensures, loops::contract::LoopProofStatuses};
use crate::compat::FxHashMap;
use crate::proof::replay::{CachedGoal, ProofGoal, VmCache as SharedCache};
use crate::vm::prefix_cache::{PrefixItemKey, item_keys};
use crate::vm::{VmExecutor, session::CleanupPolicy};
use rustc_hir::def_id::DefId;
use rustc_middle::{
    mir::{BasicBlock, Body},
    ty::TyCtxt,
};

/// Keep states with different assumptions in separate caches for this target.
pub(super) struct VmCache<'tcx> {
    tcx: TyCtxt<'tcx>,
    pub(super) budget: super::TargetTimeBudget,
    pub(super) loop_proofs: LoopProofStatuses,
    pub(super) assumed_range_invariant: bool,
    ordinary: SharedCache<'tcx>,
    conditional: SharedCache<'tcx>,
    ranges: FxHashMap<(BasicBlock, Vec<PrefixItemKey<'tcx>>), Option<CachedGoal<'tcx>>>,
}

impl<'tcx> VmCache<'tcx> {
    pub(super) fn new(
        tcx: TyCtxt<'tcx>,
        target: DefId,
        body: Option<&'tcx Body<'tcx>>,
        budget: super::TargetTimeBudget,
    ) -> Self {
        Self {
            tcx,
            budget,
            loop_proofs: LoopProofStatuses::default(),
            assumed_range_invariant: false,
            ordinary: SharedCache::new(tcx, target, body),
            conditional: SharedCache::new(tcx, target, body),
            ranges: FxHashMap::default(),
        }
    }

    pub(super) fn states_for(&mut self, goal: ProofGoal<'tcx>) -> &CachedGoal<'tcx> {
        let budget = self.budget;
        self.ordinary.states_for_with(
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

    /// Repeat depths revisit the same first iteration. Reuse its symbolic
    /// replay only for the same header, entry assumptions and retained MIR.
    pub(super) fn range_states_for(
        &mut self,
        header: BasicBlock,
        goal: &ProofGoal<'tcx>,
        replay: impl FnOnce(&mut Self) -> Option<CachedGoal<'tcx>>,
    ) -> Option<&CachedGoal<'tcx>> {
        let mut items = vec![PrefixItemKey::EntryFacts(goal.entry_facts.clone())];
        items.extend(item_keys(&goal.items));
        let key = (header, items);
        if !self.ranges.contains_key(&key) {
            if self.ranges.len() >= crate::limit::VM_CACHE_MAX_ENTRIES {
                self.ranges.clear();
            }
            let states = replay(self);
            self.ranges.insert(key.clone(), states);
        }
        self.ranges.get(&key)?.as_ref()
    }

    pub(super) fn conditional_states_for(&mut self, goal: ProofGoal<'tcx>) -> &CachedGoal<'tcx> {
        let tcx = self.tcx;
        let budget = self.budget;
        self.conditional.states_for_with(
            goal,
            |items, ends| conditional_ensures::chunk_ends(tcx, items, ends.into_iter()),
            |states, items| {
                conditional_ensures::execute_items(
                    tcx,
                    states,
                    items,
                    CleanupPolicy::NormalOnly,
                    budget,
                )
            },
        )
    }
}
