//! Verification replay policies over the shared proof cache.

use super::conditional_ensures;
use crate::proof::replay::{CachedGoal, ProofGoal, VmCache as SharedCache};
use crate::vm::{VmExecutor, session::CleanupPolicy};
use rustc_hir::def_id::DefId;
use rustc_middle::{mir::Body, ty::TyCtxt};

/// Keep ordinary and conditional-ensures states isolated: they assume different facts.
pub(super) struct VmCache<'z3, 'tcx> {
    tcx: TyCtxt<'tcx>,
    pub(super) budget: super::TargetTimeBudget,
    ordinary: SharedCache<'z3, 'tcx>,
    conditional: SharedCache<'z3, 'tcx>,
}

impl<'z3, 'tcx> VmCache<'z3, 'tcx> {
    pub(super) fn new(
        context: &'z3 z3::Context,
        tcx: TyCtxt<'tcx>,
        target: DefId,
        body: Option<&'tcx Body<'tcx>>,
        budget: super::TargetTimeBudget,
    ) -> Self {
        Self {
            tcx,
            budget,
            ordinary: SharedCache::new(context, tcx, target, body),
            conditional: SharedCache::new(context, tcx, target, body),
        }
    }

    pub(super) fn states_for(&mut self, goal: ProofGoal<'tcx>) -> &CachedGoal<'z3, 'tcx> {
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

    pub(super) fn conditional_states_for(
        &mut self,
        goal: ProofGoal<'tcx>,
    ) -> &CachedGoal<'z3, 'tcx> {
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
