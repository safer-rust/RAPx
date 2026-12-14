//! Verification replay policies over the shared proof cache.

use super::conditional_ensures;
use crate::proof::replay::{CachedGoal, ProofGoal, VmCache as SharedCache};
use crate::vm::session::CleanupPolicy;
use rustc_hir::def_id::DefId;
use rustc_middle::{mir::Body, ty::TyCtxt};

/// Keep ordinary and conditional-ensures states isolated: they assume different facts.
pub(super) struct VmCache<'z3, 'tcx> {
    tcx: TyCtxt<'tcx>,
    pub(super) budget: super::TargetBudget,
    ordinary: SharedCache<'z3, 'tcx>,
    conditional: SharedCache<'z3, 'tcx>,
}

impl<'z3, 'tcx> VmCache<'z3, 'tcx> {
    pub(super) fn new(
        context: &'z3 z3::Context,
        tcx: TyCtxt<'tcx>,
        target: DefId,
        body: Option<&'tcx Body<'tcx>>,
        budget: super::TargetBudget,
    ) -> Self {
        Self {
            tcx,
            budget,
            ordinary: SharedCache::new(context, tcx, target, body),
            conditional: SharedCache::new(context, tcx, target, body),
        }
    }

    pub(super) fn states_for(&mut self, goal: ProofGoal<'tcx>) -> &CachedGoal<'z3, 'tcx> {
        self.ordinary.states_for(goal)
    }

    pub(super) fn conditional_states_for(
        &mut self,
        goal: ProofGoal<'tcx>,
    ) -> &CachedGoal<'z3, 'tcx> {
        let tcx = self.tcx;
        self.conditional.states_for_with(
            goal,
            |items, ends| conditional_ensures::chunk_ends(tcx, items, ends.into_iter()),
            |states, items| {
                conditional_ensures::execute_items(tcx, states, items, CleanupPolicy::NormalOnly)
            },
        )
    }
}
