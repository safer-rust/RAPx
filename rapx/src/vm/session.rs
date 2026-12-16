//! Fixed execution policy and target shared by VM consumers.

use rustc_hir::def_id::DefId;
use rustc_middle::{mir::Body, ty::TyCtxt};

use crate::contract::Property;

use super::{VmExecutor, constructor_policy::ConstructorMirMode};

/// Whether replay retains the selected unwind cleanup successor of a call.
#[derive(Clone, Copy)]
pub(crate) enum CleanupPolicy {
    NormalOnly,
    RetainSelected,
}

/// Initialization choices, kept explicit rather than inferred from a checker.
#[derive(Clone, Copy)]
pub(crate) struct ExecutionPolicy {
    pub constructors: ConstructorMirMode,
    pub memory_events: bool,
}

/// One target and Z3 context. Caches associated with a session must never be
/// reused with a different target, instantiated body, or initialization policy.
pub(crate) struct VmSession<'tcx> {
    tcx: TyCtxt<'tcx>,
    target: DefId,
    body: Option<&'tcx Body<'tcx>>,
    policy: ExecutionPolicy,
}

impl<'tcx> VmSession<'tcx> {
    pub(crate) fn new(
        tcx: TyCtxt<'tcx>,
        target: DefId,
        body: Option<&'tcx Body<'tcx>>,
        policy: ExecutionPolicy,
    ) -> Self {
        Self {
            tcx,
            target,
            body,
            policy,
        }
    }

    /// Initialize parameters and explicitly supplied assumptions. Failed
    /// assumption modeling remains visible in the returned state's status.
    pub(crate) fn initial_state(&self, entry_facts: &[Property<'tcx>]) -> VmExecutor<'tcx> {
        let mut state = VmExecutor::new(self.tcx, self.target, self.body, self.policy.constructors);
        if self.policy.memory_events {
            state.enable_memory_events();
        }
        state.init_parameters();
        state.assume_required_const_alignments();
        for property in entry_facts {
            if !state.execution_status().can_continue() {
                break;
            }
            state.assert_contract_fact(property);
        }
        state
    }
}
