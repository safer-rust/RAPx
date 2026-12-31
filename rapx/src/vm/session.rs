//! Fixed execution policy and target shared by VM consumers.

use rustc_hir::def_id::DefId;
use rustc_middle::{
    mir::{Body, ConstOperand, Location, visit::Visitor},
    ty::TyCtxt,
};

use crate::{compat::FxHashSet, contract::Property, util::mir_scan};

use super::{VmExecutor, constructor_policy::ConstructorMirMode, recursive::SummaryCache};

/// Whether replay retains the selected unwind cleanup successor of a call.
#[derive(Clone, Copy)]
pub(crate) enum CleanupPolicy {
    NormalOnly,
    RetainSelected,
}

/// Limits for consumers that require bounded inline exploration.
#[derive(Clone, Copy)]
pub(crate) struct InlineBudget {
    pub max_mir_items: usize,
    pub solver_timeout_ms: u32,
}

/// A fixed execution policy. Recording events does not select an inline budget.
#[derive(Clone, Copy, Default)]
pub(crate) struct ExecutionPolicy {
    pub constructors: ConstructorMirMode,
    pub memory_events: bool,
    pub inline_budget: Option<InlineBudget>,
    pub recursive_summaries: bool,
}

impl ExecutionPolicy {
    /// Numerical proofs can replace pure recursive calls with proven facts.
    pub(crate) const PROOF: Self = Self {
        constructors: ConstructorMirMode::Default,
        memory_events: false,
        inline_budget: None,
        recursive_summaries: true,
    };
}

/// One target and Z3 context. Caches associated with a session must never be
/// reused with a different target, instantiated body, or initialization policy.
pub(crate) struct VmSession<'tcx> {
    tcx: TyCtxt<'tcx>,
    target: DefId,
    body: Option<&'tcx Body<'tcx>>,
    policy: ExecutionPolicy,
    recursive: Option<SummaryCache>,
    mutable_statics: FxHashSet<DefId>,
    snapshot_inputs: bool,
}

impl<'tcx> VmSession<'tcx> {
    pub(crate) fn new(
        tcx: TyCtxt<'tcx>,
        target: DefId,
        body: Option<&'tcx Body<'tcx>>,
        policy: ExecutionPolicy,
    ) -> Self {
        let mut statics = MutableStatics {
            tcx,
            definitions: FxHashSet::default(),
        };
        if let Some(body) = body.or_else(|| {
            tcx.is_mir_available(target)
                .then(|| tcx.optimized_mir(target))
        }) {
            statics.visit_body(body);
        }
        Self {
            tcx,
            target,
            body,
            policy,
            recursive: policy.recursive_summaries.then(SummaryCache::default),
            mutable_statics: statics.definitions,
            snapshot_inputs: target.as_local().is_some_and(|id| {
                crate::util::mir_utils::has_contract_attr(tcx, id, "rust_ensures")
            }),
        }
    }

    /// Initialize parameters and explicitly supplied assumptions. Failed
    /// assumption modeling remains visible in the returned states' status.
    /// Every alternative of an assumed disjunction starts in its own state.
    pub(crate) fn initial_states(&self, entry_facts: &[Property<'tcx>]) -> Vec<VmExecutor<'tcx>> {
        let mut state = VmExecutor::new(self.tcx, self.target, self.body, self.policy);
        state.path_state.constraints.recursive = self.recursive.clone();
        state.init_parameters();
        // A checkpoint can query the constant address before executing the
        // assignment or call that mentions it.
        for &def_id in &self.mutable_statics {
            state.materialize_mutable_static(def_id);
        }
        state.assume_required_const_alignments();
        for property in entry_facts {
            if !state.execution_status().can_continue() {
                break;
            }
            state.assert_contract_fact(property);
        }
        if self.snapshot_inputs {
            state.for_each_alternative(|state| {
                state.path_state.constraints.predicate_inputs = state
                    .frame_body()
                    .args_iter()
                    .map(|local| state.local_value(local).cloned())
                    .collect();
            });
        }
        state.into_alternatives()
    }
}

struct MutableStatics<'tcx> {
    tcx: TyCtxt<'tcx>,
    definitions: FxHashSet<DefId>,
}

impl<'tcx> Visitor<'tcx> for MutableStatics<'tcx> {
    fn visit_const_operand(&mut self, operand: &ConstOperand<'tcx>, _: Location) {
        if let Some((def_id, _)) = mir_scan::static_pointer(self.tcx, operand)
            && self.tcx.is_mutable_static(def_id)
            && !self.tcx.is_foreign_item(def_id)
        {
            self.definitions.insert(def_id);
        }
    }
}
