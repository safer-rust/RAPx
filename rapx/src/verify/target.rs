//! Collection of verification targets and their contract obligations.
//!
//! [`VerifyTargetCollector`] walks the current crate in targeted or scan mode.
//! It collects function checkpoints, their required contracts, invariants, and
//! obligations from unsafe trait implementations.

mod builder;
mod contracts;
mod display;
mod instances;

use super::{
    checkpoint::Checkpoint,
    config::{VerifyConfig, VerifyMode},
    path::CalleeBodies,
    trait_ensurance::{
        MarkerTraitKind, TraitEnsurance, TraitEnsuranceKind, build_marker_trait_obligations,
    },
};
use crate::analysis::safety_flow::{
    SafetyFlowAnalysis, hir_contains_unsafe, implements_unsafe_trait, is_unsafe_trait,
};
use crate::contract::{
    Property,
    attr::{CollectedProperties, get_struct_invariants_from_annotation, has_rapx_struct_invariant},
    loop_annotations::{CollectedLoops, LoopAnnotations},
    registry::{ContractRegistry, trusted_trait_ensures},
};
use crate::target_filter;
use crate::util::fn_info::get_adt_def_id_by_adt_method;
use crate::util::mir_utils::{
    has_contract_attr, has_rapx_verify_attr, resolve_impl_self_ty_def_id,
};
use builder::safe_predicate_calls;
pub(crate) use display::PrepareTargets;
use rustc_hir::{
    BodyId, FnDecl, ItemKind,
    def_id::{DefId, LocalDefId},
    intravisit::{FnKind, Visitor},
};
use rustc_middle::{hir::nested_filter, ty::TyCtxt};
use rustc_span::Span;
use std::{collections::HashMap, rc::Rc, sync::Arc};

/// Preconditions associated with a function or unsafe callee.
pub(crate) type FnContracts<'tcx> = Vec<Property<'tcx>>;

/// Invariants declared on a struct.
pub(crate) type StructInvariants<'tcx> = Vec<Property<'tcx>>;

/// Checkpoints, contracts, and invariants for one function.
///
/// The collector records unsafe calls, raw pointer dereferences, and static mut
/// accesses as checkpoints. It attaches callee preconditions and the caller's
/// entry assumptions, then passes the target to the path and verification stages.
///
/// # Agent Rules
/// Do not add new fields without human approval.
#[derive(Clone, Debug)]
pub(crate) struct FunctionTarget<'tcx> {
    /// The function being verified.
    pub def_id: DefId,

    /// Instantiated MIR shared by path extraction, slicing, and symbolic replay.
    pub body: Option<&'tcx rustc_middle::mir::Body<'tcx>>,

    /// Unique direct generic callees instantiated in the root's parameter environment.
    pub callee_bodies: CalleeBodies<'tcx>,

    /// Owning struct, when the function is an associated method.
    pub owner_struct_def_id: Option<DefId>,

    /// Unsafe call checkpoints found in the function's MIR.
    pub checkpoints: Vec<Checkpoint<'tcx>>,

    /// Resolved preconditions and diagnostics for each direct unsafe callee.
    pub callee_requires: HashMap<DefId, Arc<CollectedProperties<'tcx>>>,

    /// Entry assumptions from this function's preconditions and invariants.
    pub caller_requires: FnContracts<'tcx>,

    /// Declared struct invariants and built-in invariants for checked functions.
    pub invariants: Vec<Property<'tcx>>,

    /// Loop contracts bound to MIR headers, including implicit empty invariants.
    pub loop_annotations: LoopAnnotations<'tcx>,

    /// Raw pointer dereference checkpoints and their safety obligations.
    pub raw_ptr_deref_checks: Vec<Checkpoint<'tcx>>,

    /// Mutable static access checkpoints and their safety obligations.
    pub static_mut_checks: Vec<Checkpoint<'tcx>>,
}

/// How a function body was selected for a verification attempt.
#[derive(Clone, Copy)]
pub(super) enum FunctionAttemptKind {
    ContractFirst,
    Generic,
    Monomorphized,
    SymbolicArrayLength {
        type_limited: bool,
        fallbacks: usize,
    },
    ArrayLength {
        parameter: rustc_span::Symbol,
        length: usize,
        type_limited: bool,
    },
}

pub(super) struct FunctionAttempt<'tcx> {
    pub(super) target: FunctionTarget<'tcx>,
    pub(super) kind: FunctionAttemptKind,
}

impl<'tcx> FunctionAttempt<'tcx> {
    fn generic(target: FunctionTarget<'tcx>) -> Self {
        Self {
            target,
            kind: FunctionAttemptKind::Generic,
        }
    }
}

impl<'tcx> FunctionTarget<'tcx> {
    pub(crate) fn has_checkable_checkpoint(&self) -> bool {
        self.all_checkpoints().any(|checkpoint| {
            !self.properties_for_callsite(checkpoint).is_empty()
                || (checkpoint.kind == crate::verify::checkpoint::CheckpointKind::UnsafeCall
                    && checkpoint.callee.is_none())
        })
    }

    pub(crate) fn all_checkpoints(&self) -> impl Iterator<Item = &Checkpoint<'tcx>> + '_ {
        self.checkpoints
            .iter()
            .chain(self.raw_ptr_deref_checks.iter())
            .chain(self.static_mut_checks.iter())
    }

    pub(crate) fn properties_for_callsite<'a>(
        &'a self,
        checkpoint: &'a Checkpoint<'tcx>,
    ) -> &'a [Property<'tcx>] {
        if !checkpoint.requires.is_empty() {
            &checkpoint.requires
        } else {
            checkpoint
                .callee
                .and_then(|callee| self.callee_requires.get(&callee))
                .map(|contract| contract.properties.as_slice())
                .unwrap_or(&[])
        }
    }
}

/// Invariants and selected methods for one struct.
pub(crate) struct StructTarget<'tcx> {
    /// Struct that owns the selected methods.
    pub def_id: DefId,

    /// Parsed invariants declared on the struct.
    pub invariants: StructInvariants<'tcx>,

    /// Methods selected for verification.
    pub function_targets: Vec<FunctionTarget<'tcx>>,
}

/// Whether `#[rapx::verify]` asks to check the body of this function.
///
/// The mark can be on the function or on its unsafe impl. The postconditions of
/// a marked impl are proved by assuming that the unsafe calls in each method are
/// valid, so those method bodies must be checked as well.
fn is_marked_body(tcx: TyCtxt<'_>, id: LocalDefId) -> bool {
    has_rapx_verify_attr(tcx, id)
        || tcx
            .trait_impl_of_assoc(id.to_def_id())
            .and_then(DefId::as_local)
            .is_some_and(|impl_id| {
                has_rapx_verify_attr(tcx, impl_id)
                    && !trusted_trait_ensures(tcx, id.to_def_id()).is_empty()
            })
}

/// Select verification targets in scan or targeted mode.
pub(crate) struct VerifyTargetCollector<'tcx> {
    tcx: TyCtxt<'tcx>,
    config: Rc<VerifyConfig>,
    crate_filter_matched: bool,
    module_filter_matched: bool,
    scan_rust_calls: bool,
    flows: SafetyFlowAnalysis<'tcx>,
    /// Function attempts collected from the current crate.
    pub(super) function_attempts: Vec<FunctionAttempt<'tcx>>,
    /// All struct targets to verify collected from the current crate.
    pub struct_targets: HashMap<DefId, StructTarget<'tcx>>,
    /// All trait impls to verify (marker traits and unsafe traits), one entry
    /// per `impl` block.
    pub trait_targets: Vec<TraitEnsurance<'tcx>>,
    pub(super) contracts: ContractRegistry<'tcx>,
    /// Cached contracts for each callee function so repeated callees are parsed once.
    fn_contract_cache: HashMap<(DefId, bool), Arc<CollectedProperties<'tcx>>>,
}

impl<'tcx> VerifyTargetCollector<'tcx> {
    pub(super) fn new(tcx: TyCtxt<'tcx>, config: Rc<VerifyConfig>) -> Self {
        Self {
            tcx,
            config,
            crate_filter_matched: false,
            module_filter_matched: false,
            scan_rust_calls: false,
            flows: SafetyFlowAnalysis::new(tcx),
            function_attempts: Vec::new(),
            struct_targets: HashMap::new(),
            trait_targets: Vec::new(),
            contracts: ContractRegistry::new(tcx),
            fn_contract_cache: HashMap::new(),
        }
    }

    /// Collect verification targets from the crate currently being compiled.
    pub(crate) fn collect_all(tcx: TyCtxt<'tcx>, config: Rc<VerifyConfig>) -> Self {
        crate::contract::attr::register_compound_properties(tcx);
        let mut collector = Self::new(tcx, config);
        // Avoid requesting optimized MIR for every safe function in crates
        // that have no Rust preconditions.
        collector.scan_rust_calls = matches!(collector.config.mode, VerifyMode::Scan)
            && tcx.hir_crate_items(()).free_items().any(|item| {
                tcx.def_kind(item.owner_id.to_def_id()) == rustc_hir::def::DefKind::Fn
                    && has_contract_attr(tcx, item.owner_id.def_id, "rust_requires")
            });
        tcx.hir_visit_all_item_likes_in_crate(&mut collector);
        collector.check_module_filter_result();
        collector
    }

    pub(super) fn declared_requires(&mut self, def_id: DefId) -> &CollectedProperties<'tcx> {
        self.contracts.requires(def_id)
    }

    pub(super) fn collected_loops(&mut self, def_id: DefId) -> &CollectedLoops<'tcx> {
        self.contracts.loops(def_id)
    }

    /// Adds a function target and updates its owning struct target when applicable.
    fn push_function_attempt(&mut self, attempt: FunctionAttempt<'tcx>) {
        if let Some(struct_def_id) = attempt.target.owner_struct_def_id {
            self.struct_targets
                .entry(struct_def_id)
                .or_insert_with(|| StructTarget {
                    def_id: struct_def_id,
                    invariants: get_struct_invariants_from_annotation(self.tcx, struct_def_id),
                    function_targets: Vec::new(),
                })
                .function_targets
                .push(attempt.target.clone());
        }
        self.function_attempts.push(attempt);
    }

    fn has_invariant_obligation(&mut self, id: DefId) -> bool {
        let Some(owner) = get_adt_def_id_by_adt_method(self.tcx, id) else {
            return false;
        };
        has_rapx_struct_invariant(self.tcx, owner)
            && self
                .flows
                .structure(owner)
                .is_some_and(|flow| flow.methods.contains(&id) || flow.constructors.contains(&id))
    }

    fn crate_name_matches(&self, def_id: DefId) -> bool {
        self.config
            .filter
            .crate_filter
            .as_deref()
            .is_none_or(|filter| target_filter::crate_name_matches(self.tcx, def_id.krate, filter))
    }

    fn module_path_matches(&self, def_id: DefId) -> bool {
        self.config
            .filter
            .module_filter
            .as_deref()
            .is_none_or(|filter| target_filter::module_path_matches(self.tcx, def_id, filter))
    }

    pub(crate) fn check_module_filter_result(&self) {
        if let Some(ref filter) = self.config.filter.crate_filter
            && !self.crate_filter_matched
        {
            rap_warn!("[rapx::verify] --crate \"{filter}\" matched no targets");
        }
        if let Some(ref filter) = self.config.filter.module_filter
            && !self.module_filter_matched
        {
            rap_warn!("[rapx::verify] --module \"{filter}\" matched no verification targets");
        }
    }
}

impl<'tcx> Visitor<'tcx> for VerifyTargetCollector<'tcx> {
    type NestedFilter = nested_filter::OnlyBodies;

    fn maybe_tcx(&mut self) -> Self::MaybeTyCtxt {
        self.tcx
    }

    /// Collect obligations from `Send`, `Sync`, and other unsafe trait impls.
    ///
    /// Targeted mode requires `#[rapx::verify]` on the impl block. Scan mode
    /// visits all matching impl blocks in the current crate.
    fn visit_item(&mut self, item: &'tcx rustc_hir::Item<'tcx>) {
        if let ItemKind::Impl(rustc_hir::Impl { of_trait, .. }) = &item.kind
            && of_trait.is_some()
        {
            if matches!(self.config.mode, VerifyMode::Targeted)
                && !has_rapx_verify_attr(self.tcx, item.owner_id.def_id)
            {
                rustc_hir::intravisit::walk_item(self, item);
                return;
            }

            let impl_def_id = item.owner_id.to_def_id();

            if !self.crate_name_matches(impl_def_id) {
                rustc_hir::intravisit::walk_item(self, item);
                return;
            }
            self.crate_filter_matched = true;

            if !self.module_path_matches(impl_def_id) {
                rustc_hir::intravisit::walk_item(self, item);
                return;
            }
            self.module_filter_matched = true;

            let trait_ref = { self.tcx.impl_opt_trait_ref(impl_def_id) };

            if let Some(trait_ref) = trait_ref {
                let trait_def_id = trait_ref.skip_binder().def_id;

                let self_ty_def_id = resolve_impl_self_ty_def_id(item);

                if let Some(kind) = MarkerTraitKind::from_def_id(self.tcx, trait_def_id) {
                    let obligations =
                        build_marker_trait_obligations(self.tcx, self_ty_def_id, trait_def_id);
                    self.trait_targets.push(TraitEnsurance {
                        def_id: trait_def_id,
                        impl_def_id,
                        self_ty_def_id,
                        kind: TraitEnsuranceKind::Marker(kind, obligations),
                    });
                } else if is_unsafe_trait(self.tcx, trait_def_id) {
                    let ensures = self.contracts.trait_obligations(trait_def_id).to_vec();

                    self.trait_targets.push(TraitEnsurance {
                        def_id: trait_def_id,
                        impl_def_id,
                        self_ty_def_id,
                        kind: TraitEnsuranceKind::Unsafe(ensures),
                    });
                }
            }
        }

        rustc_hir::intravisit::walk_item(self, item);
    }

    /// Collect verification targets from a function body.
    ///
    /// Targeted mode requires `#[rapx::verify]` on the function or on its
    /// unsafe impl. Scan mode first checks HIR for unsafe operations, struct
    /// invariants, or trait obligations before building the MIR target.
    fn visit_fn(
        &mut self,
        _: FnKind<'tcx>,
        _: &'tcx FnDecl<'tcx>,
        body_id: BodyId,
        _: Span,
        id: LocalDefId,
    ) -> Self::Result {
        if matches!(self.config.mode, VerifyMode::Targeted) && !is_marked_body(self.tcx, id) {
            return;
        }

        let def_id = id.to_def_id();

        if let rustc_hir::def::DefKind::Fn = self.tcx.def_kind(def_id) {
            let fn_sig = self.tcx.fn_sig(def_id).skip_binder();
            if matches!(
                fn_sig.output().skip_binder().kind(),
                rustc_type_ir::TyKind::Never
            ) {
                return;
            }
        }

        let rust_contract = matches!(self.config.mode, VerifyMode::Scan)
            && (has_contract_attr(self.tcx, id, "rust_requires")
                || has_contract_attr(self.tcx, id, "rust_ensures"));
        if !matches!(self.config.mode, VerifyMode::Targeted)
            && !rust_contract
            && !hir_contains_unsafe(self.tcx, body_id)
            && !self.has_invariant_obligation(def_id)
            && !implements_unsafe_trait(self.tcx, def_id)
        {
            if !self.crate_name_matches(def_id) || !self.module_path_matches(def_id) {
                return;
            }
            let loops = self.collected_loops(def_id);
            if loops.by_header.is_empty()
                && loops.errors.is_empty()
                && (!self.scan_rust_calls
                    || !self.tcx.is_mir_available(def_id)
                    || safe_predicate_calls(self.tcx, def_id).next().is_none())
            {
                return;
            }
        }

        if !self.crate_name_matches(def_id) {
            return;
        }
        self.crate_filter_matched = true;

        if !self.module_path_matches(def_id) {
            return;
        }
        self.module_filter_matched = true;

        let function_attempts = self.build_function_attempts(def_id);

        if matches!(self.config.mode, VerifyMode::Scan)
            && !rust_contract
            && let Some(first) = function_attempts.first().map(|attempt| &attempt.target)
            && first.all_checkpoints().next().is_none()
            && first.invariants.is_empty()
            && self.collected_loops(def_id).by_header.is_empty()
            && self.collected_loops(def_id).errors.is_empty()
        {
            return;
        }

        for attempt in function_attempts {
            self.push_function_attempt(attempt);
        }
    }
}
