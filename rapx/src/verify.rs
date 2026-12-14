//! The staged verification pipeline and crate-level verification driver.
//!
//! Contract-based, path-sensitive verification of safety properties: collect
//! targets and contracts, extract SCC-aware paths, slice them backward, execute
//! the relevant MIR symbolically, and discharge each property with Z3.

use crate::verify::replay::VmCache;
use crate::vm::session::new_z3_context;

mod checkpoint;
mod conditional_ensures;
pub(crate) mod config;
mod display;
mod function_verifier;
mod loop_contracts;
mod loop_handling;
mod marker_trait;
mod path;
mod replay;
mod report;
mod slicer;
mod target;
mod trait_ensurance;

pub(crate) use self::target::PrepareTargets;
pub(crate) use crate::analysis::dataflow::call_summary;

use std::rc::Rc;

use rustc_hir::{Safety, def_id::DefId};
use rustc_middle::ty::{GenericParamDefKind, TyCtxt};

use self::{
    config::{PostfixRepeat, VerifyConfig},
    display::{
        emit_results_and_verdict, emit_verify_summary, fmt_ensures_clause, fmt_fn_path_with_bounds,
        print_contracts_debug,
    },
    function_verifier::FunctionVerifier,
    loop_handling::LoopSensitivityAnalyzer,
    marker_trait::MarkerTraitVerifier,
    report::{PropertyCheckResult, VerificationLimits},
    target::{FunctionTarget, VerifyTargetCollector},
    trait_ensurance::TraitEnsuranceKind,
};
use crate::analysis::Analysis;
use crate::compat::{FxHashMap, FxHashSet};
use crate::contract::{
    ContractKind, annotation::get_call_requires_from_annotation,
    compound::register_compound_properties, ensures::get_trait_method_ensures,
};
use crate::util::mir_scan::get_fn_safety;

/// Collects verification targets, schedules checks, and emits their summaries.
pub(crate) struct VerifyDriver<'tcx> {
    /// Compiler context for target collection and verification.
    tcx: TyCtxt<'tcx>,
    /// Verification options shared with target preparation and call handling.
    config: Rc<VerifyConfig>,
}

#[derive(Default)]
struct FunctionVerdicts<'tcx> {
    loop_proof: Option<Result<String, String>>,
    results: Vec<PropertyCheckResult<'tcx>>,
    has_obligations: bool,
    missing_target_contract: bool,
    limits: VerificationLimits,
}

impl<'tcx> VerifyDriver<'tcx> {
    /// Create a verification pass with the selected options.
    pub(crate) fn new(tcx: TyCtxt<'tcx>, config: Rc<VerifyConfig>) -> Self {
        Self { tcx, config }
    }

    fn max_repeat_for_target(&self, target: &FunctionTarget<'tcx>) -> usize {
        match &self.config.postfix_repeat {
            PostfixRepeat::Fixed(n) => *n,
            PostfixRepeat::Auto => LoopSensitivityAnalyzer::new(self.tcx).analyze(target),
        }
    }

    /// Run `verify_checkpoints` at every repeat depth up to `max_repeat`.
    fn run_repeat_rounds(
        &self,
        target: &FunctionTarget<'tcx>,
        max_repeat: usize,
        all_results: &mut Vec<PropertyCheckResult<'tcx>>,
        limits: &mut VerificationLimits,
    ) {
        let z3_ctx = new_z3_context();
        let mut cache = VmCache::new(&z3_ctx, self.tcx, target.def_id, target.body);
        for repeat in 0..=max_repeat {
            let (results, round_limits) = FunctionVerifier::verify_checkpoints(
                self.tcx,
                target,
                repeat,
                Rc::clone(&self.config),
                &mut cache,
            );
            limits.merge(round_limits);
            all_results.extend(results);
        }
    }

    /// Verify one function target: its checkpoints, then its invariants at
    /// function exits.
    fn verify_function_target(&self, target: &FunctionTarget<'tcx>) -> FunctionVerdicts<'tcx> {
        let mut all_results: Vec<PropertyCheckResult<'_>> = Vec::new();
        let mut limits = VerificationLimits::default();
        let max_repeat = self.max_repeat_for_target(target);
        // Check each repeat depth, collecting checkpoint results and coverage limits.
        self.run_repeat_rounds(target, max_repeat, &mut all_results, &mut limits);

        // Recheck collected invariants at function exits after checkpoint verification.
        if !target.invariants.is_empty() {
            let verifier =
                FunctionVerifier::new(self.tcx, target, max_repeat, Rc::clone(&self.config));
            limits.merge(verifier.limits());
            all_results.extend(verifier.verify_invariants());
        }

        let no_obligations = all_results.is_empty()
            && target.checkpoints.iter().all(|ckpt| {
                ckpt.callee.is_some() && target.properties_for_callsite(ckpt).is_empty()
            })
            && target.raw_ptr_deref_checks.is_empty()
            && target.static_mut_checks.is_empty()
            && target.invariants.is_empty();

        let type_limited = target.array_length_limited
            && std::iter::successors(Some(target.def_id), |id| self.tcx.generics_of(*id).parent)
                .flat_map(|id| self.tcx.generics_of(id).own_params.iter())
                .any(|param| matches!(param.kind, GenericParamDefKind::Type { .. }));
        limits.mono_limited |=
            target.body.is_some() && (!target.array_length_limited || type_limited);
        limits.array_length_limited |= target.array_length_limited;
        FunctionVerdicts {
            loop_proof: None,
            results: all_results,
            has_obligations: !no_obligations,
            missing_target_contract: false,
            limits,
        }
    }
}

impl<'tcx> Analysis for VerifyDriver<'tcx> {
    /// Collect targets, run each function verifier, and emit a compact summary.
    ///
    /// For each target, extracts paths with increasing `postfix-repeat`
    /// levels from 0 to the configured maximum, running verification at each
    /// level. Earlier rounds use fewer loop unrollings; later rounds incrementally
    /// add deeper paths.
    fn run(&mut self) {
        register_compound_properties(self.tcx);
        rap_info!("[rapx::verify] Collecting verification targets");
        let mut collector = VerifyTargetCollector::collect_all(self.tcx, Rc::clone(&self.config));
        if self.config.debug_contracts {
            print_contracts_debug(
                self.tcx,
                &collector.function_targets,
                &collector.trait_targets,
            );
            let mut annotated: Vec<_> = collector.annotated_loops.iter().copied().collect();
            annotated.sort_by_key(|id| self.tcx.def_path_str(*id));
            for def_id in annotated {
                loop_contracts::describe(self.tcx, def_id);
            }
            return;
        }

        // Merge target results per function so monomorphized instances are reported once.
        let mut function_verdicts: FxHashMap<DefId, FunctionVerdicts<'tcx>> = FxHashMap::default();
        // Whether the generic body of a monomorphized function was proved SOUND.
        let mut generic_attempts: FxHashMap<DefId, bool> = FxHashMap::default();
        let function_targets = std::mem::take(&mut collector.function_targets);
        let target_count = function_targets.len();
        rap_info!("[rapx::verify] Collected {target_count} function targets");
        for (index, target) in function_targets.iter().enumerate() {
            // An unannotated unsafe target has no stated assumptions for its caller inputs.
            if !self.config.aggressive
                && get_fn_safety(self.tcx, target.def_id) == Safety::Unsafe
                && get_call_requires_from_annotation(self.tcx, target.def_id).is_empty()
            {
                function_verdicts
                    .entry(target.def_id)
                    .or_default()
                    .missing_target_contract = true;
                continue;
            }
            if collector.annotated_loops.contains(&target.def_id) {
                // Verify the source body once. A bounded sample of monomorphizations
                // or loop prefixes cannot discharge a universal loop contract.
                let entry = function_verdicts.entry(target.def_id).or_default();
                entry.loop_proof.get_or_insert_with(|| {
                    if target.body.is_none() {
                        loop_contracts::verify(self.tcx, target, self.config.path_limit())
                    } else {
                        let generic = collector.build_function_target(target.def_id, None);
                        loop_contracts::verify(self.tcx, &generic, self.config.path_limit())
                    }
                });
                continue;
            }
            // Proving the generic body discharges every monomorphization.
            if generic_attempts.get(&target.def_id) == Some(&true) {
                continue;
            }
            let target_path = self.tcx.def_path_str(target.def_id);
            let progress = index + 1;
            let started = std::time::Instant::now();
            rap_info!("[rapx::verify] [{progress}/{target_count}] Verifying {target_path}");
            let generic_proved = if target.body.is_some() && !target.array_length_limited {
                match generic_attempts.get(&target.def_id) {
                    Some(proved) => *proved,
                    None => {
                        let generic = collector.build_function_target(target.def_id, None);
                        let verdict = self.verify_function_target(&generic);
                        let proved = !verdict.results.is_empty()
                            && verdict.results.iter().all(|r| {
                                r.property.contract_kind() == ContractKind::Option_
                                    || r.result.is_proved()
                            });
                        if proved {
                            function_verdicts.insert(target.def_id, verdict);
                        }
                        generic_attempts.insert(target.def_id, proved);
                        proved
                    }
                }
            } else {
                false
            };
            if !generic_proved {
                let verdict = self.verify_function_target(target);
                let entry = function_verdicts.entry(target.def_id).or_default();
                entry.results.extend(verdict.results);
                entry.has_obligations |= verdict.has_obligations;
                entry.limits.merge(verdict.limits);
            }
            rap_info!(
                "[rapx::verify] [{progress}/{target_count}] Finished {target_path} ({:.2}s)",
                started.elapsed().as_secs_f64()
            );
        }

        let mut ordered: Vec<DefId> = function_verdicts.keys().copied().collect();
        ordered.sort_by_key(|d| self.tcx.def_path_str(*d));
        for def_id in ordered {
            let FunctionVerdicts {
                loop_proof,
                results: all_results,
                has_obligations,
                missing_target_contract,
                limits,
            } = function_verdicts.remove(&def_id).unwrap();
            let target_path = fmt_fn_path_with_bounds(self.tcx, def_id);

            if missing_target_contract {
                rap_info!("============================================================");
                rap_info!("[rapx::verify] function: {target_path}");
                rap_info!("============================================================");
                rap_warn!("  result: UNKNOWN (missing target safety contract)");
                rap_info!("");
                continue;
            }

            if let Some(proof) = loop_proof {
                rap_info!("[rapx::verify] function: {target_path}");
                match proof {
                    Ok(detail) => {
                        rap_info!("  loop induction: {detail}");
                        rap_info!(green, "  result: SOUND");
                    }
                    Err(detail) => {
                        rap_warn!("  loop induction: {detail}");
                        rap_warn!("  result: UNKNOWN (loop proof incomplete)");
                    }
                }
                continue;
            }
            if all_results.is_empty() && !limits.path_limited {
                if !has_obligations {
                    rap_info!("============================================================");
                    rap_info!("[rapx::verify] function: {target_path}");
                    rap_info!("============================================================");
                    rap_info!("  result: SOUND (no properties to check)");
                    rap_info!("");
                }
                continue;
            }

            emit_verify_summary(&target_path, &all_results, limits);
        }

        let marker_verifier = MarkerTraitVerifier::new(self.tcx);
        for trait_target in std::mem::take(&mut collector.trait_targets) {
            let TraitEnsuranceKind::Unsafe(ensures) = &trait_target.kind else {
                marker_verifier.emit(&[&trait_target]);
                continue;
            };
            rap_info!("============================================================");
            rap_info!(
                "[rapx::verify] unsafe trait impl: {}",
                self.tcx.def_path_str(trait_target.def_id)
            );
            rap_info!("============================================================");
            if let Some(self_ty) = trait_target.self_ty_def_id {
                rap_info!("  impl for: {}", self.tcx.def_path_str(self_ty));
            } else {
                rap_info!(
                    "  impl: {}",
                    self.tcx.def_path_str(trait_target.impl_def_id)
                );
            }
            if ensures.is_empty() {
                rap_info!("  ensures: <none>");
            } else {
                rap_info!("  ensures (implementor must satisfy):");
                let mut checked_methods = FxHashSet::default();
                for item in self
                    .tcx
                    .associated_items(trait_target.impl_def_id)
                    .in_definition_order()
                {
                    let Some(trait_method) = item.trait_item_def_id() else {
                        continue;
                    };
                    if !ensures
                        .iter()
                        .any(|(name, _)| *name == self.tcx.def_path_str(trait_method))
                    {
                        continue;
                    }
                    checked_methods.insert(self.tcx.def_path_str(trait_method));
                    let clauses = get_trait_method_ensures(self.tcx, item.def_id);
                    rap_info!("    fn {}:", item.name());
                    for clause in &clauses {
                        let (call, _) = fmt_ensures_clause(
                            self.tcx,
                            clause,
                            trait_target.self_ty_def_id,
                            Some(item.def_id),
                        );
                        rap_info!("      - {call}");
                    }
                    if clauses.is_empty() || !self.tcx.is_mir_available(item.def_id) {
                        rap_warn!("      result: UNKNOWN (contract or MIR unavailable)");
                        continue;
                    }
                    if loop_contracts::spec::has_contract(self.tcx, item.def_id) {
                        rap_warn!(
                            "      result: UNKNOWN (trait postconditions across an annotated loop are unsupported)"
                        );
                        continue;
                    }
                    let target = collector.build_function_target(item.def_id, None);
                    let max_repeat = self.max_repeat_for_target(&target);
                    let mut results = Vec::new();
                    let mut limits = VerificationLimits::default();
                    for repeat in 0..=max_repeat {
                        let verifier = FunctionVerifier::new(
                            self.tcx,
                            &target,
                            repeat,
                            Rc::clone(&self.config),
                        );
                        limits.merge(verifier.limits());
                        results.extend(verifier.verify_postconditions(&clauses));
                    }
                    emit_results_and_verdict(&results, limits);
                }
                for (method_name, clauses) in ensures {
                    if checked_methods.contains(method_name) {
                        continue;
                    }
                    rap_info!("    fn {method_name}:");
                    for clause in clauses {
                        let (call, _) =
                            fmt_ensures_clause(self.tcx, clause, trait_target.self_ty_def_id, None);
                        rap_info!("      - {call}");
                    }
                    rap_warn!("      result: UNKNOWN (default method body not checked)");
                }
            }
            rap_info!("");
        }
    }
}
