//! The staged verification pipeline and crate-level verification driver.
//!
//! Contract-based, path-sensitive verification of safety properties: collect
//! targets and contracts, extract SCC-aware paths, slice them backward, execute
//! the relevant MIR symbolically, and discharge each property with Z3.

use crate::verify::replay::VmCache;
use crate::vm::solver::with_solver_context;

mod checkpoint;
mod conditional_ensures;
pub(crate) mod config;
mod display;
mod function_verifier;
pub(crate) mod loops;
mod marker_trait;
mod path;
mod progress;
mod replay;
mod report;
mod slicer;
mod target;
mod trait_ensurance;

pub(crate) use self::target::PrepareTargets;
pub(crate) use crate::analysis::dataflow::call_summary;

use crate::limit::TargetTimeBudget;
use std::rc::Rc;

use rustc_hir::{Safety, def_id::DefId};
use rustc_middle::ty::TyCtxt;

use self::{
    config::{PostfixRepeat, VerifyConfig},
    display::{
        emit_results_and_verdict, emit_verify_summary, fmt_ensures_clause, fmt_fn_path_with_bounds,
        print_contracts_debug,
    },
    function_verifier::{FunctionVerifier, preserved_exit_invariants},
    loops::{
        LoopSensitivityAnalyzer,
        contract::{LoopProofStatuses, verify_loop_contracts},
    },
    marker_trait::MarkerTraitVerifier,
    progress::VerifyProgress,
    report::{CheckResult, PropertyCheckResult, VerificationLimits},
    target::{FunctionAttempt, FunctionAttemptKind, FunctionTarget, VerifyTargetCollector},
    trait_ensurance::TraitEnsuranceKind,
};
use crate::analysis::Analysis;
use crate::compat::{FxHashMap, FxHashSet};
use crate::contract::{
    ContractKind, Property, PropertyKind, compound::register_compound_properties,
    ensures::get_trait_method_ensures, loop_annotations::LoopAnnotationKind,
};
use crate::util::dashboard::{Dashboard, Task};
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
    results: Vec<PropertyCheckResult<'tcx>>,
    generic_failures: Vec<PropertyCheckResult<'tcx>>,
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
        budget: TargetTimeBudget,
        progress: &VerifyProgress,
        proofs: LoopProofStatuses,
        all_results: &mut Vec<PropertyCheckResult<'tcx>>,
        limits: &mut VerificationLimits,
    ) {
        with_solver_context(Some(crate::limit::Z3_TIMEOUT_MS), || {
            let mut cache = VmCache::new(self.tcx, target.def_id, target.body, budget);
            cache.loop_proofs = proofs;
            for repeat in 0..=max_repeat {
                let (results, round_limits) = FunctionVerifier::verify_checkpoints(
                    self.tcx,
                    target,
                    repeat,
                    Rc::clone(&self.config),
                    &mut cache,
                    progress,
                );
                limits.merge(round_limits);
                // Only the deepest round determines whether the repeat bound
                // could still omit iterations for checkpoints.
                limits.loop_bounded = round_limits.loop_bounded;
                all_results.extend(results);
                if budget.expired() {
                    limits.timed_out = true;
                    break;
                }
            }
        })
    }

    /// Verify one function target: its checkpoints, then its invariants at
    /// function exits.
    fn verify_function_target(
        &self,
        target: &FunctionTarget<'tcx>,
        loop_errors: &[(rustc_span::Span, LoopAnnotationKind, String)],
        budget: TargetTimeBudget,
        progress: &VerifyProgress,
    ) -> FunctionVerdicts<'tcx> {
        // The generic attempt shares this target's budget.
        if budget.expired() {
            let mut verdict = FunctionVerdicts::default();
            verdict.limits.timed_out = true;
            return verdict;
        }
        let (mut all_results, proofs) =
            if target.loop_annotations.is_empty() && loop_errors.is_empty() {
                (Vec::new(), LoopProofStatuses::default())
            } else {
                progress.set_phase("checking loop contracts");
                with_solver_context(Some(crate::limit::Z3_TIMEOUT_MS), || {
                    verify_loop_contracts(
                        self.tcx,
                        target,
                        loop_errors,
                        self.config.path_limit(),
                        budget,
                    )
                })
            };

        let mut limits = VerificationLimits {
            timed_out: budget.expired(),
            ..VerificationLimits::default()
        };
        let max_repeat = self.max_repeat_for_target(target);
        if !limits.timed_out {
            self.run_repeat_rounds(
                target,
                max_repeat,
                budget,
                progress,
                proofs,
                &mut all_results,
                &mut limits,
            );
        }

        // Recheck collected invariants at function exits after checkpoint verification.
        if !limits.timed_out && !target.invariants.is_empty() {
            progress.set_phase("checking exit invariants");
            if matches!(self.config.postfix_repeat, PostfixRepeat::Auto)
                && !limits.has_coverage_limit()
                && !limits.assumed_loop_contract
                && !target.loop_annotations.is_empty()
                && all_results.iter().all(|result| result.result.is_proved())
                && let Some(proved) = preserved_exit_invariants(self.tcx, target, &all_results)
            {
                all_results.extend(proved);
            } else {
                let verifier = FunctionVerifier::new(
                    self.tcx,
                    target,
                    max_repeat,
                    Rc::clone(&self.config),
                    budget,
                );
                let invariants = verifier.verify_invariants(budget);
                if matches!(self.config.postfix_repeat, PostfixRepeat::Auto)
                    && !budget.expired()
                    && invariants
                        .iter()
                        .any(|result| FunctionVerifier::needs_exchange_fallback(&result.result))
                {
                    let mut bounded = (*self.config).clone();
                    bounded.postfix_repeat = PostfixRepeat::Fixed(max_repeat);
                    let fallback = FunctionVerifier::new(
                        self.tcx,
                        target,
                        max_repeat,
                        Rc::new(bounded),
                        budget,
                    );
                    limits.merge(fallback.limits());
                    all_results.extend(fallback.verify_invariants(budget));
                } else {
                    limits.merge(verifier.limits());
                    all_results.extend(invariants);
                }
            }
            limits.timed_out = budget.expired();
        }

        let no_obligations = all_results.is_empty()
            && target.checkpoints.iter().all(|ckpt| {
                ckpt.callee.is_some() && target.properties_for_callsite(ckpt).is_empty()
            })
            && target.raw_ptr_deref_checks.is_empty()
            && target.static_mut_checks.is_empty()
            && target.invariants.is_empty();

        FunctionVerdicts {
            results: all_results,
            generic_failures: Vec::new(),
            has_obligations: !no_obligations,
            missing_target_contract: false,
            limits,
        }
    }
}

impl<'tcx> VerifyDriver<'tcx> {
    fn verify_function_group(
        &self,
        def_id: DefId,
        attempts: Vec<(usize, FunctionAttempt<'tcx>)>,
        collector: &mut VerifyTargetCollector<'tcx>,
        target_count: usize,
    ) -> FunctionVerdicts<'tcx> {
        let target_path = self.tcx.def_path_str(def_id);
        let mut entry = FunctionVerdicts::default();
        if !self.config.aggressive
            && get_fn_safety(self.tcx, def_id) == Safety::Unsafe
            && collector.declared_requires(def_id).is_empty()
        {
            entry.missing_target_contract = true;
            Dashboard::skip(attempts.len());
            return entry;
        }
        let loop_errors = collector.collected_loops(def_id).errors.clone();
        let malformed_requires = !collector.declared_requires(def_id).diagnostics.is_empty();
        let mut tried_generic = false;
        let mut attempts = attempts.into_iter();
        while let Some((progress, FunctionAttempt { target, kind })) = attempts.next() {
            let mut budget = TargetTimeBudget::new(self.config.target_timeout);
            let task = Task::start(self.tcx, def_id, "preparing");
            rap_info!("[rapx::verify] [{progress}/{target_count}] Verifying {target_path}");
            let mut proved = false;
            let symbolic_length = self.config.array_length_limit.is_none()
                && matches!(
                    kind,
                    FunctionAttemptKind::ArrayLength {
                        type_limited: false
                    }
                );
            if !tried_generic
                && (symbolic_length || matches!(kind, FunctionAttemptKind::Monomorphized))
            {
                tried_generic = true;
                let verdict = VerifyProgress::run(&target_path, task.as_ref(), |progress| {
                    progress.set_phase(if symbolic_length {
                        "checking symbolic array length"
                    } else {
                        "preparing generic body"
                    });
                    let instance = symbolic_length.then(|| {
                        rustc_middle::ty::Instance::new_raw(
                            def_id,
                            rustc_middle::ty::GenericArgs::identity_for_item(self.tcx, def_id),
                        )
                    });
                    let generic = collector.build_function_target(def_id, instance);
                    if symbolic_length && generic.body.is_none() {
                        return FunctionVerdicts::default();
                    }
                    budget.run(|| {
                        self.verify_function_target(&generic, &loop_errors, budget, progress)
                    })
                });
                proved = !malformed_requires
                    && !verdict.limits.timed_out
                    && (!symbolic_length
                        || (!verdict.limits.has_coverage_limit()
                            && !verdict.limits.assumed_loop_contract))
                    && !verdict.results.is_empty()
                    && verdict.results.iter().all(|r| {
                        r.property.contract_kind() == ContractKind::Option_ || r.result.is_proved()
                    });
                if proved {
                    entry = verdict;
                } else if verdict.limits.timed_out && !symbolic_length {
                    // Abstract calls can affect feasibility. Keep their failures separate.
                    entry
                        .generic_failures
                        .extend(verdict.results.into_iter().filter(|result| {
                            result.property.contract_kind() != ContractKind::Option_
                                && result.result == CheckResult::Failed
                        }));
                }
                if symbolic_length && !proved {
                    budget = TargetTimeBudget::new(self.config.target_timeout);
                }
            }
            if !proved {
                let mut verdict = VerifyProgress::run(&target_path, task.as_ref(), |progress| {
                    budget.run(|| {
                        self.verify_function_target(&target, &loop_errors, budget, progress)
                    })
                });
                match kind {
                    FunctionAttemptKind::Generic => {}
                    FunctionAttemptKind::Monomorphized => verdict.limits.mono_limited = true,
                    FunctionAttemptKind::ArrayLength { type_limited } => {
                        verdict.limits.array_length_limited = true;
                        verdict.limits.mono_limited |= type_limited;
                    }
                }
                if verdict.limits.timed_out {
                    if let Some(task) = &task {
                        task.mark_timeout();
                    }
                    rap_warn!(
                        "[rapx::verify] Target timeout ({}s): {target_path}",
                        self.config.target_timeout
                    );
                }
                entry.results.extend(verdict.results);
                entry.has_obligations |= verdict.has_obligations;
                entry.limits.merge(verdict.limits);
            }
            rap_info!(
                "[rapx::verify] [{progress}/{target_count}] Finished {target_path} ({:.2}s)",
                budget.elapsed().as_secs_f64()
            );
            if proved {
                Dashboard::skip(attempts.len());
                break;
            }
        }
        // Source diagnostics belong to the function, even when several instances ran.
        for diagnostic in &collector.declared_requires(def_id).diagnostics {
            entry.results.push(PropertyCheckResult {
                checkpoint: checkpoint::CheckpointLocation {
                    caller: def_id,
                    block: rustc_middle::mir::START_BLOCK,
                },
                checkpoint_index: 0,
                callee_name: "function requires".into(),
                path_desc: diagnostic.display(self.tcx),
                property: Property::new_atom(PropertyKind::Unknown, Vec::new()),
                result: CheckResult::Unknown(report::UnknownReason::MissingContract(
                    "invalid function precondition".into(),
                )),
            });
        }
        entry
    }
}

impl<'tcx> Analysis for VerifyDriver<'tcx> {
    fn run(&mut self) {
        self.run_with_jobs(1);
    }
}

impl<'tcx> VerifyDriver<'tcx> {
    /// Collect targets, run each function verifier, and emit a compact summary.
    ///
    /// For each target, extracts paths with increasing `postfix-repeat`
    /// levels from 0 to the configured maximum, running verification at each
    /// level. Earlier rounds use fewer loop unrollings; later rounds incrementally
    /// add deeper paths.
    pub(crate) fn run_with_jobs(&mut self, jobs: usize) {
        register_compound_properties(self.tcx);
        let dashboard = if self.config.debug_contracts {
            None
        } else {
            Dashboard::start("verify", self.tcx)
        };
        rap_info!("[rapx::verify] Collecting verification targets");
        let mut collector = VerifyProgress::run("target collection", None, |_| {
            VerifyTargetCollector::collect_all(self.tcx, Rc::clone(&self.config))
        });
        if self.config.debug_contracts {
            print_contracts_debug(self.tcx, self.config.filter.as_filter(), &collector);
            return;
        }

        let function_attempts = std::mem::take(&mut collector.function_attempts);
        let target_count = function_attempts.len();
        crate::util::dashboard::summary::record(&[
            ("SOUND verdicts", 0),
            ("LIKELY SOUND verdicts", 0),
            ("UNSOUND verdicts", 0),
            ("UNKNOWN verdicts", 0),
            ("Timed-out verdicts", 0),
        ]);
        if let Some(dashboard) = &dashboard {
            dashboard.set_total(target_count);
        }
        rap_info!("[rapx::verify] Collected {target_count} function targets");
        let mut groups = indexmap::IndexMap::<DefId, Vec<_>>::new();
        for (index, attempt) in function_attempts.into_iter().enumerate() {
            groups
                .entry(attempt.target.def_id)
                .or_default()
                .push((index + 1, attempt));
        }
        let tcx = self.tcx;
        let config = self.config.as_ref();
        let mut function_verdicts: FxHashMap<_, _> = if jobs == 1 {
            groups
                .into_iter()
                .map(|(def_id, targets)| {
                    (
                        def_id,
                        self.verify_function_group(def_id, targets, &mut collector, target_count),
                    )
                })
                .collect()
        } else {
            crate::analysis::map_targets(jobs, groups, |(def_id, targets)| {
                let config = Rc::new(config.clone());
                let mut collector = VerifyTargetCollector::new(tcx, Rc::clone(&config));
                let driver = VerifyDriver::new(tcx, config);
                (
                    def_id,
                    driver.verify_function_group(def_id, targets, &mut collector, target_count),
                )
            })
            .into_iter()
            .collect()
        };

        drop(dashboard);
        let mut ordered: Vec<DefId> = function_verdicts.keys().copied().collect();
        ordered.sort_by_key(|d| self.tcx.def_path_str(*d));
        for def_id in ordered {
            let FunctionVerdicts {
                results: all_results,
                generic_failures,
                has_obligations,
                missing_target_contract,
                limits,
            } = function_verdicts.remove(&def_id).unwrap();
            let target_path = fmt_fn_path_with_bounds(self.tcx, def_id);

            if missing_target_contract {
                crate::util::dashboard::summary::record(&[("UNKNOWN verdicts", 1)]);
                rap_info!("============================================================");
                rap_info!("[rapx::verify] function: {target_path}");
                rap_info!("============================================================");
                rap_warn!("  result: UNKNOWN (missing target safety contract)");
                rap_info!("");
                continue;
            }

            if all_results.is_empty()
                && generic_failures.is_empty()
                && !limits.has_coverage_limit()
                && !limits.timed_out
            {
                if !has_obligations {
                    crate::util::dashboard::summary::record(&[("SOUND verdicts", 1)]);
                    rap_info!("============================================================");
                    rap_info!("[rapx::verify] function: {target_path}");
                    rap_info!("============================================================");
                    rap_info!("  result: SOUND (no properties to check)");
                    rap_info!("");
                }
                continue;
            }

            emit_verify_summary(&target_path, &all_results, &generic_failures, limits);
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
                        crate::util::dashboard::summary::record(&[("UNKNOWN verdicts", 1)]);
                        rap_warn!("      result: UNKNOWN (contract or MIR unavailable)");
                        continue;
                    }
                    let target = collector.build_function_target(item.def_id, None);
                    let max_repeat = self.max_repeat_for_target(&target);
                    let mut results = Vec::new();
                    let mut limits = VerificationLimits::default();
                    let budget = TargetTimeBudget::new(self.config.target_timeout);
                    for repeat in 0..=max_repeat {
                        let verifier = FunctionVerifier::new(
                            self.tcx,
                            &target,
                            repeat,
                            Rc::clone(&self.config),
                            budget,
                        );
                        limits.merge(verifier.limits());
                        results.extend(
                            budget.run(|| verifier.verify_postconditions(&clauses, budget)),
                        );
                        if budget.expired() {
                            limits.timed_out = true;
                            break;
                        }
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
                    crate::util::dashboard::summary::record(&[("UNKNOWN verdicts", 1)]);
                    rap_warn!("      result: UNKNOWN (default method body not checked)");
                }
            }
            rap_info!("");
        }
    }
}
