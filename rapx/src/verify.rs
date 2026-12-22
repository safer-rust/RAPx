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
mod reference_return;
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
        VerificationSummary, emit_results_and_verdict, emit_verify_summary, fmt_ensures_clause,
        fmt_fn_path_with_bounds, print_contracts_debug,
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
    ContractExpr, ContractKind, ContractPlace, ContractProjection, PlaceBase, Property,
    PropertyArg, PropertyKind, compound::register_compound_properties,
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
    certified_array_return: bool,
    limits: VerificationLimits,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum ExitVerification {
    Full,
    CompleteCoverageOnly,
    DeferredToConcreteLengths,
}

fn run_rounds(max_repeat: usize, budget: TargetTimeBudget, mut run: impl FnMut(usize) -> bool) {
    for repeat in 0..=max_repeat {
        if run(repeat) || budget.expired() {
            break;
        }
    }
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

    /// Increase the repeat depth until a loop proof covers the checkpoints or the limit is reached.
    fn run_repeat_rounds(
        &self,
        target: &FunctionTarget<'tcx>,
        max_repeat: usize,
        budget: TargetTimeBudget,
        progress: &VerifyProgress,
        proofs: LoopProofStatuses,
        all_results: &mut Vec<PropertyCheckResult<'tcx>>,
        limits: &mut VerificationLimits,
    ) -> LoopProofStatuses {
        with_solver_context(Some(crate::limit::Z3_TIMEOUT_MS), || {
            let mut cache = VmCache::new(self.tcx, target.def_id, target.body, budget);
            cache.loop_proofs = proofs;
            run_rounds(max_repeat, budget, |repeat| {
                let (results, round_limits, complete) = FunctionVerifier::verify_checkpoints(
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
                complete
            });
            limits.timed_out |= budget.expired();
            cache.loop_proofs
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
        exits: ExitVerification,
    ) -> FunctionVerdicts<'tcx> {
        // The generic attempt shares this target's budget.
        if budget.expired() {
            let mut verdict = FunctionVerdicts::default();
            verdict.limits.timed_out = true;
            return verdict;
        }
        let (mut all_results, proofs, loop_exit) =
            if target.loop_annotations.is_empty() && loop_errors.is_empty() {
                (Vec::new(), LoopProofStatuses::default(), None)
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
        let proofs = if !limits.timed_out {
            self.run_repeat_rounds(
                target,
                max_repeat,
                budget,
                progress,
                proofs,
                &mut all_results,
                &mut limits,
            )
        } else {
            proofs
        };
        let loop_exit = loop_exit.or_else(|| {
            if matches!(self.config.postfix_repeat, PostfixRepeat::Auto)
                && exits != ExitVerification::DeferredToConcreteLengths
                && loop_errors.is_empty()
                && !limits.timed_out
                && !limits.has_coverage_limit()
                && !limits.assumed_loop_contract
                && all_results.iter().all(|result| result.result.is_proved())
            {
                return FunctionVerifier::receiver_induction(
                    self.tcx,
                    target,
                    Rc::clone(&self.config),
                    budget,
                    &proofs,
                );
            }
            None
        });
        let array_exit = if exits == ExitVerification::DeferredToConcreteLengths
            && !limits.timed_out
            && !limits.has_coverage_limit()
            && !limits.assumed_loop_contract
            && all_results.iter().all(|result| result.result.is_proved())
        {
            if let Some(proof) = proofs
                .values()
                .find_map(|proof| proof.reference_array_return)
            {
                self.certified_reference_array_exit(target, proof, Vec::new())
            } else {
                reference_return::forward_reference_array(
                    self.tcx,
                    target,
                    self.config.path_limit(),
                    budget,
                )
                .and_then(|(proof, variant)| {
                    self.certified_reference_array_exit(target, proof, vec![variant])
                })
            }
        } else {
            None
        };
        let certified_array_return = array_exit.is_some();
        limits.timed_out |= budget.expired();

        // Recheck collected invariants at function exits after checkpoint verification.
        let complete_coverage_only = exits == ExitVerification::CompleteCoverageOnly;
        if let Some(results) = array_exit {
            all_results.extend(results);
        } else if exits != ExitVerification::DeferredToConcreteLengths
            && !limits.timed_out
            && (!target.invariants.is_empty() || loop_exit.is_some())
            && !(complete_coverage_only && limits.has_coverage_limit())
        {
            progress.set_phase("checking exit invariants");
            if matches!(self.config.postfix_repeat, PostfixRepeat::Auto)
                && !limits.has_coverage_limit()
                && !limits.assumed_loop_contract
                && !target.loop_annotations.is_empty()
                && all_results.iter().all(|result| result.result.is_proved())
                && let Some(proved) =
                    loop_exit.or_else(|| preserved_exit_invariants(self.tcx, target, &all_results))
            {
                all_results.extend(proved);
            } else {
                let verifier = FunctionVerifier::new(
                    self.tcx,
                    target,
                    max_repeat,
                    Rc::clone(&self.config),
                    budget,
                    &proofs,
                );
                let exit_limits = verifier.limits();
                if complete_coverage_only && exit_limits.has_coverage_limit() {
                    // The concrete replay checks exits when symbolic coverage is incomplete.
                    limits.merge(exit_limits);
                } else {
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
                            &proofs,
                        );
                        limits.merge(fallback.limits());
                        all_results.extend(fallback.verify_invariants(budget));
                    } else {
                        limits.merge(verifier.limits());
                        all_results.extend(invariants);
                    }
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
            certified_array_return,
            limits,
        }
    }

    fn certified_reference_array_exit(
        &self,
        target: &FunctionTarget<'tcx>,
        proof: loops::contract::ReferenceArrayReturn,
        projections: Vec<ContractProjection>,
    ) -> Option<Vec<PropertyCheckResult<'tcx>>> {
        let source = PlaceBase::Local(proof.source.as_usize());
        let ty = target.body?.local_decls[proof.source].ty;
        let preserved =
            crate::contract::type_invariants::get_type_invariants_from_json(self.tcx, ty, source);
        if !target.invariants.iter().all(|property| {
            preserved.contains(property) && target.caller_requires.contains(property)
        }) {
            return None;
        }
        let returned = ContractExpr::Place(ContractPlace {
            base: PlaceBase::Return,
            projections,
        });
        let mut properties = target.invariants.clone();
        properties.push(Property::new_atom(
            PropertyKind::Alive,
            vec![PropertyArg::ForEach(returned.clone())],
        ));
        if proof.exclusive {
            properties.push(Property::new_atom(
                PropertyKind::NonOverlap,
                vec![PropertyArg::Expr(returned)],
            ));
        }
        Some(
            properties
                .into_iter()
                .map(|property| PropertyCheckResult {
                    checkpoint: checkpoint::CheckpointLocation {
                        caller: target.def_id,
                        block: proof.block,
                    },
                    checkpoint_index: proof.block.as_usize(),
                    callee_name: format!("invariants({:?})", proof.block),
                    path_desc: "symbolic reference array".into(),
                    property,
                    result: CheckResult::ProvedByRule,
                })
                .collect(),
        )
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
            let budget = TargetTimeBudget::new(self.config.target_timeout);
            let task = Task::start(self.tcx, def_id, "preparing");
            rap_info!("[rapx::verify] [{progress}/{target_count}] Verifying {target_path}");
            if let FunctionAttemptKind::SymbolicArrayLength {
                type_limited,
                fallbacks,
            } = kind
            {
                let exits = if fallbacks != 0
                    && target.has_checkable_checkpoint()
                    && target.body.is_some_and(|body| {
                        crate::contract::type_invariants::has_unmodeled_return_array_invariants(
                            self.tcx,
                            body.local_decls[rustc_middle::mir::RETURN_PLACE].ty,
                        )
                    }) {
                    ExitVerification::DeferredToConcreteLengths
                } else {
                    ExitVerification::CompleteCoverageOnly
                };
                let mut verdict = VerifyProgress::run(&target_path, task.as_ref(), |progress| {
                    progress.set_phase("checking symbolic array length");
                    budget.run(|| {
                        self.verify_function_target(&target, &loop_errors, budget, progress, exits)
                    })
                });
                let proved = !malformed_requires
                    && !verdict.limits.timed_out
                    && !verdict.limits.has_coverage_limit()
                    && !verdict.limits.assumed_loop_contract
                    && !verdict.results.is_empty()
                    && verdict.results.iter().all(|result| {
                        result.property.contract_kind() == ContractKind::Option_
                            || result.result.is_proved()
                    });
                if proved {
                    verdict.limits.mono_limited |= type_limited;
                    entry.results.extend(verdict.results);
                    entry.has_obligations |= verdict.has_obligations;
                    entry.limits.merge(verdict.limits);
                    if exits == ExitVerification::CompleteCoverageOnly
                        || verdict.certified_array_return
                    {
                        for _ in attempts.by_ref().take(fallbacks) {}
                        Dashboard::skip(fallbacks);
                    }
                }
                rap_info!(
                    "[rapx::verify] [{progress}/{target_count}] Finished {target_path} ({:.2}s)",
                    budget.elapsed().as_secs_f64()
                );
                continue;
            }

            let mut proved = false;
            if !tried_generic && matches!(kind, FunctionAttemptKind::Monomorphized) {
                tried_generic = true;
                let verdict = VerifyProgress::run(&target_path, task.as_ref(), |progress| {
                    progress.set_phase("preparing generic body");
                    let generic = collector.build_function_target(def_id, None);
                    budget.run(|| {
                        self.verify_function_target(
                            &generic,
                            &loop_errors,
                            budget,
                            progress,
                            ExitVerification::Full,
                        )
                    })
                });
                proved = !malformed_requires
                    && !verdict.limits.timed_out
                    && !verdict.results.is_empty()
                    && verdict.results.iter().all(|result| {
                        result.property.contract_kind() == ContractKind::Option_
                            || result.result.is_proved()
                    });
                if proved {
                    entry = verdict;
                } else if verdict.limits.timed_out {
                    // Abstract calls can affect feasibility. Keep their failures separate.
                    entry
                        .generic_failures
                        .extend(verdict.results.into_iter().filter(|result| {
                            result.property.contract_kind() != ContractKind::Option_
                                && result.result == CheckResult::Failed
                        }));
                }
            }
            if !proved {
                let mut verdict = VerifyProgress::run(&target_path, task.as_ref(), |progress| {
                    budget.run(|| {
                        self.verify_function_target(
                            &target,
                            &loop_errors,
                            budget,
                            progress,
                            ExitVerification::Full,
                        )
                    })
                });
                match kind {
                    FunctionAttemptKind::Generic
                    | FunctionAttemptKind::SymbolicArrayLength { .. } => {}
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
        let mut summary = VerificationSummary::default();
        let mut ordered: Vec<DefId> = function_verdicts.keys().copied().collect();
        ordered.sort_by_cached_key(|&def_id| {
            (
                tcx.def_span(def_id).source_callsite().lo(),
                tcx.def_path_str(def_id),
            )
        });
        for def_id in ordered {
            let FunctionVerdicts {
                results: all_results,
                generic_failures,
                has_obligations,
                missing_target_contract,
                limits,
                ..
            } = function_verdicts.remove(&def_id).unwrap();
            let target_path = fmt_fn_path_with_bounds(self.tcx, def_id);

            if missing_target_contract {
                summary.unknown += 1;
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
                && !limits.assumed_loop_contract
                && !limits.timed_out
            {
                if !has_obligations {
                    summary.sound += 1;
                    rap_info!("============================================================");
                    rap_info!("[rapx::verify] function: {target_path}");
                    rap_info!("============================================================");
                    rap_info!("  result: SOUND (no properties to check)");
                    rap_info!("");
                }
                continue;
            }

            emit_verify_summary(
                &target_path,
                &all_results,
                &generic_failures,
                limits,
                &mut summary,
            );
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
                        summary.unknown += 1;
                        rap_warn!("      result: UNKNOWN (contract or MIR unavailable)");
                        continue;
                    }
                    let target = collector.build_function_target(item.def_id, None);
                    let max_repeat = self.max_repeat_for_target(&target);
                    let mut results = Vec::new();
                    let mut limits = VerificationLimits::default();
                    let budget = TargetTimeBudget::new(self.config.target_timeout);
                    let proofs = LoopProofStatuses::default();
                    run_rounds(max_repeat, budget, |repeat| {
                        let verifier = FunctionVerifier::new(
                            self.tcx,
                            &target,
                            repeat,
                            Rc::clone(&self.config),
                            budget,
                            &proofs,
                        );
                        limits.merge(verifier.limits());
                        results.extend(
                            budget.run(|| verifier.verify_postconditions(&clauses, budget)),
                        );
                        false
                    });
                    limits.timed_out |= budget.expired();
                    emit_results_and_verdict(
                        &self.tcx.def_path_str(item.def_id),
                        &results,
                        limits,
                        &mut summary,
                    );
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
                    summary.unknown += 1;
                    rap_warn!("      result: UNKNOWN (default method body not checked)");
                }
            }
            rap_info!("");
        }
        summary.emit(self.tcx);
    }
}
