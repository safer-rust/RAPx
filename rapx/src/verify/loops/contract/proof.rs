//! Independent induction over supported loops. A proof uses the body and its
//! incoming edges, yielding facts the checkpoint pass can use.

use crate::contract::MirBase as _;
mod builder;
mod cursors;
mod element_cycle;
mod field_bound;
mod index_cursor;
mod nested;
pub(in crate::verify) use nested::prove_in_context;
mod permutation;
mod pointer;
mod range;
mod window;
pub(in crate::verify) use range::preserves_source_storage;
mod reachable;
pub(in crate::verify) mod scalar;

use rustc_middle::{
    mir::{
        BasicBlock, Body, BorrowKind, Local, Location, Operand, Place, ProjectionElem, Rvalue,
        StatementKind, TerminatorKind, UnwindAction,
        visit::{PlaceContext, Visitor},
    },
    ty::{Mutability, TyCtxt, TyKind},
};
use z3::ast::Bool;

use crate::{
    analysis::{
        dataflow::mir_effects::{call_preserves_storage_on_return, drop_preserves_other_storage},
        path::graph::PathGraph,
    },
    compat::{FxHashMap, FxHashSet, MirTerminatorExt as _, typing_env_post_analysis},
    contract::{
        ContractExpr, ContractKind, ContractPlace, ContractProjection, Property, PropertyArg,
        PropertyKind, RelOp,
        loop_annotations::{LoopAnnotation, LoopAnnotationKind, LoopAnnotations},
    },
    def_ids::{
        diagnostic_api,
        lang_api::{self, LangItem},
        other_api,
    },
    limit::{TargetTimeBudget, WHOLE_CFG_PATH_DEPTH_LIMIT},
    proof::{
        cache::PropertyCache,
        query::{PredicateProof, prove_predicate},
        replay::ProofGoal,
    },
    verify::{
        checkpoint::CheckpointLocation,
        display::fmt_contract_call,
        replay::VmCache,
        report::{CheckResult, PropertyCheckResult, UnknownReason},
        target::FunctionTarget,
    },
    vm::{LoopContractStep, LoopProofTarget, LoopStepEffect, RelevantItem, VmExecutor},
};

use super::valued_exits::ValuedExits;
use super::{
    BreakAlternative, BreakExits, LoopProofStatus, LoopProofStatuses, LoopRegion, buffer_element,
    exit_candidates, exit_goals, footprint_with_reads, index_fact, init_buffer, loop_result_slot,
    maybe_uninit_scalar, numeric_fact, returns_slice_metadata, scalar_access, scalar_value,
    slice_metadata_read, stable_buffer_bindings, writes_loop_result,
};

pub(in crate::verify) fn verify_loop_contracts<'tcx>(
    tcx: TyCtxt<'tcx>,
    graph: &PathGraph<'tcx>,
    target: &FunctionTarget<'tcx>,
    annotation_errors: &[(rustc_span::Span, LoopAnnotationKind, String)],
    path_limit: usize,
    budget: TargetTimeBudget,
) -> (
    Vec<PropertyCheckResult<'tcx>>,
    LoopProofStatuses,
    Option<Vec<PropertyCheckResult<'tcx>>>,
) {
    let mut results = annotation_errors
        .iter()
        .map(|(span, kind, message)| PropertyCheckResult {
            checkpoint: CheckpointLocation {
                caller: target.def_id,
                block: BasicBlock::from(0_usize),
            },
            checkpoint_index: 0,
            callee_name: format!("loop contracts({kind} annotation)"),
            path_desc: tcx.sess.source_map().span_to_diagnostic_string(*span),
            property: Property::new_simple(crate::contract::PropertyKind::Unknown),
            result: unknown(&format!("could not bind loop {kind}: {message}")),
        })
        .collect::<Vec<_>>();
    if target.loop_annotations.is_empty() {
        return (results, LoopProofStatuses::default(), None);
    }
    let (proofs, mut statuses, returned) = prove_with_return(
        graph,
        target.body,
        &target.loop_annotations,
        &target.caller_requires,
        path_limit,
        budget,
        LoopProofMode::Reachable,
    );
    results.extend(proofs);
    // Unbound source clauses may belong to any of this function's loops.
    if !annotation_errors.is_empty() {
        for status in statuses.values_mut() {
            *status = LoopProofStatus {
                refuted: status.refuted,
                ..LoopProofStatus::default()
            };
        }
    }
    let exit = returned.and_then(|proof| {
        if !annotation_errors.is_empty() || target.loop_annotations.len() != 1 {
            return None;
        }
        let status = statuses.get_mut(&proof.header)?;
        let exit = builder::direct_return(graph, target, proof)?;
        status.invariant = true;
        Some(exit)
    });
    if target.loop_annotations.len() == 1
        && annotation_errors.is_empty()
        && let Some((&header, status)) = statuses.iter_mut().next()
        && status.invariant
        && !status.refuted
    {
        status.slice_walk = super::slice_walk::prove_accesses(graph, target, header).is_some();
    }
    (results, statuses, exit)
}

#[derive(Clone, Copy)]
pub(crate) enum LoopProofMode {
    Induction,
    Reachable,
    CalleeExits,
}

/// Prove contracts in an SCC-initialized graph using the supplied function-entry facts.
pub(crate) fn prove_loop_contracts<'tcx>(
    graph: &PathGraph<'tcx>,
    body: Option<&'tcx Body<'tcx>>,
    annotations: &LoopAnnotations<'tcx>,
    entry_facts: &[Property<'tcx>],
    path_limit: usize,
    budget: TargetTimeBudget,
    mode: LoopProofMode,
) -> LoopProofStatuses {
    prove_with_return(
        graph,
        body,
        annotations,
        entry_facts,
        path_limit,
        budget,
        mode,
    )
    .1
}

/// Only the top-level verifier can use the accumulator at a function return.
/// Other clients consume just loop-local evidence.
fn prove_with_return<'tcx>(
    graph: &PathGraph<'tcx>,
    body: Option<&'tcx Body<'tcx>>,
    annotations: &LoopAnnotations<'tcx>,
    entry_facts: &[Property<'tcx>],
    path_limit: usize,
    budget: TargetTimeBudget,
    mode: LoopProofMode,
) -> (
    Vec<PropertyCheckResult<'tcx>>,
    LoopProofStatuses,
    Option<builder::BuilderReturn<'tcx>>,
) {
    let mut returned = None;
    let mut statuses = LoopProofStatuses::default();
    let mut verifier = LoopVerifier {
        graph,
        cache: VmCache::new(graph.tcx(), graph.def_id(), body, budget),
        path_limit,
        report_results: matches!(mode, LoopProofMode::Reachable),
        function_requires: entry_facts,
        entry_facts: entry_facts
            .iter()
            .filter(|fact| {
                fact.contract_kind() == ContractKind::Precond
                    && (numeric_fact(graph, fact) || index_fact(fact))
            })
            .cloned()
            .collect(),
        entry_init: entry_facts
            .iter()
            .filter(|fact| {
                fact.contract_kind() == ContractKind::Precond
                    && init_buffer(fact, graph.cfg.body()).is_some()
            })
            .cloned()
            .collect(),
        ignored_control: FxHashSet::default(),
        results: Vec::new(),
    };
    let mut loops: Vec<_> = annotations.iter().collect();
    loops.sort_by_key(|(header, _)| **header);
    for (&header, clauses) in loops {
        if budget.expired() {
            break;
        }
        let target = LoopProofTarget {
            def_id: graph.def_id(),
            header,
        };
        if body.is_none()
            && annotations.len() == 1
            && matches!(mode, LoopProofMode::Reachable)
            && let [clause] = clauses.as_slice()
            && clause.site.name == LoopAnnotationKind::Invariant
            && let Some(proof) = verifier.prove_cursor_induction(&target, &clause.properties)
        {
            statuses.insert(
                header,
                LoopProofStatus {
                    invariant: true,
                    checkpoint_induction: Some(proof),
                    ..LoopProofStatus::default()
                },
            );
            continue;
        }
        let candidates = exit_candidates(clauses, graph);
        let mut status = verifier.verify(header, clauses, &candidates, mode, &mut returned);
        if matches!(mode, LoopProofMode::CalleeExits)
            && status.invariant
            && clauses.iter().all(|clause| {
                clause.site.name == LoopAnnotationKind::Invariant
                    && !clause.properties.is_empty()
                    && clause
                        .properties
                        .iter()
                        .all(|fact| numeric_fact(graph, fact))
            })
        {
            status.exchange = permutation::prove(graph, header, clauses[0].site.loop_span);
        }
        let memory: Vec<_> = clauses
            .iter()
            .flat_map(|clause| &clause.properties)
            .filter(|goal| goal.kind() == Some(PropertyKind::LoopEntryRangeEq))
            .collect();
        if !memory.is_empty() {
            let result = match range::prove_memory(graph, header, &memory) {
                Ok((exit, exchange, exchanged)) => {
                    let proved = range::exchange_has_entry_fact(graph, &exchange, entry_facts);
                    // Caller replay independently checks the instantiated ranges.
                    if exchanged {
                        status.exchange = Some((exit, exchange));
                    }
                    if proved {
                        CheckResult::ProvedByRule
                    } else {
                        unknown("mem needs disjoint chunk ranges at loop entry")
                    }
                }
                Err(reason) => unknown(reason),
            };
            status.invariant &= result.is_proved();
            for goal in memory {
                verifier.record(
                    &target,
                    "invariant",
                    "memory range induction".into(),
                    goal,
                    result.clone(),
                );
            }
        }
        let has_break_goals = clauses
            .iter()
            .any(|clause| clause.site.break_span.is_some());
        for goal in exit_goals(clauses) {
            if has_break_goals && status.break_exits.is_some() {
                continue;
            }
            if status
                .exit_facts
                .iter()
                .any(|&index| &candidates[index] == goal)
            {
                continue;
            }
            verifier.record(
                &target,
                "normal exit",
                "exit coverage incomplete".into(),
                goal,
                unknown("could not prove the loop exit condition"),
            );
        }
        if has_break_goals && status.break_exits.is_none() {
            for goal in clauses
                .iter()
                .filter(|clause| clause.site.break_span.is_some())
                .flat_map(|clause| &clause.properties)
            {
                verifier.record(
                    &target,
                    "break exit",
                    "exit coverage incomplete".into(),
                    goal,
                    unknown("could not prove the annotated break condition"),
                );
            }
        }
        statuses.insert(header, status);
    }
    let induction_results = verifier.results.len();
    if !matches!(mode, LoopProofMode::Induction)
        && verifier
            .results
            .iter()
            .any(|result| !result.result.is_proved())
        && !verifier
            .results
            .iter()
            .any(|result| result.result == CheckResult::Failed)
    {
        let reachable = verifier.prove_reachable_loop_invariants(
            annotations,
            matches!(mode, LoopProofMode::CalleeExits),
        );
        let fallback = reachable.or_else(|| {
            verifier.results.truncate(induction_results);
            verifier.prove_nested_scalars(annotations)
        });
        let results = verifier.results.split_off(induction_results);
        if let Some(proved) = fallback {
            verifier
                .results
                .retain(|result| !proved.contains_key(&result.checkpoint.block));
            verifier.results.extend(results);
            statuses.extend(proved);
        }
        // An unsupported cursor in one loop must not prevent another
        // loop from using the reachable-state induction proof.
        let mut headers: Vec<_> = annotations.keys().copied().collect();
        headers.sort_unstable();
        for header in headers {
            if budget.expired()
                || statuses
                    .get(&header)
                    .is_some_and(|status| status.invariant || status.refuted)
                || !verifier
                    .results
                    .iter()
                    .any(|result| result.checkpoint.block == header && !result.result.is_proved())
            {
                continue;
            }
            let selected = [(header, annotations[&header].clone())]
                .into_iter()
                .collect();
            let start = verifier.results.len();
            let proof = verifier.prove_reachable_loop_invariants(
                &selected,
                matches!(mode, LoopProofMode::CalleeExits),
            );
            let results = verifier.results.split_off(start);
            let Some(status) = proof.and_then(|mut statuses| statuses.remove(&header)) else {
                continue;
            };
            if !status.invariant && !status.refuted {
                continue;
            }
            verifier
                .results
                .retain(|result| result.checkpoint.block != header);
            verifier.results.extend(results);
            statuses.insert(header, status);
        }
        if matches!(mode, LoopProofMode::Reachable) {
            verifier.prove_numeric_cursor_obligations(annotations);
        }
    }
    // Try auxiliary pointer induction only after discharging the annotated
    // goals. Never assume a conjecture or use one to elide loop iterations.
    if matches!(mode, LoopProofMode::Reachable) && !budget.expired() {
        for (&header, clauses) in annotations {
            if !statuses
                .get(&header)
                .is_some_and(|s| s.invariant && s.checkpoint_induction.is_none())
                || !clauses
                    .iter()
                    .flat_map(|c| &c.properties)
                    .all(|p| p.kind() == Some(PropertyKind::ValidNum))
            {
                continue;
            }
            if let Some(goals) = verifier.link_candidates(header) {
                let target = LoopProofTarget {
                    def_id: graph.def_id(),
                    header,
                };
                let incoming = verifier.entry_paths(header);
                verifier.verify_pointer_invariants(&target, &goals, incoming.as_deref(), true);
            }
        }
    }
    (verifier.results, statuses, returned)
}

struct LoopVerifier<'a, 'tcx> {
    graph: &'a PathGraph<'tcx>,
    cache: VmCache<'tcx>,
    path_limit: usize,
    report_results: bool,
    function_requires: &'a [Property<'tcx>],
    entry_facts: Vec<Property<'tcx>>,
    entry_init: Vec<Property<'tcx>>,
    ignored_control: FxHashSet<Location>,
    results: Vec<PropertyCheckResult<'tcx>>,
}

/// Locals and input buffers whose effects are accounted for by a proof of
/// every direct edge leaving a loop SCC.
struct DirectExitFrame {
    havoc: Vec<Local>,
    buffers: Vec<Local>,
    range_start: Option<Local>,
}

type IndexedReads<'tcx> = FxHashMap<Location, Option<RelevantItem<'tcx>>>;

#[derive(Clone, Default)]
struct LoopProofPath<'tcx> {
    blocks: Vec<usize>,
    /// A failed recognition prevents replay of this path.
    reads: Option<IndexedReads<'tcx>>,
}

impl<'tcx> LoopVerifier<'_, 'tcx> {
    fn verify(
        &mut self,
        header: BasicBlock,
        clauses: &[LoopAnnotation<'tcx>],
        candidates: &[Property<'tcx>],
        mode: LoopProofMode,
        returned: &mut Option<builder::BuilderReturn<'tcx>>,
    ) -> LoopProofStatus {
        let (pointer_invariants, invariants): (Vec<_>, Vec<_>) = clauses
            .iter()
            .filter(|clause| clause.site.name == LoopAnnotationKind::Invariant)
            .flat_map(|clause| &clause.properties)
            .filter(|goal| goal.kind() != Some(PropertyKind::LoopEntryRangeEq))
            .cloned()
            .partition(|fact| {
                matches!(
                    fact.kind(),
                    Some(
                        PropertyKind::Align
                            | PropertyKind::Allocated
                            | PropertyKind::Typed
                            | PropertyKind::Owning
                            | PropertyKind::Alias
                            | PropertyKind::NonOverlap
                    )
                )
            });
        let induction = LoopProofTarget {
            def_id: self.graph.def_id(),
            header,
        };
        let explicit_invariant = !pointer_invariants.is_empty() || !invariants.is_empty();
        if (explicit_invariant || matches!(mode, LoopProofMode::Reachable))
            && clauses
                .iter()
                .all(|clause| clause.site.name == LoopAnnotationKind::Invariant)
            && let Some(proof) =
                self.prove_builder_loop(&induction, &pointer_invariants, &invariants)
        {
            *returned = Some(proof);
            return LoopProofStatus {
                // An inferred builder covers the loop only once its direct
                // return is verified.
                invariant: explicit_invariant,
                ..LoopProofStatus::default()
            };
        }
        let (field_invariants, invariants): (Vec<_>, Vec<_>) = invariants
            .into_iter()
            .partition(|fact| reads_struct_field(self.graph, fact));
        let obligations: Vec<_> = invariants.iter().collect();
        let first_independent_result = self.results.len();
        let can_summarize = pointer_invariants.is_empty() && field_invariants.is_empty();
        let entry_paths = if can_summarize {
            None
        } else {
            self.entry_paths(header)
        };
        let (pointer_invariants_proved, max_backedges) = self.verify_pointer_invariants(
            &induction,
            &pointer_invariants,
            entry_paths.as_deref(),
            false,
        );
        let field_invariants_proved =
            self.verify_field_invariants(&induction, &field_invariants, entry_paths.as_deref());
        if self.results[first_independent_result..]
            .iter()
            .any(|result| result.result == CheckResult::Failed)
        {
            return LoopProofStatus {
                refuted: true,
                ..LoopProofStatus::default()
            };
        }
        let independent_invariants_proved = pointer_invariants_proved && field_invariants_proved;
        // Replaying reachable heap states can prove an invariant, but it
        // does not establish a heap effect that can replace the loop body.
        let has_break_goals = clauses
            .iter()
            .any(|clause| clause.site.break_span.is_some());
        self.ignored_control = if has_break_goals {
            range::unused_range_control(self.graph, header).unwrap_or_default()
        } else {
            FxHashSet::default()
        };
        let valued = ValuedExits::recognize(self.graph, header, clauses);
        if let Some(valued) = &valued {
            self.ignored_control.extend(&valued.omitted);
        }
        if let Some(status) = self.prove_range_invariant(
            &induction,
            &invariants,
            can_summarize && !matches!(mode, LoopProofMode::Induction),
        ) {
            return if can_summarize {
                status
            } else {
                LoopProofStatus {
                    invariant: status.invariant && independent_invariants_proved,
                    refuted: status.refuted,
                    ..LoopProofStatus::default()
                }
            };
        }

        let body = self.graph.cfg.body();
        let mut buffers: Vec<_> = obligations
            .iter()
            .filter_map(|fact| init_buffer(fact, body))
            .collect();
        buffers.sort();
        buffers.dedup();
        let index_arrays = invariants
            .iter()
            .filter(|fact| matches!(fact.kind(), Some(PropertyKind::IndicesInBound | PropertyKind::NonOverlapPrefix)))
            .filter_map(|fact| {
                let PropertyArg::Expr(ContractExpr::Place(place)) = fact.args().first()? else {
                    return None;
                };
                let local = place.base.to_local();
                (place.projections.is_empty()
                    && (1..=body.arg_count).contains(&local.as_usize())
                    && matches!(body.local_decls[local].ty.kind(), TyKind::Ref(_, array, Mutability::Not)
                        if matches!(array.kind(), TyKind::Array(element, _) if element.is_usize()))
                    && stable_buffer_bindings(body, &[local]))
                    .then_some(local)
            })
            .collect();
        let mut incoming = None;
        if !obligations.is_empty() && stable_buffer_bindings(body, &buffers) {
            incoming = if can_summarize {
                self.entry_paths(header)
            } else {
                entry_paths
            }
            .map(|paths| self.plan_paths(paths, &buffers, &index_arrays));
        }

        let empty_prefix = [LoopProofPath::default()];
        // Initiation uses the actual incoming paths and no loop hypothesis.
        let first = self.results.len();
        let projected_entry = !obligations.is_empty()
            && self.check_paths(
                &induction,
                "first entry",
                incoming.as_deref(),
                &obligations,
                None,
                &buffers,
                Some(&empty_prefix),
                true,
            );

        let entry_results = &self.results[first..];
        let entry_proved = (obligations.is_empty() || !entry_results.is_empty())
            && entry_results.iter().all(|result| result.result.is_proved());
        let refuted = entry_results
            .iter()
            .any(|result| result.result == CheckResult::Failed);
        if refuted || invariants.is_empty() {
            return LoopProofStatus {
                invariant: !refuted
                    && independent_invariants_proved
                    && (!pointer_invariants.is_empty() || !field_invariants.is_empty()),
                max_backedges: max_backedges.filter(|_| !refuted && independent_invariants_proved),
                refuted,
                ..LoopProofStatus::default()
            };
        }
        if invariants.iter().any(index_fact) && reentered_from_outside(self.graph, header) {
            for fact in &invariants {
                self.record(
                    &induction,
                    "backedge",
                    "enclosing loop entry".into(),
                    fact,
                    unknown("index invariants need an inductive entry from the enclosing loop"),
                );
            }
            return LoopProofStatus::default();
        }
        let normal = (!candidates.is_empty() || has_break_goals)
            .then(|| {
                if let Some(valued) = &valued {
                    return Some((
                        valued.blocks.clone(),
                        [valued.continuation].into_iter().collect(),
                    ));
                }
                let region = LoopRegion::new(self.graph, header)?;
                region.normal_exits(self.graph, clauses.first()?.site.loop_span?)
            })
            .flatten();
        // Early exits can have effects that prevent a summary without preventing
        // the ordinary backedge proof.
        let mut iteration = None;
        let mut proved_writes = None;
        for exits in normal.into_iter().map(Some).chain([None]) {
            let Some(paths) = self.iteration_paths(header, &invariants, exits) else {
                continue;
            };
            let paths = self.plan_paths(paths, &buffers, &index_arrays);
            let traversed = paths
                .iter()
                .flat_map(|path| path.blocks[..path.blocks.len() - 1].iter().copied())
                .collect();
            let reads = paths
                .iter()
                .try_fold(FxHashSet::default(), |mut reads, path| {
                    reads.extend(path.reads.as_ref()?.keys().copied());
                    Some(reads)
                });
            let footprint = reads.and_then(|reads| {
                footprint_with_reads(
                    self.graph.tcx(),
                    body,
                    &traversed,
                    !buffers.is_empty(),
                    &reads,
                    &self.ignored_control,
                )
                .filter(|(_, writes)| writes.iter().all(|local| buffers.contains(local)))
            });
            if buffers.is_empty() || footprint.is_some() {
                iteration = Some(paths);
                proved_writes = footprint;
                break;
            }
        }
        let havoc = proved_writes
            .as_ref()
            .map(|(locals, _)| locals.clone())
            .unwrap_or_else(|| {
                body.local_decls
                    .iter_enumerated()
                    .filter_map(|(local, decl)| scalar_value(decl.ty).then_some(local))
                    .collect()
            });
        let head = LoopContractStep {
            target: induction.clone(),
            frame_entry: 0,
            kind: LoopAnnotationKind::Invariant,
            proved: false,
            effect: LoopStepEffect::Facts {
                havoc,
                buffers: buffers.clone(),
                facts: invariants.clone(),
                range_start: None,
                valued_exits: Vec::new(),
            },
        };
        // Preserve lengths and other stable scalars from each real entry.
        // The loop step still replaces written scalars and buffer contents.
        let prefixes =
            if !buffers.is_empty() || (!index_arrays.is_empty() && proved_writes.is_some()) {
                incoming.as_deref()
            } else {
                Some(empty_prefix.as_slice())
            };
        let phases: Option<(Vec<_>, Vec<_>)> = iteration.map(|paths| {
            paths
                .into_iter()
                .partition(|path| path.blocks.last() == Some(&header.as_usize()))
        });
        let first_backedge = self.results.len();
        let projected_backedge = if entry_proved
            && !reentered_from_outside(self.graph, header)
            && let [property] = invariants.as_slice()
            && let Some(incoming) = &incoming
            && let Some((backedges, _)) = &phases
            && self
                .preserves_field_snapshot_bound(property, incoming, backedges)
                .is_some()
        {
            self.record(
                &induction,
                "backedge",
                "snapshot of bounded receiver field".into(),
                property,
                CheckResult::ProvedByRule,
            );
            true
        } else {
            self.check_paths(
                &induction,
                "backedge",
                phases.as_ref().map(|(backedges, _)| backedges.as_slice()),
                &obligations,
                Some(&head),
                &buffers,
                prefixes,
                true,
            )
        };
        let backedge_results = &self.results[first_backedge..];
        let invariant = independent_invariants_proved
            && entry_proved
            && !backedge_results.is_empty()
            && backedge_results
                .iter()
                .all(|result| result.result.is_proved());
        let mut exit_facts = Vec::new();
        let mut break_exits = None;
        // A scalar projection establishes invariants but does not track the
        // changes to memory that an exit summary would have to reproduce.
        if invariant
            && can_summarize
            && !projected_entry
            && !projected_backedge
            && proved_writes.is_some()
            && let Some((_, exit_paths)) = phases.as_ref()
            && !exit_paths.is_empty()
        {
            if has_break_goals {
                break_exits = self.check_break_exits(
                    &induction,
                    clauses,
                    exit_paths,
                    &head,
                    prefixes,
                    valued.as_ref(),
                );
            }
            for (index, candidate) in candidates.iter().enumerate() {
                let first = self.results.len();
                self.check_paths(
                    &induction,
                    "normal exit",
                    Some(exit_paths),
                    &[candidate],
                    Some(&head),
                    &buffers,
                    prefixes,
                    false,
                );
                let checked = &self.results[first..];
                if !checked.is_empty() && checked.iter().all(|result| result.result.is_proved()) {
                    exit_facts.push(index);
                } else {
                    // A failed candidate is not a source-level obligation.
                    self.results.truncate(first);
                }
            }
        }
        let complete = !self.cache.budget.expired();
        LoopProofStatus {
            invariant: invariant && complete,
            exit_facts: if complete { exit_facts } else { Vec::new() },
            proved_writes: proved_writes.filter(|_| can_summarize),
            break_exits,
            ..LoopProofStatus::default()
        }
    }

    /// Report the operations the storage-preservation rule cannot cross.
    /// This is only a diagnostic after stronger backedge proofs have failed.
    fn unproved_backedge(&self, header: BasicBlock) -> CheckResult {
        let Some(region) = LoopRegion::new(self.graph, header) else {
            return CheckResult::Unknown(UnknownReason::UnsupportedProperty);
        };
        let tcx = self.graph.tcx();
        let body = self.graph.cfg.body();
        let caller = self.graph.def_id();
        let env = typing_env_post_analysis(tcx, caller);
        let mut blocks: Vec<_> = region.blocks.into_iter().collect();
        blocks.sort_unstable();
        let mut effects = Vec::new();
        for index in blocks {
            if self.cache.budget.expired() {
                return unknown("loop proof budget expired");
            }
            let block = BasicBlock::from_usize(index);
            let term = body.basic_blocks[block].rapx_terminator();
            match &term.kind {
                TerminatorKind::Call { func, .. }
                    if !call_preserves_storage_on_return(tcx, caller, func) =>
                {
                    effects.push(format!("{block:?}: storage effects of {func:?}"));
                }
                TerminatorKind::Drop { place, .. } => {
                    let ty = place.ty(&body.local_decls, tcx).ty;
                    if !drop_preserves_other_storage(tcx, env, ty) {
                        effects.push(format!("{block:?}: drop of {ty}"));
                    }
                }
                _ => {}
            }
        }
        if effects.is_empty() {
            CheckResult::Unknown(UnknownReason::UnsupportedProperty)
        } else {
            CheckResult::Unknown(UnknownReason::UnsupportedEffect(effects))
        }
    }

    /// Check field predicates at the first visit and preserve them when the
    /// loop's write footprint leaves every operand unchanged.
    fn verify_field_invariants(
        &mut self,
        target: &LoopProofTarget,
        invariants: &[Property<'tcx>],
        incoming: Option<&[Vec<usize>]>,
    ) -> bool {
        if invariants.is_empty() {
            return true;
        }
        let budget = self.cache.budget;
        let entries = self.replay_loop_entries(incoming);
        let region = non_reentrant_loop_region(self.graph, target.header);
        let stable = region.as_ref().and_then(|region| {
            footprint_with_reads(
                self.graph.tcx(),
                self.graph.cfg.body(),
                &region.blocks,
                false,
                &FxHashSet::default(),
                &FxHashSet::default(),
            )
        });
        let backedges = region.and_then(|region| {
            self.iteration_paths(
                target.header,
                &[],
                Some((region.blocks, FxHashSet::default())),
            )
        });
        let mut unsupported = None;
        let mut all_proved = true;
        for property in invariants {
            let result = match &entries {
                Ok(states) => states
                    .iter()
                    .fold(CheckResult::ProvedByRule, |result, state| {
                        let checked = if budget.expired() {
                            unknown("loop entry proof budget expired")
                        } else {
                            check_contract_state(
                                None,
                                state,
                                &PropertyCache::default(),
                                property,
                                false,
                                false,
                            )
                        };
                        result.and(checked)
                    }),
                Err(reason) => unknown(reason),
            };
            let preserved = result.is_proved()
                && stable.as_ref().is_some_and(|(writes, _)| {
                    !numeric_places_match(property, |place| writes.contains(&place.base.to_local()))
                });
            let refreshed = result.is_proved()
                && backedges
                    .as_deref()
                    .is_some_and(|paths| field_snapshot_refreshed(self.graph, property, paths));
            let bound = if result.is_proved()
                && !preserved
                && !refreshed
                && let Some(paths) = &backedges
            {
                field_bound::preserved(self.graph, property, paths, self.path_limit, budget)
            } else {
                Err(None)
            };
            let non_increasing = bound.is_ok();
            all_proved &= preserved || refreshed || non_increasing;
            self.record(
                target,
                "first entry",
                "incoming paths".into(),
                property,
                result,
            );
            self.record(
                target,
                "backedge",
                if refreshed {
                    "field snapshot refreshed"
                } else if non_increasing {
                    "field upper bound preserved"
                } else {
                    "field write footprint"
                }
                .into(),
                property,
                if preserved || refreshed || non_increasing {
                    CheckResult::ProvedByRule
                } else if let Err(Some(block)) = bound
                    && let TerminatorKind::Call { func, .. } = &self.graph.cfg.body().basic_blocks
                        [block]
                        .rapx_terminator()
                        .kind
                {
                    unknown(&format!(
                        "{block:?}: field bound not proved across {func:?}"
                    ))
                } else {
                    unsupported
                        .get_or_insert_with(|| self.unproved_backedge(target.header))
                        .clone()
                },
            );
        }
        all_proved
    }

    fn check_break_exits(
        &mut self,
        target: &LoopProofTarget,
        clauses: &[LoopAnnotation<'tcx>],
        paths: &[LoopProofPath<'tcx>],
        head: &LoopContractStep<'tcx>,
        prefixes: Option<&[LoopProofPath<'tcx>]>,
        valued: Option<&ValuedExits>,
    ) -> Option<BreakExits> {
        let body = self.graph.cfg.body();
        let span = clauses.first()?.site.loop_span?;
        let unit_slot = valued
            .is_none()
            .then(|| loop_result_slot(body, target.header, span))
            .flatten();
        let writes: Vec<_> = paths
            .iter()
            .map(|path| {
                if let Some(valued) = valued {
                    return valued
                        .write_on_path(&path.blocks)
                        .map(|(span, result)| (span, Some(result)));
                }
                let slot = unit_slot?;
                path.blocks.iter().rev().find_map(|&block| {
                    body.basic_blocks[BasicBlock::from_usize(block)]
                        .statements
                        .iter()
                        .rev()
                        .find(|statement| writes_loop_result(statement, slot, span))
                        .map(|statement| (statement.source_info.span.source_callsite(), None))
                })
            })
            .collect::<Option<Vec<_>>>()?;
        if clauses
            .iter()
            .filter_map(|clause| clause.site.break_span)
            .any(|site| !writes.iter().any(|&(write, _)| site.contains(write)))
        {
            return None;
        }
        let marked = |write| {
            clauses.iter().any(|clause| {
                clause
                    .site
                    .break_span
                    .is_some_and(|site| site.contains(write))
            })
        };
        let mut per_path: Vec<_> = writes
            .iter()
            .map(|&(_, result)| BreakAlternative {
                facts: Vec::new(),
                result: result.cloned(),
            })
            .collect();
        for (clause_index, clause) in clauses.iter().enumerate() {
            let phase = match clause.site.name {
                LoopAnnotationKind::BreakExit => "break exit",
                LoopAnnotationKind::Exit => "default exit",
                _ => continue,
            };
            let selected: Vec<_> = paths
                .iter()
                .enumerate()
                .zip(&writes)
                .filter(|&(_, &(write, _))| {
                    clause
                        .site
                        .break_span
                        .map_or_else(|| !marked(write), |site| site.contains(write))
                })
                .map(|((index, path), _)| (index, path.clone()))
                .collect();
            if selected.is_empty() {
                continue;
            }
            let (indices, selected): (Vec<_>, Vec<_>) = selected.into_iter().unzip();
            for (goal_index, goal) in clause.properties.iter().enumerate() {
                let first = self.results.len();
                self.check_paths(
                    target,
                    phase,
                    Some(&selected),
                    &[goal],
                    Some(head),
                    head.buffers(),
                    prefixes,
                    false,
                );
                let checks = &self.results[first..];
                if numeric_fact(self.graph, goal)
                    && !checks.is_empty()
                    && checks.iter().all(|check| check.result.is_proved())
                {
                    for &index in &indices {
                        per_path[index].facts.push((clause_index, goal_index));
                    }
                }
            }
        }
        let mut seen = FxHashSet::default();
        let alternatives = per_path
            .into_iter()
            .filter(|alternative| {
                seen.insert((alternative.facts.clone(), alternative.result.clone()))
            })
            .collect();
        Some(BreakExits {
            alternatives,
            valued: valued.map(|layout| (layout.blocks.clone(), layout.continuation)),
        })
    }

    fn plan_paths(
        &self,
        paths: Vec<Vec<usize>>,
        buffers: &[Local],
        index_arrays: &FxHashSet<Local>,
    ) -> Vec<LoopProofPath<'tcx>> {
        paths
            .into_iter()
            .map(|blocks| LoopProofPath {
                reads: if self.cache.budget.expired() {
                    None
                } else {
                    self.indexed_reads(&blocks, buffers, index_arrays)
                },
                blocks,
            })
            .collect()
    }

    fn iteration_paths(
        &self,
        header: BasicBlock,
        invariants: &[Property<'tcx>],
        normal: Option<(FxHashSet<usize>, FxHashSet<usize>)>,
    ) -> Option<Vec<Vec<usize>>> {
        let body = self.graph.cfg.body();
        if !invariants.iter().all(|fact| {
            numeric_fact(self.graph, fact) || index_fact(fact) || init_buffer(fact, body).is_some()
        }) {
            return None;
        }
        let (mut blocks, exits) = if let Some(normal) = normal {
            normal
        } else {
            (
                LoopRegion::new(self.graph, header)?.blocks,
                FxHashSet::default(),
            )
        };
        blocks.extend(&exits);
        enumerate(
            self.graph,
            header.as_usize(),
            self.path_limit,
            self.cache.budget,
            |path| {
                path.len() > 1
                    && path
                        .last()
                        .is_some_and(|end| *end == header.as_usize() || exits.contains(end))
            },
            &blocks,
        )
    }

    #[allow(clippy::too_many_arguments)]
    fn check_paths(
        &mut self,
        target: &LoopProofTarget,
        phase: &str,
        paths: Option<&[LoopProofPath<'tcx>]>,
        obligations: &[&Property<'tcx>],
        head: Option<&LoopContractStep<'tcx>>,
        buffers: &[Local],
        prefixes: Option<&[LoopProofPath<'tcx>]>,
        allow_scalar_projection: bool,
    ) -> bool {
        let paths = paths.zip(prefixes).filter(|(paths, prefixes)| {
            paths.len().saturating_mul(prefixes.len()) <= self.path_limit
        });
        let Some((paths, prefixes)) = paths else {
            for &property in obligations {
                self.record(
                    target,
                    phase,
                    "coverage incomplete".into(),
                    property,
                    unknown("loop proof needs complete acyclic path coverage for this phase"),
                );
            }
            return false;
        };
        let project_scalars = allow_scalar_projection
            && buffers.is_empty()
            && obligations
                .iter()
                .all(|fact| numeric_fact(self.graph, fact));
        let replay_index_entry = obligations.iter().any(|fact| index_fact(fact));
        let mut projected = false;
        for (prefix, path) in prefixes
            .iter()
            .flat_map(|prefix| paths.iter().map(move |path| (prefix, path)))
        {
            if self.cache.budget.expired() {
                return projected;
            }
            let full_entry = head.is_none() && prefix.blocks.is_empty();
            let mut projected_path = false;
            let mut replay = |path: &LoopProofPath<'tcx>, head: Option<&LoopContractStep<'tcx>>| {
                self.items(path, head, buffers)
                    .or_else(|| {
                        (replay_index_entry && head.is_none())
                            .then(|| self.entry_items(&path.blocks))
                            .flatten()
                    })
                    .or_else(|| {
                        let items = project_scalars
                            .then(|| scalar::items(self.graph, &path.blocks, head))
                            .flatten()?;
                        projected_path = true;
                        Some(items)
                    })
                    .or_else(|| {
                        (full_entry && project_scalars)
                            .then(|| self.numeric_entry_items(&path.blocks))
                            .flatten()
                    })
            };
            let items = replay(prefix, None).and_then(|mut before| {
                before.extend(replay(path, head)?);
                Some(before)
            });
            let description = if prefix.blocks.is_empty() {
                format!("{:?}", path.blocks)
            } else {
                format!("{:?} then {:?}", prefix.blocks, path.blocks)
            };
            let Some(mut items) = items else {
                for &property in obligations {
                    self.record(
                        target,
                        phase,
                        description.clone(),
                        property,
                        unknown("loop proof cannot replay this MIR path"),
                    );
                }
                continue;
            };
            projected |= projected_path;
            let starts_at_entry = head.is_none() || !prefix.blocks.is_empty();
            let entry_facts = if starts_at_entry {
                let body = self.graph.cfg.body();
                let facts: Vec<_> = self
                    .entry_init
                    .iter()
                    .filter(|fact| {
                        init_buffer(fact, body).is_some_and(|local| buffers.contains(&local))
                    })
                    .cloned()
                    .collect();
                if !facts.is_empty() {
                    items.insert(
                        0,
                        RelevantItem::LoopContract(LoopContractStep {
                            target: target.clone(),
                            frame_entry: 0,
                            kind: LoopAnnotationKind::Invariant,
                            proved: false,
                            effect: LoopStepEffect::Facts {
                                havoc: Vec::new(),
                                buffers: Vec::new(),
                                facts,
                                range_start: None,
                                valued_exits: Vec::new(),
                            },
                        }),
                    );
                }
                self.entry_facts.clone()
            } else {
                Vec::new()
            };
            let budget = self.cache.budget;
            let goal = self.cache.states_for(ProofGoal { items, entry_facts });
            if budget.expired() {
                return projected;
            }
            let mut results: Vec<_> = obligations
                .iter()
                .map(|&property| {
                    goal.iter()
                        .map(|(state, cache)| {
                            check_contract_state(
                                Some(self.graph),
                                state,
                                cache,
                                property,
                                head.is_some(),
                                projected_path,
                            )
                        })
                        .fold(CheckResult::ProvedByRule, CheckResult::and)
                })
                .collect();
            // A projected prefix can lose relationships established inside a
            // call. Retry unproved entry facts with the original MIR.
            if projected_path
                && full_entry
                && results.iter().any(|result| !result.is_proved())
                && let Some(items) = self.numeric_entry_items(&path.blocks)
            {
                let states = self.cache.states_for(ProofGoal {
                    items,
                    entry_facts: self.function_requires.to_vec(),
                });
                for (&property, result) in obligations.iter().zip(&mut results) {
                    if result.is_proved() || states.is_empty() {
                        continue;
                    }
                    let replayed = states
                        .iter()
                        .map(|(state, cache)| {
                            if budget.expired() {
                                return unknown("loop entry proof budget expired");
                            }
                            check_contract_state(
                                Some(self.graph),
                                state,
                                cache,
                                property,
                                false,
                                false,
                            )
                        })
                        .fold(CheckResult::ProvedByRule, CheckResult::and);
                    if replayed.is_proved() {
                        *result = replayed;
                    }
                }
            }
            for (&property, result) in obligations.iter().zip(results) {
                self.record(target, phase, description.clone(), property, result);
            }
        }
        projected
    }

    /// Replay real incoming paths with the ordinary VM, including iterator constructors.
    fn entry_items(&self, path: &[usize]) -> Option<Vec<RelevantItem<'tcx>>> {
        self.path_items(path, false)
    }

    fn entry_paths(&self, header: BasicBlock) -> Option<Vec<Vec<usize>>> {
        entry_paths_to(
            self.graph,
            header.as_usize(),
            self.path_limit,
            self.cache.budget,
        )
    }

    fn path_items(&self, path: &[usize], allow_drop: bool) -> Option<Vec<RelevantItem<'tcx>>> {
        let def_id = self.graph.def_id();
        let body = self.graph.cfg.body();
        let mut items = Vec::new();
        for edge in path.windows(2) {
            let block = BasicBlock::from_usize(edge[0]);
            let next = BasicBlock::from_usize(edge[1]);
            let data = &body.basic_blocks[block];
            if data.is_cleanup || body.basic_blocks[next].is_cleanup {
                return None;
            }
            match &data.rapx_terminator().kind {
                TerminatorKind::Goto { .. } | TerminatorKind::SwitchInt { .. } => {}
                TerminatorKind::Assert { target, .. }
                | TerminatorKind::Call {
                    target: Some(target),
                    ..
                } if *target == next => {}
                TerminatorKind::Drop { target, .. } if allow_drop && *target == next => {}
                _ => return None,
            }
            items.extend(
                (0..data.statements.len()).map(|stmt_index| RelevantItem::Statement {
                    def_id,
                    block,
                    global_block: Some(edge[0]),
                    stmt_index,
                }),
            );
            items.push(RelevantItem::Terminator {
                def_id,
                block,
                global_block: Some(edge[0]),
                switch_succ: Some(next),
            });
        }
        Some(items)
    }

    fn items(
        &self,
        path: &LoopProofPath<'tcx>,
        head: Option<&LoopContractStep<'tcx>>,
        buffers: &[Local],
    ) -> Option<Vec<RelevantItem<'tcx>>> {
        if path.blocks.is_empty() {
            return Some(Vec::new());
        }
        let tcx = self.graph.tcx();
        let body = self.graph.cfg.body();
        let traversed = &path.blocks[..path.blocks.len() - 1];
        let memory = !buffers.is_empty();
        let indexed_reads = path.reads.as_ref()?;
        let modeled_reads = indexed_reads.keys().copied().collect();
        let access = scalar_access(
            tcx,
            body,
            traversed.iter().copied(),
            None,
            memory,
            buffers,
            &modeled_reads,
            &self.ignored_control,
        )?;
        if !access.buffer_writes_within(buffers) {
            return None;
        }
        let def_id = self.graph.def_id();
        let mut items = Vec::new();
        let mut wrappers = FxHashMap::<Local, bool>::default();
        let mut borrows = FxHashMap::<Local, Local>::default();
        if let Some(step) = head {
            items.push(RelevantItem::LoopContract(step.clone()));
        }
        for edge in path.blocks.windows(2) {
            let block = BasicBlock::from(edge[0]);
            let data = &body.basic_blocks[block];
            let mut statements = data.statements.iter().enumerate().peekable();
            while let Some((stmt_index, statement)) = statements.next() {
                let location = Location {
                    block,
                    statement_index: stmt_index,
                };
                if self.ignored_control.contains(&location) {
                    continue;
                }
                if let Some(operation) = indexed_reads.get(&location) {
                    items.extend(operation.iter().cloned());
                    continue;
                }
                if memory
                    && let Some((_, next)) = statements.peek()
                    && let Some((buffer, _, dest)) = slice_metadata_read(body, statement, next)
                {
                    if !buffers.contains(&buffer) {
                        return None;
                    }
                    items.push(RelevantItem::LoopBufferLen { buffer, dest });
                    statements.next();
                    continue;
                }
                match &statement.kind {
                    StatementKind::Assign(assign) if memory => {
                        let (place, value) = &**assign;
                        if let Some(local) = place.as_local() {
                            borrows.remove(&local);
                            if let Rvalue::Ref(_, BorrowKind::Shared, referent) = value
                                && buffers.contains(&referent.local)
                                && matches!(&referent.projection[..], [ProjectionElem::Deref])
                            {
                                borrows.insert(local, referent.local);
                                continue;
                            }
                            if maybe_uninit_scalar(body.local_decls[local].ty).is_some() {
                                let initialized = wrapper_initialized(value, &wrappers);
                                wrappers.insert(local, initialized);
                                continue;
                            }
                        } else if let [ProjectionElem::Deref, ProjectionElem::Index(index)] =
                            &place.projection[..]
                            && buffers.contains(&place.local)
                        {
                            items.push(RelevantItem::LoopBufferWrite {
                                buffer: place.local,
                                index: *index,
                                element: buffer_element(body, place.local)?,
                                initialized: wrapper_initialized(value, &wrappers),
                            });
                            continue;
                        } else if buffers.contains(&place.local) {
                            return None;
                        }
                        // The proof model only tracks wrapper initialization.
                        // Do not use its unmodeled payload as a scalar value.
                        let mut uses = WrapperUse { body, found: false };
                        uses.visit_rvalue(
                            value,
                            Location {
                                block,
                                statement_index: stmt_index,
                            },
                        );
                        if uses.found {
                            return None;
                        }
                    }
                    StatementKind::StorageLive(local) | StatementKind::StorageDead(local) => {
                        wrappers.remove(local);
                        borrows.remove(local);
                    }
                    _ => {}
                }
                items.push(RelevantItem::Statement {
                    def_id,
                    block,
                    global_block: Some(edge[0]),
                    stmt_index,
                });
            }
            let terminator_location = Location {
                block,
                statement_index: data.statements.len(),
            };
            if self.ignored_control.contains(&terminator_location) {
                continue;
            }
            if let Some(operation) = indexed_reads.get(&terminator_location) {
                items.extend(operation.iter().cloned());
                continue;
            }
            match &self.graph.terminator(edge[0])?.kind {
                TerminatorKind::Goto { .. }
                | TerminatorKind::SwitchInt { .. }
                | TerminatorKind::Assert { .. } => {
                    items.push(RelevantItem::Terminator {
                        def_id,
                        block,
                        global_block: Some(edge[0]),
                        switch_succ: Some(BasicBlock::from(edge[1])),
                    });
                }
                TerminatorKind::Call {
                    func,
                    args,
                    destination,
                    ..
                } if memory => {
                    let (callee, _) = func.const_fn_def()?;
                    let dest = destination.as_local()?;
                    if let Some(
                        method @ (other_api::MaybeUninitMethod::New
                        | other_api::MaybeUninitMethod::Uninit),
                    ) = other_api::maybe_uninit_method(tcx, callee)
                        && maybe_uninit_scalar(body.local_decls[dest].ty).is_some()
                    {
                        let initialized = method == other_api::MaybeUninitMethod::New;
                        wrappers.insert(dest, initialized);
                    } else if returns_slice_metadata(tcx, callee) {
                        let [arg] = &args[..] else { return None };
                        let local = arg.node.place()?.as_local()?;
                        let buffer = borrows.get(&local).copied().unwrap_or(local);
                        if !buffers.contains(&buffer) {
                            return None;
                        }
                        items.push(RelevantItem::LoopBufferLen { buffer, dest });
                    } else {
                        return None;
                    }
                }
                // A callee's annotations cannot discharge a loop proof implicitly.
                _ => return None,
            }
        }
        Some(items)
    }

    /// Recognize an indexed shared borrow immediately followed by the standard
    /// conversion. Each subsequent scalar load must follow that check on this
    /// same path. All other pointer uses still go through the access validator.
    fn indexed_reads(
        &self,
        path: &[usize],
        buffers: &[Local],
        index_arrays: &FxHashSet<Local>,
    ) -> Option<IndexedReads<'tcx>> {
        let mut modeled = FxHashMap::default();
        if buffers.is_empty() && index_arrays.is_empty() {
            return Some(modeled);
        }
        let body = self.graph.cfg.body();
        let mut checked_refs = FxHashSet::default();
        for edge in path.windows(2) {
            let block = BasicBlock::from(edge[0]);
            let data = &body.basic_blocks[block];
            for (statement_index, statement) in data.statements.iter().enumerate() {
                match &statement.kind {
                    StatementKind::Assign(assign) => {
                        if let Some(dest) = assign.0.as_local() {
                            let checked = matches!(&assign.1, Rvalue::Use(Operand::Copy(place) | Operand::Move(place), ..)
                                if matches!(&place.projection[..], [ProjectionElem::Deref])
                                    && checked_refs.contains(&place.local));
                            checked_refs.remove(&dest);
                            if matches!(&assign.1, Rvalue::Use(Operand::Copy(place) | Operand::Move(place), ..)
                                if index_arrays.contains(&place.local)
                                    && matches!(&place.projection[..],
                                        [ProjectionElem::Deref, ProjectionElem::Index(_) | ProjectionElem::ConstantIndex { .. }]))
                                && body.local_decls[dest].ty.is_usize()
                            {
                                modeled.insert(
                                    Location {
                                        block,
                                        statement_index,
                                    },
                                    Some(RelevantItem::Statement {
                                        def_id: self.graph.def_id(),
                                        block,
                                        global_block: Some(edge[0]),
                                        stmt_index: statement_index,
                                    }),
                                );
                                continue;
                            }
                            if checked && scalar_value(body.local_decls[dest].ty) {
                                modeled.insert(
                                    Location {
                                        block,
                                        statement_index,
                                    },
                                    Some(RelevantItem::LoopScalarLoad { dest }),
                                );
                            }
                        }
                    }
                    StatementKind::StorageLive(local) | StatementKind::StorageDead(local) => {
                        checked_refs.remove(local);
                    }
                    _ => {}
                }
            }
            if buffers.is_empty() {
                continue;
            }
            let TerminatorKind::Call {
                func,
                args,
                destination,
                target: Some(next),
                unwind,
                ..
            } = &self.graph.terminator(edge[0])?.kind
            else {
                continue;
            };
            if let Some(dest) = destination.as_local() {
                checked_refs.remove(&dest);
            }
            let Some((callee, _)) = func.const_fn_def() else {
                continue;
            };
            if !other_api::is_maybe_uninit_assume_init_ref(self.graph.tcx(), callee) {
                continue;
            }
            if next.as_usize() != edge[1] || matches!(unwind, UnwindAction::Cleanup(_)) {
                return None;
            }

            let [arg] = &args[..] else { return None };
            let arg = arg.node.place()?.as_local()?;
            let borrow_index = data.statements.len().checked_sub(1)?;
            let StatementKind::Assign(borrow) = &data.statements[borrow_index].kind else {
                return None;
            };
            if borrow.0.as_local() != Some(arg) {
                return None;
            }
            let Rvalue::Ref(_, BorrowKind::Shared, referent) = &borrow.1 else {
                return None;
            };
            let [ProjectionElem::Deref, ProjectionElem::Index(index)] = &referent.projection[..]
            else {
                return None;
            };
            let buffer = referent.local;
            if !buffers.contains(&buffer) {
                return None;
            }
            let element = buffer_element(body, buffer)?;
            let dest = destination.as_local()?;
            if body.local_decls[dest].ty.peel_refs() != element {
                return None;
            }
            modeled.insert(
                Location {
                    block,
                    statement_index: borrow_index,
                },
                None,
            );
            modeled.insert(
                Location {
                    block,
                    statement_index: data.statements.len(),
                },
                Some(RelevantItem::LoopBufferRead {
                    buffer,
                    index: *index,
                    element,
                }),
            );
            checked_refs.insert(dest);
        }
        Some(modeled)
    }

    fn record(
        &mut self,
        target: &LoopProofTarget,
        phase: &str,
        path_desc: String,
        property: &Property<'tcx>,
        result: CheckResult,
    ) {
        let callee_name = if self.report_results {
            let clause = fmt_contract_call(self.graph.tcx(), property, None, Some(target.def_id));
            if phase.is_empty() {
                // Group compact results by contract. The row label carries the phase.
                format!("loop contracts({:?}) {clause}", target.header)
            } else {
                format!("loop contracts({:?}, {phase}) {clause}", target.header)
            }
        } else {
            String::new()
        };
        self.results.push(PropertyCheckResult {
            checkpoint: CheckpointLocation {
                caller: target.def_id,
                block: target.header,
            },
            checkpoint_index: target.header.as_usize(),
            callee_name,
            path_desc,
            property: property.clone(),
            result,
        });
    }
}

/// Re-establish a local-to-field equality by copying the field after the last
/// potentially effectful operation on every returning iteration.
fn field_snapshot_refreshed<'tcx>(
    graph: &PathGraph<'tcx>,
    property: &Property<'tcx>,
    paths: &[Vec<usize>],
) -> bool {
    let body = graph.cfg.body();
    let [PropertyArg::Predicates(predicates)] = property.args() else {
        return false;
    };
    let [predicate] = &predicates[..] else {
        return false;
    };
    let (ContractExpr::Place(left), ContractExpr::Place(right)) = (&predicate.lhs, &predicate.rhs)
    else {
        return false;
    };
    if predicate.op != RelOp::Eq || paths.is_empty() {
        return false;
    }
    let (local, field) = match (left.projections.is_empty(), right.projections.is_empty()) {
        (true, false) => (left, right),
        (false, true) => (right, left),
        _ => return false,
    };
    let (Some(snapshot), Some(root)) = (local.local_base(), field.local_base()) else {
        return false;
    };
    let snapshot = Local::from_usize(snapshot);
    let root = Local::from_usize(root);
    if field.plain_field_path().is_none()
        || !body.local_decls[snapshot].ty.is_integral()
        || (body.local_decls[root].ty.is_ref() && root.as_usize() > body.arg_count)
    {
        return false;
    }
    paths
        .iter()
        .all(|path| copies_field_at_end(graph, path, field, snapshot))
}

fn copies_field_at_end<'tcx>(
    graph: &PathGraph<'tcx>,
    path: &[usize],
    field: &ContractPlace,
    snapshot: Local,
) -> bool {
    let body = graph.cfg.body();
    let tcx = graph.tcx();
    let field_root = field.base.to_local();
    let mut needed = snapshot;
    for edge in path.windows(2).rev() {
        let data = &body.basic_blocks[BasicBlock::from_usize(edge[0])];
        let next = BasicBlock::from_usize(edge[1]);
        let unrelated = |local| local != needed && local != snapshot && local != field_root;
        match &data.rapx_terminator().kind {
            TerminatorKind::Goto { .. } => {}
            TerminatorKind::Call {
                func,
                args,
                destination,
                target: Some(target),
                ..
            } if *target == next
                && destination.as_local().is_some_and(unrelated)
                && args.iter().all(|arg| {
                    !matches!(&arg.node, Operand::Move(place)
                        if place.is_indirect() || !unrelated(place.local))
                })
                && call_preserves_storage_on_return(tcx, graph.def_id(), func) => {}
            TerminatorKind::Drop { place, target, .. }
                if *target == next
                    && !place.is_indirect()
                    && unrelated(place.local)
                    && drop_preserves_other_storage(
                        tcx,
                        typing_env_post_analysis(tcx, graph.def_id()),
                        place.ty(&body.local_decls, tcx).ty,
                    ) => {}
            _ => return false,
        }
        for statement in data.statements.iter().rev() {
            match &statement.kind {
                StatementKind::Nop => {}
                StatementKind::StorageLive(local) | StatementKind::StorageDead(local)
                    if *local != needed && *local != snapshot && *local != field_root => {}
                StatementKind::Assign(assign) if assign.0.as_local() == Some(needed) => {
                    let Rvalue::Use(operand @ (Operand::Copy(_) | Operand::Move(_)), ..) =
                        &assign.1
                    else {
                        return false;
                    };
                    let Some(source) = operand.place() else {
                        return false;
                    };
                    if let Some(local) = source.as_local() {
                        if !body.local_decls[local].ty.is_integral() {
                            return false;
                        }
                        needed = local;
                    } else {
                        return matches!(operand, Operand::Copy(_))
                            && pointer::copied_place_source(
                                body,
                                operand,
                                &ContractPlace::local(needed.as_usize(), Vec::new()),
                            )
                            .as_ref()
                                == Some(field);
                    }
                }
                // Argument setup and discarded results can write other locals
                // without changing either side of the equality.
                StatementKind::Assign(assign)
                    if assign
                        .0
                        .as_local()
                        .is_some_and(|local| ![needed, snapshot, field_root].contains(&local))
                        && match &assign.1 {
                            Rvalue::Use(Operand::Copy(_) | Operand::Constant(_), ..) => true,
                            Rvalue::Use(Operand::Move(source), ..) => {
                                !source.is_indirect()
                                    && ![needed, snapshot, field_root].contains(&source.local)
                            }
                            _ => false,
                        } => {}
                _ => return false,
            }
        }
    }
    false
}

fn reads_struct_field<'tcx>(graph: &PathGraph<'tcx>, property: &Property<'tcx>) -> bool {
    numeric_places_match(property, |place| {
        !place.projections.is_empty()
            && place.local_base().is_some_and(|local| {
                graph.cfg.body().local_decls[Local::from_usize(local)]
                    .ty
                    .peel_refs()
                    .ty_adt_def()
                    .is_some_and(|adt| {
                        // The loop index binds to Range.start or Enumerate.count.
                        // Keep it with the iterator proof even when verifying core itself.
                        let id = adt.did();
                        id.is_local()
                            && !lang_api::matches(graph.tcx(), id, LangItem::Range)
                            && !diagnostic_api::is_enumerate(graph.tcx(), id)
                    })
            })
    })
}

fn numeric_places_match(
    property: &Property<'_>,
    mut matches: impl FnMut(&crate::contract::ContractPlace) -> bool,
) -> bool {
    fn expr_matches(
        expr: &ContractExpr<'_>,
        matches: &mut impl FnMut(&crate::contract::ContractPlace) -> bool,
    ) -> bool {
        match expr {
            ContractExpr::Place(place) => matches(place),
            ContractExpr::Unary { expr, .. } | ContractExpr::Len(expr, _) => {
                expr_matches(expr, matches)
            }
            ContractExpr::Binary { lhs, rhs, .. } => {
                expr_matches(lhs, matches) || expr_matches(rhs, matches)
            }
            _ => false,
        }
    }

    property.kind() == Some(PropertyKind::ValidNum)
        && matches!(property.args(), [PropertyArg::Predicates(predicates)]
            if predicates.iter().any(|predicate| expr_matches(&predicate.lhs, &mut matches)
                || expr_matches(&predicate.rhs, &mut matches)))
}

fn loop_proof_predicate<'tcx>(
    graph: Option<&PathGraph<'tcx>>,
    state: &VmExecutor<'tcx>,
    property: &Property<'tcx>,
) -> Option<Bool> {
    if property.kind() == Some(PropertyKind::Init) {
        state.loop_init_predicate(property)
    } else if index_fact(property)
        || (property.kind() == Some(PropertyKind::ValidNum)
            && graph.is_none_or(|graph| numeric_fact(graph, property)))
    {
        state.loop_numeric_condition(property)
    } else {
        None
    }
}

fn check_contract_state<'tcx>(
    graph: Option<&PathGraph<'tcx>>,
    state: &VmExecutor<'tcx>,
    cache: &PropertyCache,
    property: &Property<'tcx>,
    induction: bool,
    projected: bool,
) -> CheckResult {
    let is_init = property.kind() == Some(PropertyKind::Init);
    let Some(condition) = loop_proof_predicate(graph, state, property) else {
        return unknown("could not evaluate loop proof predicate");
    };
    match prove_predicate(state, &condition, cache) {
        PredicateProof::Unreachable => CheckResult::ProvedByRule,
        // A violation from an arbitrary state satisfying the invariant need
        // not be reachable in a concrete execution of this function.
        PredicateProof::Checked(CheckResult::Failed) if is_init => {
            // An untracked part of an allocation is not known to contain
            // uninitialized data, even at first entry.
            unknown("the initialized prefix does not cover the loop obligation")
        }
        PredicateProof::Checked(CheckResult::Failed) if induction => {
            unknown("obligation does not follow from the loop invariant")
        }
        PredicateProof::Checked(CheckResult::Failed) if projected => {
            unknown("obligation does not follow from the scalar projection")
        }
        PredicateProof::Checked(result) => result,
    }
}

fn wrapper_initialized(value: &Rvalue<'_>, wrappers: &FxHashMap<Local, bool>) -> bool {
    let Rvalue::Use(Operand::Copy(place) | Operand::Move(place), ..) = value else {
        return false;
    };
    place
        .as_local()
        .and_then(|local| wrappers.get(&local))
        .copied()
        .unwrap_or(false)
}

struct WrapperUse<'a, 'tcx> {
    body: &'a rustc_middle::mir::Body<'tcx>,
    found: bool,
}

impl<'tcx> Visitor<'tcx> for WrapperUse<'_, 'tcx> {
    fn visit_place(&mut self, place: &Place<'tcx>, _: PlaceContext, _: Location) {
        self.found |= maybe_uninit_scalar(self.body.local_decls[place.local].ty).is_some();
    }
}

fn unknown(reason: &str) -> CheckResult {
    CheckResult::Unknown(UnknownReason::UnsupportedEffect(vec![reason.into()]))
}

/// A first visit does not establish the entry state of a loop an enclosing
/// cycle can enter again. Check the original MIR edges before using it.
fn reentered_from_outside(graph: &PathGraph<'_>, header: BasicBlock) -> bool {
    non_reentrant_loop_region(graph, header).is_none()
}

fn non_reentrant_loop_region(graph: &PathGraph<'_>, header: BasicBlock) -> Option<LoopRegion> {
    let region = LoopRegion::new(graph, header)?;
    let blocks = &graph.cfg.body().basic_blocks;
    let external_entries: FxHashSet<_> = blocks.predecessors()[header]
        .iter()
        .copied()
        .filter(|block| !region.blocks.contains(&block.as_usize()))
        .collect();
    if external_entries.is_empty() {
        return Some(region);
    }
    let mut visited = FxHashSet::default();
    let mut pending = vec![header];
    while let Some(block) = pending.pop() {
        if external_entries.contains(&block) {
            return None;
        }
        if visited.insert(block) {
            pending.extend(blocks[block].rapx_terminator().successors());
        }
    }
    Some(region)
}

fn deref_field(place: &Place<'_>) -> Option<usize> {
    match &place.projection[..] {
        [ProjectionElem::Deref, ProjectionElem::Field(i, _)] => Some(i.as_usize()),
        _ => None,
    }
}

fn is_some_payload(place: &Place<'_>) -> bool {
    matches!(&place.projection[..], [ProjectionElem::Downcast(_, v), ProjectionElem::Field(i,_)]
        if v.as_usize() == 1 && i.as_usize() == 0)
}

/// Match only a direct field followed by the payload projection of Some.
/// Callers check the field's type separately.
fn link_payload_field(place: &ContractPlace) -> Option<usize> {
    match place.projections.as_slice() {
        [
            ContractProjection::Field { index },
            ContractProjection::Downcast {
                variant_index: 1,
                field_index: 0,
                ..
            },
        ] => Some(*index),
        _ => None,
    }
}

/// Enumerate paths from function entry, pruning blocks that cannot reach the target.
fn entry_paths_to(
    graph: &PathGraph<'_>,
    target: usize,
    limit: usize,
    budget: TargetTimeBudget,
) -> Option<Vec<Vec<usize>>> {
    let mut incoming = vec![Vec::new(); graph.cfg.blocks.len()];
    for (from, block) in graph.cfg.blocks.iter().enumerate() {
        for &to in &block.next {
            incoming[to].push(from);
        }
    }
    let mut reachable = FxHashSet::default();
    let mut pending = vec![target];
    while let Some(block) = pending.pop() {
        if reachable.insert(block) {
            pending.extend(&incoming[block]);
        }
    }
    enumerate(
        graph,
        0,
        limit,
        budget,
        |path| path.last() == Some(&target),
        &reachable,
    )
}

/// Enumerate every acyclic prefix ending at the given boundary. Edges into
/// the boundary remain in the path so replay can assert their branch guards.
fn enumerate(
    graph: &PathGraph<'_>,
    start: usize,
    limit: usize,
    budget: TargetTimeBudget,
    at_boundary: impl Fn(&[usize]) -> bool,
    allowed: &FxHashSet<usize>,
) -> Option<Vec<Vec<usize>>> {
    if !allowed.contains(&start) {
        return Some(Vec::new());
    }
    let mut pending = vec![vec![start]];
    let mut paths = Vec::new();
    while let Some(path) = pending.pop() {
        if budget.expired() || path.len() > WHOLE_CFG_PATH_DEPTH_LIMIT {
            return None;
        }
        if at_boundary(&path) {
            if paths.len() == limit {
                return None;
            }
            paths.push(path);
            continue;
        }
        let (&block, previous) = path.split_last()?;
        if previous.contains(&block) {
            return None;
        }
        let mut successors: Vec<_> = graph
            .cfg_block(block)
            .next
            .iter()
            .copied()
            .filter(|next| allowed.contains(next))
            .collect();
        if successors.is_empty() {
            return None;
        }
        successors.sort_unstable_by(|left, right| right.cmp(left));
        for next in successors {
            let mut next_path = path.clone();
            next_path.push(next);
            pending.push(next_path);
        }
    }
    Some(paths)
}
