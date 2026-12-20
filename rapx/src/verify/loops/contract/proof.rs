//! Independent induction over supported loops. A proof uses the body and its
//! incoming edges, yielding facts the checkpoint pass can use.

mod range;

use rustc_middle::{
    mir::{
        BasicBlock, Body, BorrowKind, Local, Location, Operand, Place, ProjectionElem, Rvalue,
        StatementKind, TerminatorKind, UnwindAction,
        visit::{PlaceContext, Visitor},
    },
    ty::TyCtxt,
};
use z3::ast::Bool;

use crate::{
    analysis::path::graph::PathGraph,
    compat::{FxHashMap, FxHashSet},
    contract::{
        ContractKind, Property, PropertyArg, PropertyKind,
        loop_annotations::{LoopAnnotation, LoopAnnotationKind, LoopAnnotations},
    },
    def_ids::other_api,
    limit::{TargetTimeBudget, WHOLE_CFG_PATH_DEPTH_LIMIT},
    proof::{
        cache::PropertyCache,
        query::{PredicateProof, prove_predicate},
        replay::ProofGoal,
    },
    verify::{
        checkpoint::CheckpointLocation,
        display::fmt_contract_expanded,
        replay::VmCache,
        report::{CheckResult, PropertyCheckResult, UnknownReason},
        target::FunctionTarget,
    },
    vm::{LoopContractStep, LoopProofTarget, RelevantItem, VmExecutor},
};

use super::{
    LoopProofStatus, LoopProofStatuses, LoopRegion, buffer_element,
    exits::{ExitContracts, per_exit},
    footprint_with_reads, init_buffer, maybe_uninit_scalar, numeric_fact, returns_slice_metadata,
    scalar_access, scalar_value, slice_metadata_read, stable_buffer_bindings,
};

pub(in crate::verify) fn verify_loop_contracts<'tcx>(
    tcx: TyCtxt<'tcx>,
    target: &FunctionTarget<'tcx>,
    annotation_errors: &[(rustc_span::Span, LoopAnnotationKind, String)],
    path_limit: usize,
    budget: TargetTimeBudget,
) -> (Vec<PropertyCheckResult<'tcx>>, LoopProofStatuses) {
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
            property: Property::new(tcx, target.def_id, "Unknown", &[]),
            result: unknown(&format!("could not bind loop {kind}: {message}")),
        })
        .collect::<Vec<_>>();
    if target.loop_annotations.is_empty() {
        return (results, LoopProofStatuses::default());
    }
    let mut graph = target.body.map_or_else(
        || PathGraph::new(tcx, target.def_id),
        |body| PathGraph::new_with_body(tcx, target.def_id, body),
    );
    graph.find_scc();
    let (proofs, mut statuses) = prove_loop_contracts(
        &graph,
        target.body,
        &target.loop_annotations,
        &target.caller_requires,
        path_limit,
        budget,
    );
    results.extend(proofs);
    // Unbound source clauses may belong to any of this function's loops.
    if !annotation_errors.is_empty() {
        for status in statuses.values_mut() {
            status.invariant = false;
            status.ensures = false;
            status.proved_writes = None;
            status.proved_exits = None;
        }
    }
    (results, statuses)
}

/// Prove contracts in an SCC-initialized graph using the supplied function-entry facts.
pub(crate) fn prove_loop_contracts<'tcx>(
    graph: &PathGraph<'tcx>,
    body: Option<&'tcx Body<'tcx>>,
    annotations: &LoopAnnotations<'tcx>,
    entry_facts: &[Property<'tcx>],
    path_limit: usize,
    budget: TargetTimeBudget,
) -> (Vec<PropertyCheckResult<'tcx>>, LoopProofStatuses) {
    let mut statuses = LoopProofStatuses::default();
    let mut verifier = LoopVerifier {
        graph,
        cache: VmCache::new(graph.tcx(), graph.def_id(), body, budget),
        path_limit,
        entry_facts: entry_facts
            .iter()
            .filter(|fact| fact.contract_kind() == ContractKind::Precond && numeric_fact(fact))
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
        results: Vec::new(),
        range_control: FxHashSet::default(),
    };
    let mut loops: Vec<_> = annotations.iter().collect();
    loops.sort_by_key(|(header, _)| **header);
    for (&header, clauses) in loops {
        if budget.expired() {
            break;
        }
        statuses.insert(header, verifier.verify(header, clauses));
    }
    (verifier.results, statuses)
}

struct LoopVerifier<'a, 'tcx> {
    graph: &'a PathGraph<'tcx>,
    cache: VmCache<'tcx>,
    path_limit: usize,
    entry_facts: Vec<Property<'tcx>>,
    entry_init: Vec<Property<'tcx>>,
    results: Vec<PropertyCheckResult<'tcx>>,
    range_control: FxHashSet<Location>,
}

type IndexedReads<'tcx> = FxHashMap<Location, Option<RelevantItem<'tcx>>>;

#[derive(Default)]
struct LoopProofPath<'tcx> {
    blocks: Vec<usize>,
    /// A failed recognition prevents replay of this path.
    reads: Option<IndexedReads<'tcx>>,
}

impl<'tcx> LoopVerifier<'_, 'tcx> {
    fn verify(&mut self, header: BasicBlock, clauses: &[LoopAnnotation<'tcx>]) -> LoopProofStatus {
        let invariants: Vec<_> = facts(clauses, LoopAnnotationKind::Invariant)
            .cloned()
            .collect();
        let exits: Vec<_> = facts(clauses, LoopAnnotationKind::Ensures).collect();
        let separate = per_exit(clauses);
        let mut exit_contracts = if separate {
            LoopRegion::new(self.graph, header).and_then(|region| {
                ExitContracts::new(self.graph, &region, clauses.first()?.loop_span?, clauses)
            })
        } else {
            None
        };
        self.range_control.clear();
        if let Some(contracts) = &mut exit_contracts {
            self.range_control = std::mem::take(&mut contracts.omitted);
        }
        let entry: Vec<_> = invariants.iter().collect();
        let induction = LoopProofTarget {
            def_id: self.graph.def_id(),
            header,
        };
        if exits.is_empty()
            && !separate
            && let Some(status) = self.prove_range_invariant(&induction, &invariants)
        {
            return status;
        }
        if separate
            && exit_contracts.as_ref().is_none_or(|contracts| {
                contracts
                    .exits
                    .values()
                    .any(|exit| exit.facts(clauses).next().is_none())
            })
        {
            self.record(
                &induction,
                "normal exit",
                "exit contracts".into(),
                &Property::new(self.graph.tcx(), self.graph.def_id(), "Unknown", &[]),
                unknown("could not map every normal exit to a break contract or default ensures"),
            );
            return LoopProofStatus::default();
        }

        let body = self.graph.cfg.body();
        let mut buffers: Vec<_> = entry
            .iter()
            .chain(&exits)
            .copied()
            .chain(exit_contracts.iter().flat_map(|contracts| {
                contracts
                    .exits
                    .values()
                    .flat_map(|exit| exit.facts(clauses))
            }))
            .filter_map(|fact| init_buffer(fact, body))
            .collect();
        buffers.sort();
        buffers.dedup();
        let mut incoming = None;
        if (!entry.is_empty() || !buffers.is_empty()) && stable_buffer_bindings(body, &buffers) {
            incoming = enumerate(
                self.graph,
                0,
                self.path_limit,
                self.cache.budget,
                |path| path.last() == Some(&header.as_usize()),
                &predecessors_of(self.graph, header.as_usize()),
            )
            .map(|paths| self.plan_paths(paths, &buffers));
        }

        let empty_prefix = [LoopProofPath::default()];
        // Initiation uses the actual incoming paths and no loop hypothesis.
        let first = self.results.len();
        if !entry.is_empty() {
            self.check_paths(
                &induction,
                "first entry",
                incoming.as_deref(),
                &entry,
                None,
                &buffers,
                Some(&empty_prefix),
            );
        }

        let entry_results = &self.results[first..];
        let entry_proved = (entry.is_empty() || !entry_results.is_empty())
            && entry_results.iter().all(|result| result.result.is_proved());
        let refuted = entry_results
            .iter()
            .any(|result| result.result == CheckResult::Failed);
        if refuted || (invariants.is_empty() && exits.is_empty() && !separate) {
            return LoopProofStatus {
                refuted,
                ..LoopProofStatus::default()
            };
        }
        let mut iteration = self
            .iteration_paths(header, clauses, !exits.is_empty(), exit_contracts.as_ref())
            .map(|paths| self.plan_paths(paths, &buffers));
        let mut proved_writes = None;
        let havoc = if buffers.is_empty() {
            body.local_decls
                .iter_enumerated()
                .filter_map(|(local, decl)| scalar_value(decl.ty).then_some(local))
                .collect()
        } else if let Some(paths) = &iteration {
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
            match reads.and_then(|reads| {
                footprint_with_reads(
                    self.graph.tcx(),
                    body,
                    &traversed,
                    true,
                    &reads,
                    &self.range_control,
                )
            }) {
                Some((locals, writes)) if writes.iter().all(|local| buffers.contains(local)) => {
                    proved_writes = Some((locals.clone(), writes));
                    locals
                }
                _ => {
                    iteration = None;
                    Vec::new()
                }
            }
        } else {
            Vec::new()
        };
        let head = LoopContractStep {
            target: induction.clone(),
            kind: LoopAnnotationKind::Invariant,
            proved: false,
            havoc,
            buffers: buffers.clone(),
            facts: invariants.clone(),
            result: None,
        };
        // Preserve lengths and other stable scalars from each real entry.
        // The loop step still replaces written scalars and buffer contents.
        let prefixes = if buffers.is_empty() {
            Some(empty_prefix.as_slice())
        } else {
            incoming.as_deref()
        };
        let phases: Option<(Vec<_>, Vec<_>)> = iteration.map(|paths| {
            paths
                .into_iter()
                .partition(|path| path.blocks.last() == Some(&header.as_usize()))
        });
        let first_backedge = self.results.len();
        if !invariants.is_empty() {
            self.check_paths(
                &induction,
                "backedge",
                phases.as_ref().map(|(backedges, _)| backedges.as_slice()),
                &invariants.iter().collect::<Vec<_>>(),
                Some(&head),
                &buffers,
                prefixes,
            );
        }
        let backedge_results = &self.results[first_backedge..];
        let invariant = entry_proved
            && (invariants.is_empty() || !backedge_results.is_empty())
            && backedge_results
                .iter()
                .all(|result| result.result.is_proved());
        let first_exit = self.results.len();
        if let Some(contracts) = &exit_contracts {
            let covered = phases
                .as_ref()
                .zip(prefixes)
                .filter(|((_, paths), prefixes)| {
                    paths.len().saturating_mul(prefixes.len()) <= self.path_limit
                })
                .and_then(|((_, paths), prefixes)| {
                    let exits = paths
                        .iter()
                        .map(|path| Some((path, contracts.for_path(&path.blocks)?)))
                        .collect::<Option<Vec<_>>>()?;
                    Some((exits, prefixes))
                });
            if let Some((paths, prefixes)) = covered {
                for (path, exit) in paths {
                    self.check_paths(
                        &induction,
                        "normal exit",
                        Some(std::slice::from_ref(path)),
                        &exit.facts(clauses).collect::<Vec<_>>(),
                        Some(&head),
                        &buffers,
                        Some(prefixes),
                    );
                }
            } else {
                self.record(
                    &induction,
                    "normal exit",
                    "coverage incomplete".into(),
                    &Property::new(self.graph.tcx(), self.graph.def_id(), "Unknown", &[]),
                    unknown("loop proof cannot distinguish every normal exit"),
                );
            }
        } else if !exits.is_empty() {
            self.check_paths(
                &induction,
                "normal exit",
                phases.as_ref().map(|(_, exits)| exits.as_slice()),
                &exits,
                Some(&head),
                &buffers,
                prefixes,
            );
        }
        let exit_results = &self.results[first_exit..];
        let ensures = invariant
            && !exit_results.is_empty()
            && exit_results.iter().all(|result| result.result.is_proved());
        let complete = !self.cache.budget.expired();
        let proved_writes = if separate && buffers.is_empty() && ensures && complete {
            footprint_with_reads(
                self.graph.tcx(),
                body,
                &exit_contracts.as_ref().unwrap().blocks,
                false,
                &FxHashSet::default(),
                &self.range_control,
            )
        } else {
            proved_writes
        };
        LoopProofStatus {
            invariant: invariant && complete,
            ensures: ensures && complete,
            refuted: false,
            proved_exits: if ensures && complete {
                exit_contracts
            } else {
                None
            },
            proved_writes: if ensures && complete {
                proved_writes
            } else {
                None
            },
        }
    }

    fn plan_paths(&self, paths: Vec<Vec<usize>>, buffers: &[Local]) -> Vec<LoopProofPath<'tcx>> {
        paths
            .into_iter()
            .map(|blocks| LoopProofPath {
                reads: if self.cache.budget.expired() {
                    None
                } else {
                    self.indexed_reads(&blocks, buffers)
                },
                blocks,
            })
            .collect()
    }

    fn iteration_paths(
        &self,
        header: BasicBlock,
        clauses: &[LoopAnnotation<'tcx>],
        check_exits: bool,
        exit_contracts: Option<&ExitContracts>,
    ) -> Option<Vec<Vec<usize>>> {
        let body = self.graph.cfg.body();
        if !facts(clauses, LoopAnnotationKind::Invariant)
            .all(|fact| numeric_fact(fact) || init_buffer(fact, body).is_some())
        {
            return None;
        }
        let region = LoopRegion::new(self.graph, header)?;
        // Preserving an invariant concerns edges that revisit the header.
        // A tail-position loop may have no temporary result slot for exit
        // extraction, even though every backedge is known.
        let (mut blocks, exits) = if let Some(contracts) = exit_contracts {
            (
                contracts.blocks.clone(),
                contracts
                    .exits
                    .keys()
                    .map(|&(_, destination)| destination)
                    .collect(),
            )
        } else if check_exits {
            region.normal_exits(self.graph, clauses.first()?.loop_span?)?
        } else {
            (region.blocks, FxHashSet::default())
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
    ) {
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
            return;
        };
        for (prefix, path) in prefixes
            .iter()
            .flat_map(|prefix| paths.iter().map(move |path| (prefix, path)))
        {
            if self.cache.budget.expired() {
                return;
            }
            let items = self.items(prefix, None, buffers).and_then(|mut before| {
                before.extend(self.items(path, head, buffers)?);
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
                            kind: LoopAnnotationKind::Invariant,
                            proved: false,
                            havoc: Vec::new(),
                            buffers: Vec::new(),
                            facts,
                            result: None,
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
                return;
            }
            let results: Vec<_> = obligations
                .iter()
                .map(|&property| {
                    goal.iter()
                        .map(|(state, cache)| {
                            check_contract_state(state, cache, property, head.is_some())
                        })
                        .fold(CheckResult::ProvedByRule, CheckResult::and)
                })
                .collect();
            for (&property, result) in obligations.iter().zip(results) {
                self.record(target, phase, description.clone(), property, result);
            }
        }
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
            &self.range_control,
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
                if self.range_control.contains(&location) {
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
            if self.range_control.contains(&terminator_location) {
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
                    if other_api::is_maybe_uninit_constructor(tcx, callee)
                        && maybe_uninit_scalar(body.local_decls[dest].ty).is_some()
                    {
                        let initialized = tcx.opt_item_name(callee)?.as_str() == "new";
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
    fn indexed_reads(&self, path: &[usize], buffers: &[Local]) -> Option<IndexedReads<'tcx>> {
        let mut modeled = FxHashMap::default();
        if buffers.is_empty() {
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
        let (clause, _) =
            fmt_contract_expanded(self.graph.tcx(), property, None, Some(target.def_id));
        self.results.push(PropertyCheckResult {
            checkpoint: CheckpointLocation {
                caller: target.def_id,
                block: target.header,
            },
            checkpoint_index: target.header.as_usize(),
            callee_name: format!("loop contracts({:?}, {phase}) {clause}", target.header),
            path_desc,
            property: property.clone(),
            result,
        });
    }
}

fn check_contract_state<'tcx>(
    state: &VmExecutor<'tcx>,
    cache: &PropertyCache,
    property: &Property<'tcx>,
    induction: bool,
) -> CheckResult {
    let is_init = property.kind() == Some(PropertyKind::Init);
    let condition = if is_init {
        state.loop_init_predicate(property)
    } else if let [PropertyArg::Predicates(predicates)] = property.args()
        && numeric_fact(property)
    {
        predicates
            .iter()
            .map(|predicate| state.eval_predicate_as_bool(predicate))
            .collect::<Option<Vec<_>>>()
            .map(|conditions| Bool::and(&conditions))
    } else {
        return unknown("independent loop proofs support numeric clauses and typed Init prefixes");
    };
    let Some(condition) = condition else {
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

fn facts<'a, 'tcx>(
    clauses: &'a [LoopAnnotation<'tcx>],
    kind: LoopAnnotationKind,
) -> impl Iterator<Item = &'a Property<'tcx>> {
    clauses
        .iter()
        .filter(move |clause| clause.name == kind)
        .flat_map(|clause| &clause.properties)
}

fn unknown(reason: &str) -> CheckResult {
    CheckResult::Unknown(UnknownReason::UnsupportedEffect(vec![reason.into()]))
}

fn predecessors_of(graph: &PathGraph<'_>, target: usize) -> FxHashSet<usize> {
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
    reachable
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
