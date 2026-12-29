//! Summaries for natural loops with an explicit write footprint.

mod induction;
mod slice_bounds;
mod slice_walk;
mod valued_exits;

pub(crate) use induction::{
    LoopProofMode, bound_links, direct_return, preserves_links, preserves_source_storage,
    preserves_traversal, prove_in_context, prove_loop_contracts, prove_with_return, query_binding,
    scalar::replay as replay_scalar_checkpoint,
};
pub(crate) use slice_walk::prove_accesses;

use crate::analysis::dataflow::{
    bindings::{binding_is_live, stable_buffer_bindings},
    loop_access::{
        LocalUse, buffer_element, checkpoint_operands, footprint_with_reads, maybe_uninit_scalar,
        scalar_access, scalar_place, scalar_value, slice_metadata_read,
    },
    slice_origins,
};
use rustc_middle::{
    mir::{BasicBlock, Body, Local, Location, Operand, Rvalue, StatementKind},
    ty::TyKind,
};

use crate::analysis::path::loops::{
    LoopRegion, block_outside_except, has_single_entry, loop_result_slot, writes_loop_result,
};

use crate::{
    analysis::dataflow::mir_effects::returns_slice_metadata,
    analysis::path::graph::{ExactRange, PathGraph},
    compat::{FxHashMap, FxHashSet},
    contract::{
        ContractExpr, NumericPredicate, Property, PropertyArg, PropertyKind, RelOp,
        loop_annotations::{LoopAnnotation, LoopAnnotationKind, LoopAnnotations},
    },
    vm::{
        LoopContractStep, LoopProofTarget, LoopRangeExchange, LoopResult, LoopStepEffect,
        RelevantItem, ValuedLoopExit,
    },
};

#[derive(Default)]
pub(crate) struct LoopProofStatus {
    pub(crate) invariant: bool,
    /// Auxiliary facts certified at entry and on every backedge. Only the
    /// scalar checkpoint plan consumes these, never the exit summary.
    inferred_bounds: Vec<crate::analysis::dataflow::loop_sensitivity::ScalarBound>,
    /// Typed slice access with no loop-carried pointers or element reads.
    slice_walk: bool,
    /// Indices of candidate facts proved on every normal exit.
    exit_facts: Vec<usize>,
    cursor_exits: Option<CursorExits>,
    local_array_exit: Option<LocalArrayExit>,
    /// Private Range<usize> and the option overwritten by next on every visit.
    range_iteration: Option<(Local, Local)>,
    exact_range: Option<ExactRange>,
    /// Maximum completed backedges established by exhaustive heap replay.
    pub(crate) max_backedges: Option<usize>,
    /// Checkpoints whose operands are covered by pointer induction, and the
    /// backedge at which their entry obligations repeat.
    pub(crate) checkpoint_induction: Option<(Vec<BasicBlock>, BasicBlock)>,
    /// The whole return value is a proved array of reborrows of one input slice.
    pub(crate) reference_array_return: Option<ReferenceArrayReturn>,
    pub(crate) refuted: bool,
    /// A standard assume_init call whose local array is initialized on every path to it.
    pub(crate) initialized_array_at: Option<BasicBlock>,
    /// Write footprint validated by the independent memory proof.
    proved_writes: Option<(Vec<Local>, Vec<Local>)>,
    /// The private Range cursor's start field is changed by `next`.
    exit_range_start: Option<Local>,
    /// The index induction checked each edge leaving the loop SCC.
    direct_exit: bool,
    /// A range exchange whose storage premises must be checked in the caller's replay.
    exchange: Option<(BasicBlock, LoopRangeExchange)>,
    break_exits: Option<BreakExits>,
}

#[derive(Clone, Copy)]
pub(crate) struct ReferenceArrayReturn {
    pub(crate) source: Local,
    pub(crate) block: BasicBlock,
    pub(crate) exclusive: bool,
    pub(crate) borrow: Option<Location>,
}

struct CursorExits {
    havoc: Vec<Local>,
    /// Indices of whole-array facts proved on every edge reaching each exit block.
    facts: FxHashMap<usize, Vec<usize>>,
}

struct LocalArrayExit {
    block: BasicBlock,
    array: Local,
    iterator: Local,
    havoc: Vec<Local>,
}

struct BreakExits {
    alternatives: Vec<BreakAlternative>,
    /// Internal blocks and continuation when the loop returns a value.
    valued: Option<(FxHashSet<usize>, usize)>,
}

struct BreakAlternative {
    /// Proved facts, by annotation and predicate index.
    facts: Vec<(usize, usize)>,
    result: Option<LoopResult>,
}

pub(crate) type LoopProofStatuses = FxHashMap<BasicBlock, LoopProofStatus>;

pub(crate) fn exact_ranges(
    proofs: &LoopProofStatuses,
) -> impl Iterator<Item = (usize, ExactRange)> + '_ {
    proofs
        .iter()
        .filter_map(|(header, proof)| proof.exact_range.map(|range| (header.as_usize(), range)))
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum LoopCheckpoint {
    Scalar,
    SliceBounds,
    Numeric,
    ReferenceArrayBorrow,
}

/// A borrowed MIR operation without verifier-specific contract or report data.
#[derive(Clone, Copy)]
pub(crate) struct LoopOperation<'a, 'tcx> {
    pub location: Location,
    pub is_call: bool,
    pub args: &'a [Operand<'tcx>],
}

#[derive(Default)]
pub(crate) struct LoopPlan<'tcx> {
    pub(crate) entry: Option<LoopContractStep<'tcx>>,
    pub(crate) exits: FxHashMap<(usize, usize), LoopContractStep<'tcx>>,
    pub(crate) exact_ranges: FxHashMap<usize, ExactRange>,
    pub(crate) backedge_bounds: FxHashMap<usize, usize>,
    /// Apply the arbitrary-iteration step after replaying the actual loop entry.
    preserve_entry: bool,
    /// Replay only local scalar dependencies after the arbitrary loop visit.
    project_continuation: bool,
}

impl LoopProofStatus {
    pub(crate) fn discard_unbound_facts(&mut self) {
        *self = Self {
            refuted: self.refuted,
            ..Self::default()
        };
    }
    pub(crate) fn certify_slice_walk(&mut self) {
        self.slice_walk = true;
    }
}

impl<'tcx> LoopPlan<'tcx> {
    pub(crate) fn prepare(
        graph: &PathGraph<'tcx>,
        annotations: &LoopAnnotations<'tcx>,
        proofs: &LoopProofStatuses,
        checkpoint: usize,
        loop_checkpoint: Option<(LoopOperation<'_, 'tcx>, LoopCheckpoint)>,
    ) -> Option<(PathGraph<'tcx>, Self)> {
        if annotations.is_empty() {
            return None;
        }
        for (&header, clauses) in annotations {
            let Some(proof) = proofs.get(&header) else {
                continue;
            };
            let Some((iterator, item)) = proof.range_iteration else {
                continue;
            };
            if let Some((operation, LoopCheckpoint::ReferenceArrayBorrow)) = loop_checkpoint
                && proof
                    .reference_array_return
                    .and_then(|result| result.borrow)
                    != Some(operation.location)
            {
                continue;
            }
            let Some(region) = LoopRegion::new(graph, header) else {
                continue;
            };
            if checkpoint == region.header || !region.blocks.contains(&checkpoint) {
                continue;
            }
            let Some(prefix) = region.iteration_prefix(graph, checkpoint, false) else {
                continue;
            };
            let havoc = if let Some(summary) = &proof.local_array_exit {
                summary
                    .havoc
                    .iter()
                    .copied()
                    .filter(|&local| local != iterator)
                    .collect()
            } else if proof.invariant
                && !proof.refuted
                && let Some((operation, LoopCheckpoint::SliceBounds)) = loop_checkpoint
            {
                let Some(writes) =
                    slice_bounds::checkpoint_writes(graph, &region, &prefix, operation, Some(item))
                else {
                    continue;
                };
                writes
            } else {
                continue;
            };
            let facts = clauses
                .iter()
                .filter(|clause| clause.site.name == LoopAnnotationKind::Invariant)
                .flat_map(|clause| &clause.properties)
                .filter(|fact| fact.kind() == Some(PropertyKind::ValidNum))
                .cloned()
                .collect();
            let mut abstract_graph = graph.clone();
            for (block, successors) in prefix {
                abstract_graph.cfg_block_mut(block).next = successors;
            }
            abstract_graph.refresh_scc();
            let entry = LoopContractStep {
                target: LoopProofTarget {
                    def_id: graph.def_id(),
                    header,
                },
                frame_entry: 0,
                kind: LoopAnnotationKind::Invariant,
                proved: true,
                effect: LoopStepEffect::Facts {
                    havoc,
                    buffers: Vec::new(),
                    facts,
                    range_start: Some(iterator),
                    valued_exits: Vec::new(),
                },
            };
            return Some((
                abstract_graph,
                Self {
                    entry: Some(entry),
                    preserve_entry: true,
                    ..Self::default()
                },
            ));
        }
        if matches!(
            loop_checkpoint,
            Some((_, LoopCheckpoint::ReferenceArrayBorrow))
        ) {
            return None;
        }
        // Start at an arbitrary header visit and replay just the part of this
        // iteration that can reach the operation, stopping before it executes.
        if let Some((operation, kind)) = loop_checkpoint {
            let body = graph.cfg.body();
            let mut loops: Vec<_> = annotations.iter().collect();
            loops.sort_by_key(|(header, _)| header.as_usize());
            for (&header, clauses) in loops {
                let status = proofs.get(&header);
                if status.is_some_and(|proof| proof.refuted) {
                    continue;
                }
                let Some(region) = LoopRegion::new(graph, header) else {
                    continue;
                };
                let outside = !region.blocks.contains(&checkpoint);
                let project_continuation = outside && kind == LoopCheckpoint::Numeric;
                let preserve_entry = project_continuation || kind == LoopCheckpoint::SliceBounds;
                if outside && !preserve_entry {
                    continue;
                }
                let inferred = status.filter(|proof| {
                    kind == LoopCheckpoint::Scalar && !outside && !proof.inferred_bounds.is_empty()
                });
                let mut facts = match supported_facts(graph, clauses) {
                    Some(facts) => facts,
                    None if inferred.is_some()
                        && clauses.iter().all(|c| c.properties.is_empty()) =>
                    {
                        Vec::new()
                    }
                    None => continue,
                };
                if let Some(proof) = inferred {
                    facts.extend(proof.inferred_bounds.iter().map(|bound| bound.property()));
                }
                let mut buffers: Vec<_> = facts
                    .iter()
                    .filter_map(|fact| init_buffer(fact, body))
                    .collect();
                buffers.sort();
                buffers.dedup();
                if !stable_buffer_bindings(body, &buffers) {
                    continue;
                }
                let Some(prefix) = region.iteration_prefix(graph, checkpoint, outside) else {
                    continue;
                };
                let proved = inferred.is_some() || status.is_some_and(|proof| proof.invariant);
                let havoc = if preserve_entry {
                    let dominators = body.basic_blocks.dominators();
                    if !proved
                        || !buffers.is_empty()
                        || checkpoint == region.header
                        || outside
                            && !prefix.keys().all(|&block| {
                                dominators.dominates(header, BasicBlock::from_usize(block))
                            })
                    {
                        continue;
                    }
                    let Some(writes) = (if project_continuation {
                        slice_bounds::loop_scalar_writes(graph, &region)
                    } else {
                        slice_bounds::checkpoint_writes(graph, &region, &prefix, operation, None)
                    }) else {
                        continue;
                    };
                    writes
                } else {
                    let Some(access) = scalar_access(
                        graph.tcx(),
                        body,
                        prefix.keys().copied(),
                        Some((operation.location.block, operation.location.statement_index)),
                        !buffers.is_empty(),
                        &buffers,
                        &FxHashSet::default(),
                        &FxHashSet::default(),
                    ) else {
                        continue;
                    };
                    if !access.buffers.is_empty()
                        || !checkpoint_operands(
                            graph.tcx(),
                            body,
                            operation.args,
                            &buffers,
                            &access.borrows,
                        )
                    {
                        continue;
                    }
                    // Without an incoming replay, start with fresh scalars.
                    body.local_decls
                        .iter_enumerated()
                        .filter_map(|(local, decl)| scalar_value(decl.ty).then_some(local))
                        .collect()
                };
                let mut abstract_graph = graph.clone();
                for (block, successors) in prefix {
                    abstract_graph.cfg_block_mut(block).next = successors;
                }
                let entry = LoopContractStep {
                    target: LoopProofTarget {
                        def_id: graph.def_id(),
                        header,
                    },
                    frame_entry: 0,
                    kind: LoopAnnotationKind::Invariant,
                    proved,
                    effect: LoopStepEffect::Facts {
                        havoc,
                        buffers,
                        facts,
                        range_start: None,
                        valued_exits: Vec::new(),
                    },
                };
                abstract_graph.refresh_scc();
                return Some((
                    abstract_graph,
                    Self {
                        entry: Some(entry),
                        preserve_entry,
                        project_continuation,
                        ..Self::default()
                    },
                ));
            }
        }

        Self::prepare_exits(graph, annotations, proofs, Some(checkpoint))
    }

    /// Replace proved loops with their exit summaries before a checkpoint.
    pub(crate) fn prepare_exits(
        graph: &PathGraph<'tcx>,
        annotations: &LoopAnnotations<'tcx>,
        proofs: &LoopProofStatuses,
        checkpoint: Option<usize>,
    ) -> Option<(PathGraph<'tcx>, Self)> {
        let mut plan = Self::default();
        let mut abstract_graph = None;
        for (&header, clauses) in annotations {
            let Some(proof) = proofs.get(&header) else {
                continue;
            };
            if (checkpoint.is_none()
                || checkpoint == proof.initialized_array_at.map(BasicBlock::as_usize))
                && let Some(summary) = &proof.local_array_exit
            {
                let exit = summary.block.as_usize();
                let step = LoopContractStep {
                    target: LoopProofTarget {
                        def_id: graph.def_id(),
                        header,
                    },
                    frame_entry: 0,
                    kind: LoopAnnotationKind::Exit,
                    proved: true,
                    effect: LoopStepEffect::InitializedArray {
                        havoc: summary.havoc.clone(),
                        array: summary.array,
                    },
                };
                plan.exits.insert((header.as_usize(), exit), step);
                abstract_graph
                    .get_or_insert_with(|| graph.clone())
                    .cfg_block_mut(header.as_usize())
                    .next = [exit].into_iter().collect();
                continue;
            }
            if checkpoint.is_none()
                && let Some(summary) = &proof.cursor_exits
            {
                let candidates = cursor_exit_candidates(clauses);
                let graph = abstract_graph.get_or_insert_with(|| graph.clone());
                graph.cfg_block_mut(header.as_usize()).next =
                    summary.facts.keys().copied().collect();
                for (&exit, indices) in &summary.facts {
                    let step = LoopContractStep {
                        target: LoopProofTarget {
                            def_id: graph.def_id(),
                            header,
                        },
                        frame_entry: 0,
                        kind: LoopAnnotationKind::Exit,
                        proved: true,
                        effect: LoopStepEffect::Facts {
                            havoc: summary.havoc.clone(),
                            buffers: Vec::new(),
                            facts: indices
                                .iter()
                                .map(|&index| candidates[index].clone())
                                .collect(),
                            range_start: None,
                            valued_exits: Vec::new(),
                        },
                    };
                    plan.exits.insert((header.as_usize(), exit), step);
                }
                continue;
            }
            if checkpoint.is_none()
                && let Some((exit, exchange)) = &proof.exchange
            {
                let step = LoopContractStep {
                    target: LoopProofTarget {
                        def_id: graph.def_id(),
                        header,
                    },
                    frame_entry: 0,
                    kind: LoopAnnotationKind::Exit,
                    proved: true,
                    effect: LoopStepEffect::Exchange(exchange.clone()),
                };
                plan.exits
                    .insert((header.as_usize(), exit.as_usize()), step);
                abstract_graph
                    .get_or_insert_with(|| graph.clone())
                    .cfg_block_mut(header.as_usize())
                    .next = [exit.as_usize()].into_iter().collect();
                continue;
            }
            let break_facts = proof
                .break_exits
                .as_ref()
                .filter(|_| proof.invariant)
                .filter(|exits| !exits.alternatives.is_empty());
            let break_fact = break_facts
                .filter(|exits| exits.valued.is_none())
                .and_then(|exits| {
                    if exits.alternatives.iter().any(|exit| exit.facts.is_empty()) {
                        return None;
                    }
                    let alternatives = exits
                        .alternatives
                        .iter()
                        .map(|exit| {
                            Property::conjunction(
                                exit.facts
                                    .iter()
                                    .map(|&(clause, goal)| clauses[clause].properties[goal].clone())
                                    .collect(),
                            )
                        })
                        .collect();
                    Some(Property::new_or(alternatives))
                });
            let valued = break_facts.and_then(|exits| exits.valued.as_ref());
            if proof.exit_facts.is_empty() && break_fact.is_none() && valued.is_none() {
                continue;
            }
            let Some((havoc, buffers)) = proof.proved_writes.clone() else {
                continue;
            };
            let Some(region) = LoopRegion::new(graph, header) else {
                continue;
            };
            if checkpoint.is_some_and(|checkpoint| region.blocks.contains(&checkpoint)) {
                continue;
            }
            let normal = match valued {
                Some((blocks, exit)) => Some((blocks.clone(), [*exit].into_iter().collect())),
                None if proof.direct_exit => region.direct_exits(graph),
                None => clauses
                    .first()
                    .and_then(|source| source.site.loop_span)
                    .and_then(|span| region.normal_exits(graph, span)),
            };
            let Some((blocks, exits)) = normal else {
                continue;
            };
            // Replacing the loop with normal exits must not discard an
            // unwind path. Cleanup needs its own proof before that is safe.
            if blocks.iter().any(|&block| {
                graph
                    .cfg_block(block)
                    .next
                    .iter()
                    .any(|&next| graph.cfg.body().basic_blocks[BasicBlock::from(next)].is_cleanup)
            }) {
                continue;
            }
            if checkpoint.is_some_and(|checkpoint| blocks.contains(&checkpoint)) {
                continue;
            }
            let candidates = exit_candidates(clauses, graph);
            let facts = proof
                .exit_facts
                .iter()
                .map(|&index| candidates[index].clone())
                .chain(break_fact)
                .collect();
            let valued_exits = break_facts
                .into_iter()
                .flat_map(|exits| &exits.alternatives)
                .filter_map(|exit| {
                    Some(ValuedLoopExit {
                        facts: exit
                            .facts
                            .iter()
                            .map(|&(clause, goal)| clauses[clause].properties[goal].clone())
                            .collect(),
                        result: exit.result.clone()?,
                    })
                })
                .collect();
            let step = LoopContractStep {
                target: LoopProofTarget {
                    def_id: graph.def_id(),
                    header,
                },
                frame_entry: 0,
                kind: LoopAnnotationKind::Exit,
                proved: true,
                effect: LoopStepEffect::Facts {
                    havoc,
                    buffers,
                    facts,
                    range_start: proof.exit_range_start,
                    valued_exits,
                },
            };
            for &exit in &exits {
                plan.exits.insert((header.as_usize(), exit), step.clone());
            }
            abstract_graph
                .get_or_insert_with(|| graph.clone())
                .cfg_block_mut(header.as_usize())
                .next = exits;
        }
        let mut abstract_graph = abstract_graph?;
        abstract_graph.refresh_scc();
        Some((abstract_graph, plan))
    }

    pub(crate) fn entry_block(&self) -> usize {
        if self.preserve_entry {
            return 0;
        }
        self.entry
            .as_ref()
            .map_or(0, |entry| entry.target.header.as_usize())
    }

    pub(crate) fn assumed(&self) -> bool {
        self.entry.as_ref().is_some_and(|step| !step.proved)
            || self.exits.values().any(|step| !step.proved)
    }

    pub(crate) fn entry_item(&self) -> Option<RelevantItem<'tcx>> {
        self.entry
            .clone()
            .filter(|_| !self.preserve_entry)
            .map(RelevantItem::LoopContract)
    }

    pub(crate) fn header_step(&self, block: usize) -> Option<&LoopContractStep<'tcx>> {
        self.entry
            .as_ref()
            .filter(|step| self.preserve_entry && step.target.header.as_usize() == block)
    }

    pub(crate) fn uses_proved_contract(&self) -> bool {
        self.entry.as_ref().is_some_and(|step| step.proved)
            || self.exits.values().any(|step| step.proved)
    }

    pub(crate) fn projects_continuation(&self) -> bool {
        self.project_continuation
    }

    pub(crate) fn exit_edges(&self) -> impl Iterator<Item = (BasicBlock, BasicBlock)> + '_ {
        self.exits
            .keys()
            .map(|&(from, to)| (BasicBlock::from(from), BasicBlock::from(to)))
    }

    pub(crate) fn exit_step(
        &self,
        from: BasicBlock,
        to: BasicBlock,
    ) -> Option<&LoopContractStep<'tcx>> {
        self.exits.get(&(from.as_usize(), to.as_usize()))
    }
}

fn index_fact(fact: &Property<'_>) -> bool {
    matches!(
        fact.kind(),
        Some(PropertyKind::IndicesInBound | PropertyKind::NonOverlapPrefix)
    )
}

fn supported_facts<'tcx>(
    graph: &PathGraph<'tcx>,
    clauses: &[LoopAnnotation<'tcx>],
) -> Option<Vec<Property<'tcx>>> {
    let facts: Vec<_> = clauses
        .iter()
        .filter(|clause| clause.site.name == LoopAnnotationKind::Invariant)
        .flat_map(|clause| clause.properties.iter().cloned())
        .collect();
    (!facts.is_empty()
        && facts
            .iter()
            .all(|fact| numeric_fact(graph, fact) || init_buffer(fact, graph.cfg.body()).is_some()))
    .then_some(facts)
}

/// Generate possible exit facts from invariant predicates. The exit replay
/// checks every candidate before it can be used outside the loop.
fn exit_candidates<'tcx>(
    clauses: &[LoopAnnotation<'tcx>],
    graph: &PathGraph<'tcx>,
) -> Vec<Property<'tcx>> {
    let invariants: Vec<_> = clauses
        .iter()
        .filter(|clause| clause.site.name == LoopAnnotationKind::Invariant)
        .flat_map(|clause| &clause.properties)
        .filter(|fact| {
            numeric_fact(graph, fact)
                || index_fact(fact)
                || init_buffer(fact, graph.cfg.body()).is_some()
        })
        .collect();
    let mut candidates = Vec::new();
    let mut seen = FxHashSet::default();
    let mut add = |fact: Property<'tcx>| {
        if seen.insert(fact.clone()) {
            candidates.push(fact);
        }
    };
    for goal in exit_goals(clauses) {
        if numeric_fact(graph, goal)
            || index_fact(goal)
            || init_buffer(goal, graph.cfg.body()).is_some()
        {
            add(goal.clone());
        }
    }
    for &fact in &invariants {
        if fact.kind() == Some(PropertyKind::IndicesInBound)
            && let [array, length, _] = fact.args()
        {
            add(Property::new_atom(
                PropertyKind::IndicesInBound,
                vec![array.clone(), length.clone()],
            ));
        }
        let [PropertyArg::Predicates(predicates)] = fact.args() else {
            add(fact.clone());
            continue;
        };
        for predicate in predicates {
            if !matches!(predicate.op, RelOp::Le | RelOp::Ge | RelOp::Eq) {
                continue;
            }
            let (index, bound) = match (&predicate.lhs, &predicate.rhs) {
                (place @ ContractExpr::Place(_), bound) => (place, bound),
                (bound, place @ ContractExpr::Place(_)) => (place, bound),
                _ => continue,
            };
            if index == bound {
                continue;
            }
            add(Property::new_atom(
                PropertyKind::ValidNum,
                vec![PropertyArg::Predicates(vec![NumericPredicate::new(
                    index.clone(),
                    RelOp::Eq,
                    bound.clone(),
                )])],
            ));
            for &buffer in &invariants {
                if let [target, ty, PropertyArg::Expr(count)] = buffer.args()
                    && init_buffer(buffer, graph.cfg.body()).is_some()
                    && count == index
                {
                    add(Property::new_atom(
                        PropertyKind::Init,
                        vec![target.clone(), ty.clone(), PropertyArg::Expr(bound.clone())],
                    ));
                }
            }
        }
    }
    // A cursor stored in an aggregate (such as Range.start) is not a
    // standalone scalar invariant. It can still yield a whole-buffer Init
    // candidate when a numeric invariant names the same cursor and a stable
    // bound. The exit proof checks the candidate on every normal edge.
    let all_invariants: Vec<_> = clauses
        .iter()
        .filter(|clause| clause.site.name == LoopAnnotationKind::Invariant)
        .flat_map(|clause| &clause.properties)
        .collect();
    for numeric in &all_invariants {
        if numeric.kind() != Some(PropertyKind::ValidNum) {
            continue;
        }
        let [PropertyArg::Predicates(predicates)] = numeric.args() else {
            continue;
        };
        for predicate in predicates {
            if !matches!(predicate.op, RelOp::Le | RelOp::Ge | RelOp::Eq) {
                continue;
            }
            let (index, bound) = match (&predicate.lhs, &predicate.rhs) {
                (ContractExpr::Place(place), bound) if !place.projections.is_empty() => {
                    (&predicate.lhs, bound)
                }
                (bound, ContractExpr::Place(place)) if !place.projections.is_empty() => {
                    (&predicate.rhs, bound)
                }
                _ => continue,
            };
            if !scalar_expr(bound, Some(graph)) {
                continue;
            }
            for init in &all_invariants {
                let [
                    PropertyArg::Expr(ContractExpr::Place(target)),
                    PropertyArg::Ty(element),
                    PropertyArg::Expr(count),
                ] = init.args()
                else {
                    continue;
                };
                if init.kind() == Some(PropertyKind::Init)
                    && target.projections.is_empty()
                    && count == index
                    && target.local_base().and_then(|local| {
                        buffer_element(graph.cfg.body(), Local::from_usize(local))
                    }) == Some(*element)
                {
                    add(Property::new_atom(
                        PropertyKind::Init,
                        vec![
                            init.args()[0].clone(),
                            init.args()[1].clone(),
                            PropertyArg::Expr(bound.clone()),
                        ],
                    ));
                }
            }
        }
    }
    candidates
}

/// Only whole-array facts can survive a summary that discards the cursor.
fn cursor_exit_candidates<'tcx>(clauses: &[LoopAnnotation<'tcx>]) -> Vec<Property<'tcx>> {
    clauses
        .iter()
        .filter(|clause| clause.site.name == LoopAnnotationKind::Invariant)
        .flat_map(|clause| &clause.properties)
        .filter_map(|fact| match (fact.kind()?, fact.args()) {
            (PropertyKind::IndicesInBound, [array, length, _]) => Some(Property::new_atom(
                PropertyKind::IndicesInBound,
                vec![array.clone(), length.clone()],
            )),
            (PropertyKind::NonOverlapPrefix, [array, _]) => Some(Property::new_atom(
                PropertyKind::NonOverlapPrefix,
                vec![
                    array.clone(),
                    PropertyArg::Expr(ContractExpr::Len(Box::new(array.expr()?.clone()), None)),
                ],
            )),
            _ => None,
        })
        .collect()
}

fn exit_goals<'a, 'tcx>(
    clauses: &'a [LoopAnnotation<'tcx>],
) -> impl Iterator<Item = &'a Property<'tcx>> {
    clauses
        .iter()
        .filter(|clause| clause.site.name == LoopAnnotationKind::Exit)
        .flat_map(|clause| &clause.properties)
}

fn numeric_fact<'tcx>(graph: &PathGraph<'tcx>, fact: &Property<'tcx>) -> bool {
    let group = match fact {
        Property::Or(or) => Some(&or.disjuncts),
        Property::And(and) => Some(&and.conjuncts),
        Property::Atom(_) => None,
    };
    if let Some(children) = group {
        return !children.is_empty() && children.iter().all(|p| numeric_fact(graph, p));
    }
    matches!(fact.args(), [PropertyArg::Predicates(preds)]
        if fact.kind() == Some(PropertyKind::ValidNum)
            && preds.iter().all(|pred| scalar_expr(&pred.lhs, Some(graph)) && scalar_expr(&pred.rhs, Some(graph))))
}

fn init_buffer<'tcx>(fact: &Property<'tcx>, body: &Body<'tcx>) -> Option<Local> {
    let [
        PropertyArg::Expr(ContractExpr::Place(place)),
        PropertyArg::Ty(elem),
        PropertyArg::Expr(count),
    ] = fact.args()
    else {
        return None;
    };
    let local = Local::from_usize(place.local_base()?);
    (fact.kind() == Some(PropertyKind::Init)
        && place.projections.is_empty()
        && scalar_expr(count, None)
        && buffer_element(body, local) == Some(*elem))
    .then_some(local)
}

fn scalar_expr<'tcx>(expr: &ContractExpr<'tcx>, graph: Option<&PathGraph<'tcx>>) -> bool {
    match expr {
        ContractExpr::Place(place) => place.local_base().is_some_and(|local| {
            if place.projections.is_empty() {
                return true;
            }
            graph.is_some_and(|graph| {
                let body = graph.cfg.body();
                let ty = body.local_decls[Local::from_usize(local)].ty;
                matches!(ty.kind(), TyKind::Tuple(_))
                    && scalar_value(ty)
                    && place.plain_field_path().is_some()
                    && crate::contract::place::projected_ty(graph.tcx(), ty, &place.projections)
                        .is_some_and(|leaf| leaf.is_integral())
            })
        }),
        ContractExpr::Const(_) | ContractExpr::ConstParam { .. } => true,
        ContractExpr::Unary { expr, .. } => scalar_expr(expr, graph),
        ContractExpr::Len(slice, method) => graph.is_some_and(|graph| {
            let ContractExpr::Place(place) = slice.as_ref() else {
                return false;
            };
            place.projections.is_empty()
                && place.local_base().is_some_and(|local| {
                    slice_bounds::is_stable_shared_slice_argument(
                        graph.cfg.body(),
                        Local::from_usize(local),
                    )
                })
                && method.is_some_and(|method| returns_slice_metadata(graph.tcx(), method))
        }),
        ContractExpr::Binary {
            op: crate::contract::BinOp::Add,
            lhs,
            rhs,
        } => scalar_expr(lhs, graph) && scalar_expr(rhs, graph),
        _ => false,
    }
}
