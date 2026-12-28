//! Summaries for natural loops with an explicit write footprint.

mod proof;
mod slice_bounds;
mod slice_origins;
mod slice_walk;
mod valued_exits;
pub(in crate::verify) use proof::scalar::replay as replay_scalar_checkpoint;
pub(crate) use proof::{LoopProofMode, prove_loop_contracts};
pub(in crate::verify) use proof::{
    preserves_source_storage, prove_in_context, verify_loop_contracts,
};

#[cfg(not(rapx_ty_kind_ref))]
use crate::compat::TyKindRef as _;
use rustc_middle::{
    mir::{
        BasicBlock, Body, BorrowKind, Local, Location, Operand, Place, ProjectionElem, RawPtrKind,
        Rvalue, Statement, StatementKind, TerminatorKind, UnOp, UnwindAction,
        visit::{NonMutatingUseContext, PlaceContext, Visitor},
    },
    ty::{Mutability, Ty, TyCtxt, TyKind},
};

use rustc_span::Span;

use crate::{
    analysis::dataflow::mir_effects::returns_slice_metadata,
    analysis::path::graph::{ExactRange, PathGraph},
    compat::{FxHashMap, FxHashSet, MirTerminatorExt as _},
    contract::{
        ContractExpr, NumericPredicate, Property, PropertyArg, PropertyKind, RelOp,
        loop_annotations::{LoopAnnotation, LoopAnnotationKind, LoopAnnotations},
    },
    def_ids::{other_api, type_ids},
    verify::checkpoint::Checkpoint,
    vm::{
        LoopContractStep, LoopProofTarget, LoopRangeExchange, LoopResult, LoopStepEffect,
        RelevantItem, ValuedLoopExit,
    },
};

#[derive(Default)]
pub(crate) struct LoopProofStatus {
    pub(in crate::verify) invariant: bool,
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
    pub(in crate::verify) max_backedges: Option<usize>,
    /// Checkpoints whose operands are covered by pointer induction, and the
    /// backedge at which their entry obligations repeat.
    pub(in crate::verify) checkpoint_induction: Option<(Vec<BasicBlock>, BasicBlock)>,
    /// The whole return value is a proved array of reborrows of one input slice.
    pub(in crate::verify) reference_array_return: Option<ReferenceArrayReturn>,
    pub(in crate::verify) refuted: bool,
    /// A standard assume_init call whose local array is initialized on every path to it.
    pub(in crate::verify) initialized_array_at: Option<BasicBlock>,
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
pub(in crate::verify) struct ReferenceArrayReturn {
    pub(in crate::verify) source: Local,
    pub(in crate::verify) block: BasicBlock,
    pub(in crate::verify) exclusive: bool,
    pub(in crate::verify) borrow: Option<Location>,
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

pub(in crate::verify) fn exact_ranges(
    proofs: &LoopProofStatuses,
) -> impl Iterator<Item = (usize, ExactRange)> + '_ {
    proofs
        .iter()
        .filter_map(|(header, proof)| proof.exact_range.map(|range| (header.as_usize(), range)))
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub(in crate::verify) enum LoopCheckpoint {
    Scalar,
    SliceBounds,
    Numeric,
    ReferenceArrayBorrow,
}

#[derive(Default)]
pub(crate) struct LoopPlan<'tcx> {
    pub(in crate::verify) entry: Option<LoopContractStep<'tcx>>,
    pub(in crate::verify) exits: FxHashMap<(usize, usize), LoopContractStep<'tcx>>,
    pub(in crate::verify) exact_ranges: FxHashMap<usize, ExactRange>,
    pub(in crate::verify) backedge_bounds: FxHashMap<usize, usize>,
    /// Apply the arbitrary-iteration step after replaying the actual loop entry.
    preserve_entry: bool,
    /// Replay only local scalar dependencies after the arbitrary loop visit.
    project_continuation: bool,
}

impl<'tcx> LoopPlan<'tcx> {
    pub(in crate::verify) fn prepare(
        graph: &PathGraph<'tcx>,
        annotations: &LoopAnnotations<'tcx>,
        proofs: &LoopProofStatuses,
        checkpoint: usize,
        loop_checkpoint: Option<(&Checkpoint<'tcx>, LoopCheckpoint)>,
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
                    != Some(Location {
                        block: operation.block,
                        statement_index: operation.stmt_index,
                    })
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
                let Some(facts) = supported_facts(graph, clauses) else {
                    continue;
                };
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
                let proved = status.is_some_and(|proof| proof.invariant);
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
                        Some((operation.block, operation.stmt_index)),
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
                            &operation.args,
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

    pub(in crate::verify) fn entry_block(&self) -> usize {
        if self.preserve_entry {
            return 0;
        }
        self.entry
            .as_ref()
            .map_or(0, |entry| entry.target.header.as_usize())
    }

    pub(in crate::verify) fn assumed(&self) -> bool {
        self.entry.as_ref().is_some_and(|step| !step.proved)
            || self.exits.values().any(|step| !step.proved)
    }

    pub(in crate::verify) fn entry_item(&self) -> Option<RelevantItem<'tcx>> {
        self.entry
            .clone()
            .filter(|_| !self.preserve_entry)
            .map(RelevantItem::LoopContract)
    }

    pub(in crate::verify) fn header_step(&self, block: usize) -> Option<&LoopContractStep<'tcx>> {
        self.entry
            .as_ref()
            .filter(|step| self.preserve_entry && step.target.header.as_usize() == block)
    }

    pub(in crate::verify) fn uses_proved_contract(&self) -> bool {
        self.entry.as_ref().is_some_and(|step| step.proved)
            || self.exits.values().any(|step| step.proved)
    }

    pub(in crate::verify) fn projects_continuation(&self) -> bool {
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

struct LoopRegion {
    blocks: FxHashSet<usize>,
    header: usize,
}

impl LoopRegion {
    fn new(graph: &PathGraph<'_>, header: BasicBlock) -> Option<Self> {
        let header = header.as_usize();
        let cfg = graph.cfg_block(header);
        let scc = &cfg.scc;
        if scc.enter != header || (scc.nodes.is_empty() && !cfg.next.contains(&header)) {
            return None;
        }
        let blocks: FxHashSet<_> = scc.nodes.iter().copied().chain([header]).collect();
        if !has_single_entry(graph, header, &blocks) {
            return None;
        }
        Some(Self { blocks, header })
    }

    /// An index proof checks every outgoing SCC edge. The first block outside
    /// the SCC is the replay continuation, including a direct `break` tail.
    fn direct_exits(&self, graph: &PathGraph<'_>) -> Option<(FxHashSet<usize>, FxHashSet<usize>)> {
        let body = graph.cfg.body();
        let mut exits = FxHashSet::default();
        for &block in &self.blocks {
            for &next in &graph.cfg_block(block).next {
                if !self.blocks.contains(&next) {
                    let target = &body.basic_blocks[BasicBlock::from(next)];
                    if matches!(target.rapx_terminator().kind, TerminatorKind::Unreachable) {
                        continue;
                    }
                    if target.is_cleanup {
                        return None;
                    }
                    exits.insert(next);
                }
            }
        }
        (!exits.is_empty()).then(|| (self.blocks.clone(), exits))
    }

    /// Recover the normal exits of a source loop. An SCC omits the blocks
    /// on a break path that never comes back to the header. Walk those tails
    /// until execution reaches code outside the loop's source extent.
    fn normal_exits(
        &self,
        graph: &PathGraph<'_>,
        span: Span,
    ) -> Option<(FxHashSet<usize>, FxHashSet<usize>)> {
        let body = graph.cfg.body();
        let header = BasicBlock::from(self.header);
        let slot = loop_result_slot(body, header, span);
        if let Some(exit) = self.unit_return_exit(graph, span, slot) {
            return Some((self.blocks.clone(), [exit].into_iter().collect()));
        }
        let result = slot?;

        let mut blocks = FxHashSet::default();
        let mut exits = FxHashSet::default();
        let mut visited = FxHashSet::default();
        let mut work = vec![(self.header, false)];
        while let Some((block, completed)) = work.pop() {
            if !visited.insert((block, completed)) {
                continue;
            }
            let data = &body.basic_blocks[BasicBlock::from(block)];
            if data.is_cleanup {
                // Unwinding does not complete a normal loop result.
                continue;
            }
            if matches!(data.rapx_terminator().kind, TerminatorKind::Unreachable) {
                continue;
            }
            let completed = completed
                || data
                    .statements
                    .iter()
                    .any(|statement| writes_loop_result(statement, result, span));
            if block_is_outside_loop(data, span, result)? {
                // A return or a labeled break out of an enclosing loop does
                // not complete this loop's result.
                if !completed || self.blocks.contains(&block) {
                    return None;
                }
                exits.insert(block);
                continue;
            }
            blocks.insert(block);
            let next = &graph.cfg_block(block).next;
            if next.is_empty() {
                return None;
            }
            work.extend(
                next.iter()
                    .map(|&next| (next, completed && next != self.header)),
            );
        }
        if exits.is_empty() || !has_single_entry(graph, self.header, &blocks) {
            return None;
        }
        Some((blocks, exits))
    }

    /// A tail loop can write () directly into the return place. With a
    /// trailing semicolon rustc can instead write the loop temporary and
    /// then assign () to the return place at the enclosing function's span.
    /// Only cut the unique edge from the header to a pure return block.
    fn unit_return_exit(
        &self,
        graph: &PathGraph<'_>,
        span: Span,
        slot: Option<Local>,
    ) -> Option<usize> {
        use rustc_middle::mir::RETURN_PLACE;

        let body = graph.cfg.body();
        if !body.return_ty().is_unit() || span.is_dummy() {
            return None;
        }
        let mut exits = self.blocks.iter().flat_map(|&from| {
            graph
                .cfg_block(from)
                .next
                .iter()
                .filter(|to| !self.blocks.contains(*to))
                .map(move |&to| (from, to))
        });
        let (from, exit) = exits.next()?;
        if from != self.header || exits.next().is_some() {
            return None;
        }
        let data = &body.basic_blocks[BasicBlock::from(exit)];
        if data.is_cleanup || !matches!(data.rapx_terminator().kind, TerminatorKind::Return) {
            return None;
        }
        let mut effects = data.statements.iter().filter(|s| {
            !matches!(
                s.kind,
                StatementKind::StorageLive(_) | StatementKind::StorageDead(_) | StatementKind::Nop
            )
        });
        let result = effects.next()?;
        let location = result.source_info.span;
        if location.lo() != span.lo()
            || location.hi() != span.hi()
            || !writes_loop_result(result, slot.unwrap_or(RETURN_PLACE), span)
        {
            return None;
        }
        if slot.is_some() {
            let ret = effects.next()?;
            if !writes_loop_result(ret, RETURN_PLACE, body.span) {
                return None;
            }
        }
        effects.next().is_none().then_some(exit)
    }

    /// Keep paths that reach the checkpoint before revisiting the header.
    /// Cycles on these paths still require the ordinary bounded analysis.
    fn iteration_prefix(
        &self,
        graph: &PathGraph<'_>,
        checkpoint: usize,
        outside: bool,
    ) -> Option<FxHashMap<usize, FxHashSet<usize>>> {
        let mut predecessors: FxHashMap<usize, Vec<usize>> = FxHashMap::default();
        for block in 0..graph.cfg.blocks.len() {
            if block == checkpoint || !outside && !self.blocks.contains(&block) {
                continue;
            }
            for &next in &graph.cfg_block(block).next {
                if next != self.header && (outside || self.blocks.contains(&next)) {
                    predecessors.entry(next).or_default().push(block);
                }
            }
        }
        let mut reaches_checkpoint = FxHashSet::default();
        let mut work = vec![checkpoint];
        while let Some(block) = work.pop() {
            if reaches_checkpoint.insert(block)
                && let Some(incoming) = predecessors.get(&block)
            {
                work.extend(incoming.iter().copied());
            }
        }
        if !reaches_checkpoint.contains(&self.header) {
            return None;
        }

        let mut successors = FxHashMap::default();
        let mut degrees = FxHashMap::default();
        let mut work = vec![self.header];
        while let Some(block) = work.pop() {
            if successors.contains_key(&block) {
                continue;
            }
            let nexts: FxHashSet<_> = if block == checkpoint {
                FxHashSet::default()
            } else {
                graph
                    .cfg_block(block)
                    .next
                    .iter()
                    .copied()
                    .filter(|next| *next != self.header && reaches_checkpoint.contains(next))
                    .collect()
            };
            for &next in &nexts {
                *degrees.entry(next).or_insert(0) += 1;
                work.push(next);
            }
            successors.insert(block, nexts);
        }

        let mut ready = vec![self.header];
        let mut count = 0;
        while let Some(block) = ready.pop() {
            count += 1;
            for next in &successors[&block] {
                let degree = degrees.get_mut(next).unwrap();
                *degree -= 1;
                if *degree == 0 {
                    ready.push(*next);
                }
            }
        }
        (count == successors.len()).then_some(successors)
    }
}

fn has_single_entry(graph: &PathGraph<'_>, header: usize, blocks: &FxHashSet<usize>) -> bool {
    (header == 0 || !blocks.contains(&0))
        && graph.cfg.blocks.iter().enumerate().all(|(block, cfg)| {
            blocks.contains(&block)
                || cfg
                    .next
                    .iter()
                    .all(|next| *next == header || !blocks.contains(next))
        })
}

/// rustc makes the destination of a unit-valued loop live at its source span.
/// Only consider storage introduced before the header rather than temporary
/// values in the normal-exit and break tails.
fn loop_result_slot(body: &Body<'_>, header: BasicBlock, span: Span) -> Option<Local> {
    let dominators = body.basic_blocks.dominators();
    let mut slots = body
        .basic_blocks
        .iter_enumerated()
        .filter(|(block, _)| {
            *block != header
                && dominators.is_reachable(*block)
                && dominators.dominates(*block, header)
        })
        .flat_map(|(_, data)| &data.statements)
        .filter_map(|statement| {
            let StatementKind::StorageLive(local) = statement.kind else {
                return None;
            };
            let location = statement.source_info.span;
            if !body.local_decls[local].ty.is_unit() || !location.contains(span) {
                return None;
            }
            // For a loop at the end of a block (including an unsafe block),
            // StorageLive can cover the enclosing block. Require the exact
            // loop span on the result write at the header's exit instead.
            let exact = location.lo() == span.lo() && location.hi() == span.hi();
            (exact
                || body.basic_blocks[header]
                    .rapx_terminator()
                    .successors()
                    .any(|next| {
                        let data = &body.basic_blocks[next];
                        !data.is_cleanup
                            && data.statements.iter().any(|s| {
                                let site = s.source_info.span;
                                site.lo() == span.lo()
                                    && site.hi() == span.hi()
                                    && writes_loop_result(s, local, span)
                            })
                    }))
            .then_some(local)
        });
    let slot = slots.next()?;
    slots.next().is_none().then_some(slot)
}

fn writes_loop_result(statement: &Statement<'_>, result: Local, span: Span) -> bool {
    span.contains(statement.source_info.span.source_callsite())
        && matches!(&statement.kind, StatementKind::Assign(assign)
            if assign.0.as_local() == Some(result)
                && matches!(&assign.1, Rvalue::Use(Operand::Constant(value), ..) if value.const_.ty().is_unit()))
}

/// Outside blocks are replayed in full. Refuse a cut within a block that has
/// both loop effects and continuation effects. Storage markers, gotos, and
/// the final assignment of the unit result can be replayed on either side.
fn block_is_outside_loop(
    data: &rustc_middle::mir::BasicBlockData<'_>,
    span: Span,
    result: Local,
) -> Option<bool> {
    block_outside_except(data, span, |statement| {
        writes_loop_result(statement, result, span)
    })
}

fn block_outside_except(
    data: &rustc_middle::mir::BasicBlockData<'_>,
    span: Span,
    is_result: impl Fn(&Statement<'_>) -> bool,
) -> Option<bool> {
    let effects = data.statements.iter().filter_map(|statement| {
        (!matches!(
            statement.kind,
            StatementKind::StorageLive(_) | StatementKind::StorageDead(_) | StatementKind::Nop
        ) && !is_result(statement))
        .then_some(statement.source_info.span)
    });
    let terminator = data.rapx_terminator();
    let term_span = (!matches!(terminator.kind, TerminatorKind::Goto { .. }))
        .then_some(terminator.source_info.span);
    let mut inside = false;
    let mut outside = false;
    for effect in effects.chain(term_span) {
        let effect = effect.source_callsite();
        if effect.is_dummy() {
            return None;
        }
        if span.contains(effect) {
            inside = true;
        } else if effect.hi() <= span.lo() || effect.lo() >= span.hi() {
            outside = true;
        } else {
            return None;
        }
    }
    (!(inside && outside)).then_some(outside)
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

fn maybe_uninit_scalar(ty: Ty<'_>) -> Option<Ty<'_>> {
    let TyKind::Adt(def, args) = ty.kind() else {
        return None;
    };
    if !type_ids::is_maybe_uninit_type(def.did()) {
        return None;
    }
    args.first()
        .and_then(|arg| arg.as_type())
        .filter(|ty| ty.is_integral() || ty.is_bool())
}

fn buffer_element<'tcx>(body: &Body<'tcx>, local: Local) -> Option<Ty<'tcx>> {
    if !(1..=body.arg_count).contains(&local.as_usize()) {
        return None;
    }
    let TyKind::Ref(_, inner, Mutability::Mut) = body.local_decls[local].ty.kind() else {
        return None;
    };
    let (TyKind::Array(elem, _) | TyKind::Slice(elem)) = inner.kind_ref() else {
        return None;
    };
    maybe_uninit_scalar(*elem)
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

pub(in crate::verify) fn scalar_value(ty: Ty<'_>) -> bool {
    ty.is_integral()
        || ty.is_bool()
        || matches!(ty.kind(), TyKind::Tuple(fields) if fields.iter().all(scalar_value))
}

/// Track direct writes only. No storage in the footprint may be addressed,
/// even outside the loop, because the VM must replace every observable value.
fn footprint_with_reads<'tcx>(
    tcx: TyCtxt<'tcx>,
    body: &Body<'tcx>,
    blocks: &FxHashSet<usize>,
    memory: bool,
    reads: &FxHashSet<Location>,
    ignored: &FxHashSet<Location>,
) -> Option<(Vec<Local>, Vec<Local>)> {
    let access = scalar_access(
        tcx,
        body,
        blocks.iter().copied(),
        None,
        memory,
        &[],
        reads,
        ignored,
    )?;
    let writes = access.writes;
    let scratch: FxHashSet<_> = writes
        .iter()
        .copied()
        .filter(|&local| !scalar_value(body.local_decls[local].ty))
        .collect();
    // Wrapper temporaries may carry arbitrary payloads. Only omit them
    // from havoc when they never occur outside the summarized loop.
    if !scratch.is_empty() {
        let mut uses = LocalUse {
            locals: &scratch,
            found: false,
        };
        for (block, data) in body.basic_blocks.iter_enumerated() {
            if !blocks.contains(&block.as_usize()) {
                uses.visit_basic_block_data(block, data);
            }
        }
        if uses.found {
            return None;
        }
    }
    for block in body.basic_blocks.iter() {
        for statement in &block.statements {
            if let StatementKind::Assign(assign) = &statement.kind
                && let Rvalue::Ref(_, _, place) | Rvalue::RawPtr(_, place) = &assign.1
                && writes.contains(&place.local)
            {
                return None;
            }
        }
    }
    let mut writes: Vec<_> = writes
        .into_iter()
        .filter(|local| !scratch.contains(local))
        .collect();
    let mut buffers: Vec<_> = access.buffers.into_iter().collect();
    writes.sort();
    buffers.sort();
    Some((writes, buffers))
}

struct LocalUse<'a> {
    locals: &'a FxHashSet<Local>,
    found: bool,
}

impl<'tcx> Visitor<'tcx> for LocalUse<'_> {
    fn visit_local(&mut self, local: Local, _: PlaceContext, _: Location) {
        self.found |= self.locals.contains(&local);
    }
}

/// At an arbitrary iteration we can reuse the pointer values of these
/// parameters only if no MIR operation can change their bindings.
fn stable_buffer_bindings(body: &Body<'_>, buffers: &[Local]) -> bool {
    unchanged_bindings(body, buffers, false)
}

/// Exit proofs also require the original binding to remain live.
pub(in crate::verify) fn binding_is_live(body: &Body<'_>, local: Local) -> bool {
    unchanged_bindings(body, &[local], true)
}

fn unchanged_bindings(body: &Body<'_>, locals: &[Local], require_live: bool) -> bool {
    struct BindingUse<'a> {
        locals: &'a [Local],
        require_live: bool,
        invalidated: bool,
    }

    impl<'tcx> Visitor<'tcx> for BindingUse<'_> {
        fn visit_place(&mut self, place: &Place<'tcx>, context: PlaceContext, _: Location) {
            self.invalidated |= place
                .as_local()
                .is_some_and(|local| self.locals.contains(&local))
                && (context.is_mutating_use()
                    || context.may_observe_address()
                    || self.require_live
                        && matches!(
                            context,
                            PlaceContext::NonMutatingUse(NonMutatingUseContext::Move)
                        ));
        }

        fn visit_statement(&mut self, statement: &Statement<'tcx>, location: Location) {
            self.invalidated |= self.require_live
                && matches!(statement.kind, StatementKind::StorageDead(local) if self.locals.contains(&local));
            self.super_statement(statement, location);
        }
    }

    if locals.is_empty() {
        return true;
    }
    let mut uses = BindingUse {
        locals,
        require_live,
        invalidated: false,
    };
    for (block, data) in body.basic_blocks.iter_enumerated() {
        uses.visit_basic_block_data(block, data);
    }
    !uses.invalidated
}

fn checkpoint_operands<'tcx>(
    tcx: TyCtxt<'tcx>,
    body: &Body<'tcx>,
    args: &[Operand<'tcx>],
    buffers: &[Local],
    borrows: &FxHashSet<Local>,
) -> bool {
    args.iter().all(|arg| match arg {
        Operand::Copy(place) | Operand::Move(place) => {
            scalar_place(body, place)
                || place
                    .as_local()
                    .is_some_and(|local| buffers.contains(&local) || borrows.contains(&local))
        }
        Operand::Constant(_) => scalar_value(arg.ty(&body.local_decls, tcx)),
        _ => false,
    })
}

#[allow(clippy::too_many_arguments)]
fn scalar_access<'a, 'tcx>(
    tcx: TyCtxt<'tcx>,
    body: &'a Body<'tcx>,
    blocks: impl IntoIterator<Item = usize>,
    stop_before: Option<(BasicBlock, usize)>,
    memory: bool,
    entry_buffers: &[Local],
    modeled_reads: &FxHashSet<Location>,
    ignored: &FxHashSet<Location>,
) -> Option<ScalarAccess<'a, 'tcx>> {
    let mut access = ScalarAccess {
        body,
        writes: FxHashSet::default(),
        buffers: FxHashSet::default(),
        metadata_temps: FxHashSet::default(),
        borrows: FxHashSet::default(),
        proof_read_temps: FxHashSet::default(),
        memory,
        unsupported: false,
    };
    for &location in modeled_reads {
        let data = &body.basic_blocks[location.block];
        if let Some(statement) = data.statements.get(location.statement_index) {
            if let StatementKind::Assign(assign) = &statement.kind
                && let Some(local) = assign.0.as_local()
                && body.local_decls[local].ty.is_ref()
            {
                access.proof_read_temps.insert(local);
            }
        } else if let TerminatorKind::Call { destination, .. } = &data.rapx_terminator().kind
            && let Some(local) = destination.as_local()
        {
            access.proof_read_temps.insert(local);
        }
    }
    for block in blocks {
        let block = BasicBlock::from(block);
        let data = &body.basic_blocks[block];
        if data.is_cleanup {
            return None;
        }
        let stop = stop_before.filter(|&(target, _)| block == target);
        let statement_end = stop.map_or(data.statements.len(), |(_, index)| index);
        let mut statements = data
            .statements
            .get(..statement_end)?
            .iter()
            .enumerate()
            .peekable();
        while let Some((index, statement)) = statements.next() {
            if ignored.contains(&Location {
                block,
                statement_index: index,
            }) {
                continue;
            }
            if memory
                && let Some((_, next)) = statements.peek()
                && let Some((_, pointer, length)) = slice_metadata_read(body, statement, next)
            {
                access.writes.extend([pointer, length]);
                access.metadata_temps.insert(pointer);
                statements.next();
                continue;
            }
            match &statement.kind {
                StatementKind::Assign(assign) => {
                    let location = Location {
                        block,
                        statement_index: index,
                    };
                    let place = &assign.0;
                    if modeled_reads.contains(&location) {
                        access.writes.insert(place.local);
                        continue;
                    }
                    // A shared borrow formed in the checkpoint block is
                    // definite on every path to this call.
                    if (stop.is_some() || stop_before.is_none())
                        && let Some(local) = place.as_local()
                        && let Rvalue::Ref(_, BorrowKind::Shared, referent) = &assign.1
                        && entry_buffers.contains(&referent.local)
                        && matches!(
                            &referent.projection[..],
                            [ProjectionElem::Deref]
                                | [
                                    ProjectionElem::Deref,
                                    ProjectionElem::Index(_) | ProjectionElem::ConstantIndex { .. }
                                ]
                        )
                        && (stop.is_some() || referent.projection.len() == 1)
                    {
                        access.borrows.insert(local);
                    } else if memory
                        && matches!(
                            &place.projection[..],
                            [
                                ProjectionElem::Deref,
                                ProjectionElem::Index(_) | ProjectionElem::ConstantIndex { .. }
                            ]
                        )
                        && buffer_element(body, place.local).is_some()
                    {
                        // Indexed writes stay within the referenced buffer on
                        // normal paths. Keep its entire backing storage in the footprint.
                        access.buffers.insert(place.local);
                        access.visit_rvalue(&assign.1, location);
                    } else {
                        access.writes.insert(place.local);
                        access.visit_statement(statement, location);
                    }
                }
                StatementKind::StorageLive(local) | StatementKind::StorageDead(local) => {
                    // A reference-valued call result may have storage reserved
                    // before its call. The checkpoint never reads that result.
                    if access.proof_read_temps.contains(local)
                        || entry_buffers.is_empty()
                        || !body.local_decls[*local].ty.is_ref()
                    {
                        access.writes.insert(*local);
                    }
                }
                StatementKind::Nop => {}
                _ => return None,
            }
        }
        if stop.is_some() {
            continue;
        }
        let terminator = data.rapx_terminator();
        if ignored.contains(&Location {
            block,
            statement_index: data.statements.len(),
        }) {
            continue;
        }
        if modeled_reads.contains(&Location {
            block,
            statement_index: data.statements.len(),
        }) {
            if let TerminatorKind::Call { destination, .. } = &terminator.kind {
                access.writes.insert(destination.local);
            }
            continue;
        }
        match &terminator.kind {
            TerminatorKind::Goto { .. } | TerminatorKind::SwitchInt { .. } => {}
            TerminatorKind::Assert { unwind, .. }
                if !matches!(unwind, UnwindAction::Cleanup(_)) => {}
            TerminatorKind::Call {
                func,
                args,
                destination,
                target: Some(_),
                unwind,
                ..
            } if stop_before.is_none()
                && !entry_buffers.is_empty()
                && !matches!(unwind, UnwindAction::Cleanup(_))
                && matches!(&args[..], [arg] if arg.node.place()
                        .and_then(|place| place.as_local())
                        .is_some_and(|local| entry_buffers.contains(&local) || access.borrows.contains(&local)))
                && func
                    .const_fn_def()
                    .is_some_and(|(id, _)| returns_slice_metadata(tcx, id)) =>
            {
                access.writes.insert(destination.local);
                continue;
            }
            TerminatorKind::Call {
                func,
                destination,
                target: Some(_),
                unwind,
                ..
            } if !matches!(unwind, UnwindAction::Cleanup(_))
                && func.const_fn_def().is_some_and(|(id, _)| {
                    (id.is_local()
                        && tcx.is_mir_available(id)
                        && is_empty_unit_body(tcx.optimized_mir(id)))
                        || (memory && other_api::is_maybe_uninit_constructor(tcx, id))
                }) =>
            {
                access.writes.insert(destination.local);
            }
            _ => return None,
        }
        access.visit_terminator(
            terminator,
            Location {
                block,
                statement_index: data.statements.len(),
            },
        );
    }
    if access.unsupported
        || access
            .writes
            .iter()
            .any(|&local| !access.supports_local(local))
    {
        return None;
    }
    Some(access)
}

/// MIR obtains a slice's length by taking a fake raw borrow and immediately
/// extracting its metadata. This pair neither reads nor writes the elements.
fn slice_metadata_read<'tcx>(
    body: &Body<'tcx>,
    borrow: &Statement<'tcx>,
    metadata: &Statement<'tcx>,
) -> Option<(Local, Local, Local)> {
    let StatementKind::Assign(borrow) = &borrow.kind else {
        return None;
    };
    let Rvalue::RawPtr(RawPtrKind::FakeForPtrMetadata, buffer) = &borrow.1 else {
        return None;
    };
    if !matches!(&buffer.projection[..], [ProjectionElem::Deref])
        || buffer_element(body, buffer.local).is_none()
    {
        return None;
    }
    let pointer = borrow.0.as_local()?;
    let StatementKind::Assign(metadata) = &metadata.kind else {
        return None;
    };
    let Rvalue::UnaryOp(UnOp::PtrMetadata, Operand::Move(source) | Operand::Copy(source)) =
        &metadata.1
    else {
        return None;
    };
    let length = metadata.0.as_local()?;
    (source.as_local() == Some(pointer) && body.local_decls[length].ty.is_integral()).then_some((
        buffer.local,
        pointer,
        length,
    ))
}

/// Calls traversed by a scalar prefix or skipped by an exit summary must have
/// no effects. An empty unit body can still initialize its return slot.
fn is_empty_unit_body(body: &Body<'_>) -> bool {
    if body.basic_blocks.len() != 1 {
        return false;
    }
    let block = &body.basic_blocks[BasicBlock::from(0_usize)];
    body.local_decls[Local::from_usize(0)].ty.is_unit()
        && matches!(block.rapx_terminator().kind, TerminatorKind::Return)
        && block.statements.iter().all(|stmt| {
            matches!(&stmt.kind, StatementKind::Assign(assign)
                if assign.0.as_local() == Some(Local::from_usize(0))
                    && matches!(&assign.1, Rvalue::Use(Operand::Constant(value), ..) if value.const_.ty().is_unit()))
        })
}

struct ScalarAccess<'a, 'tcx> {
    body: &'a Body<'tcx>,
    writes: FxHashSet<Local>,
    buffers: FxHashSet<Local>,
    metadata_temps: FxHashSet<Local>,
    borrows: FxHashSet<Local>,
    proof_read_temps: FxHashSet<Local>,
    memory: bool,
    unsupported: bool,
}

impl<'tcx> Visitor<'tcx> for ScalarAccess<'_, 'tcx> {
    fn visit_place(&mut self, place: &Place<'tcx>, _: PlaceContext, _: Location) {
        self.unsupported |= !scalar_place(self.body, place)
            && !(self.memory
                && place.projection.is_empty()
                && maybe_uninit_scalar(self.body.local_decls[place.local].ty).is_some());
    }
}

impl ScalarAccess<'_, '_> {
    fn buffer_writes_within(&self, buffers: &[Local]) -> bool {
        self.buffers.iter().all(|local| buffers.contains(local))
    }

    fn supports_local(&self, local: Local) -> bool {
        let ty = self.body.local_decls[local].ty;
        scalar_value(ty)
            || self.metadata_temps.contains(&local)
            || self.proof_read_temps.contains(&local)
            || (self.memory && maybe_uninit_scalar(ty).is_some())
    }
}

fn scalar_place<'tcx>(body: &Body<'tcx>, place: &Place<'tcx>) -> bool {
    scalar_value(body.local_decls[place.local].ty)
        && place
            .projection
            .iter()
            .all(|elem| matches!(elem, ProjectionElem::Field(..)))
}
