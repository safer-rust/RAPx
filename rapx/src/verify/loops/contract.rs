//! Summaries for natural loops with an explicit write footprint.

mod exits;
mod proof;
pub(crate) use proof::prove_loop_contracts;
pub(in crate::verify) use proof::verify_loop_contracts;

#[cfg(not(rapx_ty_kind_ref))]
use crate::compat::TyKindRef as _;
use rustc_hir::def_id::DefId;
use rustc_middle::{
    mir::{
        BasicBlock, Body, BorrowKind, Local, Location, Operand, Place, ProjectionElem,
        RETURN_PLACE, RawPtrKind, Rvalue, START_BLOCK, Statement, StatementKind, TerminatorKind,
        UnOp, UnwindAction,
        visit::{PlaceContext, Visitor},
    },
    ty::{Mutability, Ty, TyCtxt, TyKind},
};

use rustc_span::Span;

use crate::{
    analysis::path::graph::PathGraph,
    compat::{FxHashMap, FxHashSet, MirTerminatorExt as _},
    contract::{
        ContractExpr, Property, PropertyArg, PropertyKind,
        loop_annotations::{LoopAnnotation, LoopAnnotationKind, LoopAnnotations},
    },
    def_ids::{other_api, type_ids},
    verify::checkpoint::Checkpoint,
    vm::{LoopContractStep, LoopProofTarget, RelevantItem},
};
use exits::ExitContracts;

#[derive(Default)]
pub(crate) struct LoopProofStatus {
    pub(in crate::verify) invariant: bool,
    ensures: bool,
    pub(in crate::verify) refuted: bool,
    /// Write footprint validated by the independent memory proof.
    proved_writes: Option<(Vec<Local>, Vec<Local>)>,
    /// The exit edges and result replay validated by the independent proof.
    proved_exits: Option<ExitContracts>,
}

pub(crate) type LoopProofStatuses = FxHashMap<BasicBlock, LoopProofStatus>;

#[derive(Default)]
pub(crate) struct LoopPlan<'tcx> {
    pub(in crate::verify) entry: Option<LoopContractStep<'tcx>>,
    pub(in crate::verify) exits: FxHashMap<(usize, usize), LoopContractStep<'tcx>>,
    forwarders: FxHashSet<usize>,
}

impl<'tcx> LoopPlan<'tcx> {
    pub(in crate::verify) fn prepare(
        graph: &PathGraph<'tcx>,
        annotations: &LoopAnnotations<'tcx>,
        proofs: &LoopProofStatuses,
        checkpoint: usize,
        loop_checkpoint: Option<&Checkpoint<'tcx>>,
    ) -> Option<(PathGraph<'tcx>, Self)> {
        if annotations.is_empty() {
            return None;
        }
        // Start at an arbitrary header visit and replay just the part of this
        // iteration that can reach the operation, stopping before it executes.
        if let Some(operation) = loop_checkpoint {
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
                if !region.blocks.contains(&checkpoint) {
                    continue;
                }
                let Some(facts) = supported_facts(body, clauses, LoopAnnotationKind::Invariant)
                else {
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
                let Some(prefix) = region.iteration_prefix(graph, checkpoint) else {
                    continue;
                };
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
                let mut abstract_graph = graph.clone();
                for (block, successors) in prefix {
                    abstract_graph.cfg_block_mut(block).next = successors;
                }
                // Prefixes may assign even locals not written by the loop.
                // Start with a fresh value for every scalar local.
                let entry = LoopContractStep {
                    target: LoopProofTarget {
                        def_id: graph.def_id(),
                        header,
                    },
                    kind: LoopAnnotationKind::Invariant,
                    proved: status.is_some_and(|proof| proof.invariant),
                    havoc: body
                        .local_decls
                        .iter_enumerated()
                        .filter_map(|(local, decl)| scalar_value(decl.ty).then_some(local))
                        .collect(),
                    buffers,
                    facts,
                    result: None,
                };
                abstract_graph.refresh_scc();
                return Some((
                    abstract_graph,
                    Self {
                        entry: Some(entry),
                        ..Self::default()
                    },
                ));
            }
        }

        Self::prepare_exits(graph, annotations, proofs, checkpoint, false)
    }

    /// Replace proved loops that finish before the candidate with their exit summaries.
    pub(crate) fn prepare_proved_exits(
        graph: &PathGraph<'tcx>,
        annotations: &LoopAnnotations<'tcx>,
        proofs: &LoopProofStatuses,
        checkpoint: BasicBlock,
    ) -> Option<(PathGraph<'tcx>, Self)> {
        Self::prepare_exits(graph, annotations, proofs, checkpoint.as_usize(), true)
    }

    fn prepare_exits(
        graph: &PathGraph<'tcx>,
        annotations: &LoopAnnotations<'tcx>,
        proofs: &LoopProofStatuses,
        checkpoint: usize,
        proved_only: bool,
    ) -> Option<(PathGraph<'tcx>, Self)> {
        let body = graph.cfg.body();
        let mut plan = Self::default();
        let mut abstract_graph = None;
        for (&header, clauses) in annotations {
            let status = proofs.get(&header);
            let proved = status.is_some_and(|proof| proof.ensures);
            if (proved_only && !proved) || status.is_some_and(|proof| proof.refuted) {
                continue;
            }
            if exits::per_exit(clauses) {
                if !proved {
                    continue;
                }
                let Some((contracts, (havoc, buffers))) = status.and_then(|proof| {
                    proof
                        .proved_exits
                        .as_ref()
                        .zip(proof.proved_writes.as_ref())
                }) else {
                    continue;
                };
                if contracts.blocks.contains(&checkpoint) {
                    continue;
                }
                let abstract_graph = abstract_graph.get_or_insert_with(|| graph.clone());
                let mut successors = FxHashSet::default();
                for (&(proxy, destination), exit) in &contracts.exits {
                    if successors.insert(proxy) {
                        abstract_graph.cfg_block_mut(proxy).next.clear();
                    }
                    abstract_graph.cfg_block_mut(proxy).next.insert(destination);
                    plan.exits.insert(
                        (proxy, destination),
                        LoopContractStep {
                            target: LoopProofTarget {
                                def_id: graph.def_id(),
                                header,
                            },
                            kind: LoopAnnotationKind::Ensures,
                            proved: true,
                            havoc: havoc.clone(),
                            buffers: buffers.clone(),
                            facts: exit.facts(clauses).cloned().collect(),
                            result: exit.result.clone(),
                        },
                    );
                }
                // The header-to-proxy edges select only the exit identity.
                plan.forwarders.insert(header.as_usize());
                abstract_graph.cfg_block_mut(header.as_usize()).next = successors;
                continue;
            }
            let Some(region) = LoopRegion::new(graph, header) else {
                continue;
            };
            if region.blocks.contains(&checkpoint) {
                continue;
            }
            let Some(loop_span) = clauses.first().and_then(|source| source.loop_span) else {
                continue;
            };
            let Some((blocks, exits)) = region.normal_exits(graph, loop_span) else {
                continue;
            };
            if blocks.contains(&checkpoint) {
                continue;
            }
            let Some(facts) = supported_facts(body, clauses, LoopAnnotationKind::Ensures) else {
                continue;
            };
            let memory = facts
                .iter()
                .any(|fact| fact.kind() == Some(PropertyKind::Init));
            let Some((havoc, buffers)) = status
                .and_then(|proof| proof.proved_writes.clone())
                .or_else(|| footprint(graph.tcx(), body, &blocks, memory))
            else {
                continue;
            };
            let step = LoopContractStep {
                target: LoopProofTarget {
                    def_id: graph.def_id(),
                    header,
                },
                kind: LoopAnnotationKind::Ensures,
                proved,
                havoc,
                buffers,
                facts,
                result: None,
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
        self.entry
            .as_ref()
            .map_or(0, |entry| entry.target.header.as_usize())
    }

    pub(in crate::verify) fn assumed(&self) -> bool {
        self.entry.as_ref().is_some_and(|step| !step.proved)
            || self.exits.values().any(|step| !step.proved)
    }

    pub(in crate::verify) fn entry_item(&self) -> Option<RelevantItem<'tcx>> {
        self.entry.clone().map(RelevantItem::LoopContract)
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

    pub(crate) fn forwards(&self, block: usize) -> bool {
        self.forwarders.contains(&block)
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
        let result = loop_result_slot(body, header, span)?;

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
                return None;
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

    /// Keep paths that reach the checkpoint before revisiting the header.
    /// Cycles on these paths still require the ordinary bounded analysis.
    fn iteration_prefix(
        &self,
        graph: &PathGraph<'_>,
        checkpoint: usize,
    ) -> Option<FxHashMap<usize, FxHashSet<usize>>> {
        let mut predecessors: FxHashMap<usize, Vec<usize>> = FxHashMap::default();
        for &block in &self.blocks {
            if block == checkpoint {
                continue;
            }
            for &next in &graph.cfg_block(block).next {
                if next != self.header && self.blocks.contains(&next) {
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
            (location.lo() == span.lo()
                && location.hi() == span.hi()
                && body.local_decls[local].ty.is_unit())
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

fn supported_facts<'tcx>(
    body: &Body<'tcx>,
    clauses: &[LoopAnnotation<'tcx>],
    kind: LoopAnnotationKind,
) -> Option<Vec<Property<'tcx>>> {
    let facts: Vec<_> = clauses
        .iter()
        .filter(|clause| clause.name == kind)
        .flat_map(|clause| clause.properties.iter().cloned())
        .collect();
    (!facts.is_empty()
        && facts
            .iter()
            .all(|fact| numeric_fact(fact) || init_buffer(fact, body).is_some()))
    .then_some(facts)
}

fn numeric_fact(fact: &Property<'_>) -> bool {
    matches!(fact.args(), [PropertyArg::Predicates(preds)]
        if fact.kind() == Some(PropertyKind::ValidNum)
            && preds.iter().all(|pred| scalar_expr(&pred.lhs) && scalar_expr(&pred.rhs)))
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
        && scalar_expr(count)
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

fn scalar_expr(expr: &ContractExpr<'_>) -> bool {
    match expr {
        ContractExpr::Place(place) => place.local_base().is_some() && place.projections.is_empty(),
        ContractExpr::Const(_) => true,
        ContractExpr::Unary { expr, .. } => scalar_expr(expr),
        _ => false,
    }
}

fn scalar_value(ty: Ty<'_>) -> bool {
    ty.is_integral()
        || ty.is_bool()
        || matches!(ty.kind(), TyKind::Tuple(fields) if fields.iter().all(scalar_value))
}

/// Track direct writes only. No storage in the footprint may be addressed,
/// even outside the loop, because the VM must replace every observable value.
fn footprint<'tcx>(
    tcx: TyCtxt<'tcx>,
    body: &Body<'tcx>,
    blocks: &FxHashSet<usize>,
    memory: bool,
) -> Option<(Vec<Local>, Vec<Local>)> {
    footprint_with_reads(
        tcx,
        body,
        blocks,
        memory,
        &FxHashSet::default(),
        &FxHashSet::default(),
    )
}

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
    struct BindingWrite<'a> {
        buffers: &'a [Local],
        found: bool,
    }

    impl<'tcx> Visitor<'tcx> for BindingWrite<'_> {
        fn visit_place(&mut self, place: &Place<'tcx>, context: PlaceContext, _: Location) {
            self.found |= place
                .as_local()
                .is_some_and(|local| self.buffers.contains(&local))
                && (context.is_mutating_use() || context.may_observe_address());
        }
    }

    if buffers.is_empty() {
        return true;
    }
    let mut visitor = BindingWrite {
        buffers,
        found: false,
    };
    for (block, data) in body.basic_blocks.iter_enumerated() {
        visitor.visit_basic_block_data(block, data);
    }
    !visitor.found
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

/// Accept a call only when its entire MIR returns the metadata of its slice argument.
fn returns_slice_metadata(tcx: TyCtxt<'_>, callee: DefId) -> bool {
    if !tcx.is_mir_available(callee) {
        return false;
    }
    let body = tcx.optimized_mir(callee);
    if body.arg_count != 1 || body.return_ty() != tcx.types.usize || body.basic_blocks.len() != 1 {
        return false;
    }
    let Some(arg) = body.args_iter().next() else {
        return false;
    };
    let TyKind::Ref(_, ty, _) = body.local_decls[arg].ty.kind() else {
        return false;
    };
    if !matches!(ty.kind(), TyKind::Slice(_)) {
        return false;
    }
    let block = &body.basic_blocks[START_BLOCK];
    let [statement] = block.statements.as_slice() else {
        return false;
    };
    let StatementKind::Assign(assign) = &statement.kind else {
        return false;
    };
    !block.is_cleanup
        && matches!(block.rapx_terminator().kind, TerminatorKind::Return)
        && assign.0.as_local() == Some(RETURN_PLACE)
        && matches!(&assign.1, Rvalue::UnaryOp(UnOp::PtrMetadata, source)
            if source.place().and_then(|place| place.as_local()) == Some(arg))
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
