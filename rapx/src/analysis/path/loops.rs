//! Single-entry MIR loops, iteration prefixes and normal exit edges.
use super::graph::PathGraph;
use crate::compat::{FxHashMap, FxHashSet, MirTerminatorExt as _};
use rustc_middle::mir::{
    BasicBlock, Body, Local, Operand, Rvalue, Statement, StatementKind, TerminatorKind,
};
use rustc_span::Span;

/// Backedges into a dominator identify natural loops, including nested ones.
/// Multiple latches can lead to the same header.
pub(crate) fn natural_headers(body: &Body<'_>) -> FxHashSet<BasicBlock> {
    let dom = body.basic_blocks.dominators();
    let mut headers = FxHashSet::default();
    for (bb, data) in body.basic_blocks.iter_enumerated() {
        if data.is_cleanup || !dom.is_reachable(bb) {
            continue;
        }
        for target in data.rapx_terminator().successors() {
            if dom.dominates(target, bb) {
                headers.insert(target);
            }
        }
    }
    headers
}

pub(crate) struct LoopRegion {
    pub(crate) blocks: FxHashSet<usize>,
    pub(crate) header: usize,
}

impl LoopRegion {
    pub(crate) fn new(graph: &PathGraph<'_>, header: BasicBlock) -> Option<Self> {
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
    pub(crate) fn direct_exits(
        &self,
        graph: &PathGraph<'_>,
    ) -> Option<(FxHashSet<usize>, FxHashSet<usize>)> {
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
    pub(crate) fn normal_exits(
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
    pub(crate) fn unit_return_exit(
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
    pub(crate) fn iteration_prefix(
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

pub(crate) fn has_single_entry(
    graph: &PathGraph<'_>,
    header: usize,
    blocks: &FxHashSet<usize>,
) -> bool {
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
pub(crate) fn loop_result_slot(body: &Body<'_>, header: BasicBlock, span: Span) -> Option<Local> {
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

pub(crate) fn writes_loop_result(statement: &Statement<'_>, result: Local, span: Span) -> bool {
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

pub(crate) fn block_outside_except(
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
