//! Recover the MIR that produces a value at an annotated loop exit.

use rustc_middle::mir::{
    AggregateKind, Body, Location, TerminatorKind,
    visit::{PlaceContext, Visitor},
};
use rustc_span::Span;

use crate::{
    compat::MirTerminatorExt as _,
    def_ids::lang_api::{self, LangItem},
};

use super::{
    BasicBlock, FxHashMap, FxHashSet, Local, LoopAnnotation, LoopRegion, LoopResult, Operand,
    PathGraph, Rvalue, StatementKind, block_outside_except, has_single_entry,
};

pub(super) struct ValuedExits {
    pub(super) blocks: FxHashSet<usize>,
    pub(super) continuation: usize,
    pub(super) omitted: FxHashSet<Location>,
    writes: FxHashMap<usize, (Span, LoopResult)>,
}

impl ValuedExits {
    pub(super) fn recognize(
        graph: &PathGraph<'_>,
        header: BasicBlock,
        clauses: &[LoopAnnotation<'_>],
    ) -> Option<Self> {
        let span = clauses.first()?.site.loop_span?;
        let region = LoopRegion::new(graph, header)?;
        let body = graph.cfg.body();
        let marks: Vec<_> = clauses
            .iter()
            .filter_map(|clause| clause.site.break_span)
            .collect();
        if marks.is_empty() {
            return None;
        }

        // The result slot lives before the loop and is written by its breaks.
        let dominators = body.basic_blocks.dominators();
        let live: FxHashSet<_> = body
            .basic_blocks
            .iter_enumerated()
            .filter(|(block, _)| *block != header && dominators.dominates(*block, header))
            .flat_map(|(_, data)| &data.statements)
            .filter_map(|stmt| match stmt.kind {
                StatementKind::StorageLive(local) => Some(local),
                _ => None,
            })
            .collect();
        let mut slots = FxHashSet::default();
        for data in body.basic_blocks.iter() {
            for statement in &data.statements {
                if let StatementKind::Assign(assign) = &statement.kind
                    && let Some(local) = assign.0.as_local()
                    && live.contains(&local)
                    && !body.local_decls[local].ty.is_unit()
                    && marks
                        .iter()
                        .any(|mark| matches_span(*mark, statement.source_info.span))
                {
                    slots.insert(local);
                }
            }
        }
        if slots.len() != 1 {
            return None;
        }
        let slot = *slots.iter().next()?;
        let writes_result = |statement: &rustc_middle::mir::Statement<'_>| {
            matches_span(span, statement.source_info.span)
                && matches!(&statement.kind, StatementKind::Assign(assign) if assign.0.as_local() == Some(slot))
        };

        let mut blocks = FxHashSet::default();
        let mut seen = FxHashSet::default();
        let mut exits = FxHashSet::default();
        let mut pending = vec![(header.as_usize(), None::<Location>)];
        while let Some((index, mut result)) = pending.pop() {
            if !seen.insert((index, result)) {
                continue;
            }
            let block = BasicBlock::from_usize(index);
            let data = &body.basic_blocks[block];
            let terminator = data.rapx_terminator();
            if data.is_cleanup {
                return None;
            }
            if matches!(terminator.kind, TerminatorKind::Unreachable) {
                continue;
            }
            let write = data.statements.iter().rposition(writes_result);
            if block_outside_except(data, span, writes_result)? {
                if region.blocks.contains(&index) || write.is_some() {
                    return None;
                }
                exits.insert((result?, index));
                continue;
            }
            blocks.insert(index);
            if let Some(statement_index) = write {
                if result.is_some() || block == header {
                    return None;
                }
                result = Some(Location {
                    block,
                    statement_index,
                });
            }
            // Recipe inputs must have the same values at the write and exit.
            if let Some(result) = result {
                let tail = if result.block == block {
                    result.statement_index + 1
                } else {
                    0
                };
                if data.statements[tail..]
                    .iter()
                    .any(|s| !storage_marker(&s.kind))
                    || !matches!(terminator.kind, TerminatorKind::Goto { .. })
                {
                    return None;
                }
            }
            let next = &graph.cfg_block(index).next;
            if next.is_empty() {
                return None;
            }
            for &successor in next {
                if result.is_some() && successor == header.as_usize() {
                    return None;
                }
                pending.push((successor, result));
            }
        }
        if !has_single_entry(graph, header.as_usize(), &blocks) {
            return None;
        }

        let (_, continuation) = *exits.iter().next()?;
        let mut writes = FxHashMap::default();
        let mut omitted = FxHashSet::default();
        for (write, destination) in exits {
            if continuation != destination {
                return None;
            }
            let source = body.basic_blocks[write.block].statements[write.statement_index]
                .source_info
                .span
                .source_callsite();
            let recipe = result_recipe(graph, write, slot)?;
            omitted.extend(&recipe.statements);
            if writes
                .insert(write.block.as_usize(), (source, recipe))
                .is_some()
            {
                return None;
            }
        }
        // The slot is an output only. No replay may observe it while proving
        // the loop, including on another iteration.
        let mut access = ResultAccess { slot, used: false };
        for (block, data) in body.basic_blocks.iter_enumerated() {
            let inside = blocks.contains(&block.as_usize());
            for (statement_index, stmt) in data.statements.iter().enumerate() {
                let at = Location {
                    block,
                    statement_index,
                };
                if matches!(stmt.kind, StatementKind::StorageLive(local) | StatementKind::StorageDead(local) if local == slot)
                {
                    omitted.insert(at);
                } else if inside && !omitted.contains(&at) {
                    access.visit_statement(stmt, at);
                }
            }
            if inside {
                access.visit_terminator(
                    data.rapx_terminator(),
                    Location {
                        block,
                        statement_index: data.statements.len(),
                    },
                );
            }
        }
        (!access.used).then_some(Self {
            blocks,
            continuation,
            omitted,
            writes,
        })
    }

    pub(super) fn write_on_path(&self, path: &[usize]) -> Option<(Span, &LoopResult)> {
        let (&last, prefix) = path.split_last()?;
        if last != self.continuation {
            return None;
        }
        prefix
            .iter()
            .rev()
            .find_map(|block| self.writes.get(block).map(|(span, recipe)| (*span, recipe)))
    }
}

struct ResultAccess {
    slot: Local,
    used: bool,
}

impl<'tcx> Visitor<'tcx> for ResultAccess {
    fn visit_local(&mut self, local: Local, _: PlaceContext, _: Location) {
        self.used |= local == self.slot;
    }
}

fn storage_marker(kind: &StatementKind<'_>) -> bool {
    matches!(
        kind,
        StatementKind::StorageLive(_) | StatementKind::StorageDead(_) | StatementKind::Nop
    )
}

fn result_recipe(graph: &PathGraph<'_>, write: Location, slot: Local) -> Option<LoopResult> {
    let body = graph.cfg.body();
    let statements = &body.basic_blocks[write.block].statements;
    let result = &statements[write.statement_index];
    let StatementKind::Assign(assign) = &result.kind else {
        return None;
    };
    let ty = body.local_decls[slot].ty;
    let mut needed = FxHashSet::default();
    match &assign.1 {
        Rvalue::Use(operand, ..) if ty.is_integral() || ty.is_bool() => {
            collect_scalar_input(body, operand, &mut needed)?;
        }
        Rvalue::Aggregate(kind, operands)
            if matches!(&**kind, AggregateKind::Adt(id, ..)
                if lang_api::matches(graph.tcx(), *id, LangItem::Option)) =>
        {
            for operand in operands.iter() {
                collect_scalar_input(body, operand, &mut needed)?;
            }
        }
        _ => return None,
    }
    let span = result.source_info.span;
    let mut recipe = vec![write];
    let temporaries: FxHashSet<_> = statements[..write.statement_index]
        .iter()
        .filter_map(|stmt| {
            if matches_span(span, stmt.source_info.span)
                && let StatementKind::StorageLive(local) = stmt.kind
            {
                Some(local)
            } else {
                None
            }
        })
        .collect();
    for (statement_index, stmt) in statements[..write.statement_index].iter().enumerate().rev() {
        if matches_span(span, stmt.source_info.span)
            && let StatementKind::Assign(assign) = &stmt.kind
            && let Some(local) = assign.0.as_local()
            && temporaries.contains(&local)
            && needed.remove(&local)
        {
            let Rvalue::Use(source, ..) = &assign.1 else {
                return None;
            };
            collect_scalar_input(body, source, &mut needed)?;
            recipe.push(Location {
                block: write.block,
                statement_index,
            });
        }
    }
    if needed.contains(&slot) || needed.iter().any(|local| temporaries.contains(local)) {
        return None;
    }
    let first = recipe.last()?.statement_index;
    if statements[first..write.statement_index]
        .iter()
        .enumerate()
        .any(|(offset, stmt)| {
            !storage_marker(&stmt.kind)
                && !recipe
                    .iter()
                    .any(|loc| loc.statement_index == first + offset)
        })
    {
        return None;
    }
    recipe.reverse();
    let mut inputs: Vec<_> = needed.into_iter().collect();
    inputs.sort();
    Some(LoopResult {
        statements: recipe,
        inputs,
    })
}

fn collect_scalar_input<'tcx>(
    body: &Body<'tcx>,
    operand: &Operand<'tcx>,
    needed: &mut FxHashSet<Local>,
) -> Option<()> {
    match operand {
        Operand::Constant(value)
            if value.const_.ty().is_integral() || value.const_.ty().is_bool() =>
        {
            Some(())
        }
        Operand::Move(place) | Operand::Copy(place) => {
            let local = place.as_local()?;
            let ty = body.local_decls[local].ty;
            (ty.is_integral() || ty.is_bool()).then(|| {
                needed.insert(local);
            })
        }
        _ => None,
    }
}

fn matches_span(outer: Span, inner: Span) -> bool {
    let inner = inner.source_callsite();
    !inner.is_dummy() && outer.contains(inner)
}
