//! Source-selected postconditions and the MIR edges that complete a loop.

use crate::{
    compat::MirTerminatorExt,
    def_ids::lang_api::{self, LangItem},
    vm::LoopResult,
};
use rustc_middle::{
    mir::{
        AggregateKind, Body, Local, Location, StatementKind, TerminatorKind,
        visit::{PlaceContext, Visitor},
    },
    ty::{Ty, TyKind},
};
use rustc_span::Span;

use super::{
    BasicBlock, FxHashMap, FxHashSet, LoopAnnotation, LoopAnnotationKind, LoopRegion, Operand,
    PathGraph, Property, Rvalue, block_outside_except, has_single_entry, loop_result_slot,
};

pub(super) fn per_exit(clauses: &[LoopAnnotation<'_>]) -> bool {
    clauses
        .iter()
        .any(|clause| clause.name == LoopAnnotationKind::EnsuresExits)
}

pub(super) struct ExitContracts {
    pub(super) blocks: FxHashSet<usize>,
    pub(super) exits: FxHashMap<(usize, usize), ExitContract>,
    pub(super) omitted: FxHashSet<Location>,
}

pub(super) struct ExitContract {
    clause_indices: Vec<usize>,
    pub(super) result: Option<LoopResult>,
}

impl ExitContract {
    pub(super) fn facts<'a, 'tcx>(
        &'a self,
        clauses: &'a [LoopAnnotation<'tcx>],
    ) -> impl Iterator<Item = &'a Property<'tcx>> {
        self.clause_indices
            .iter()
            .flat_map(|&index| &clauses[index].properties)
    }
}

impl ExitContracts {
    pub(super) fn new(
        graph: &PathGraph<'_>,
        region: &LoopRegion,
        span: Span,
        clauses: &[LoopAnnotation<'_>],
    ) -> Option<Self> {
        let body = graph.cfg.body();
        let header = BasicBlock::from_usize(region.header);
        let marked: Vec<_> = clauses
            .iter()
            .enumerate()
            .filter_map(|(index, clause)| Some((index, clause.break_span?)))
            .collect();
        let slot = loop_result_slot(body, header, span).or_else(|| {
            let dominators = body.basic_blocks.dominators();
            let live: FxHashSet<_> = body
                .basic_blocks
                .iter_enumerated()
                .filter(|(bb, _)| {
                    *bb != header
                        && dominators.is_reachable(*bb)
                        && dominators.dominates(*bb, header)
                })
                .flat_map(|(_, data)| &data.statements)
                .filter_map(|stmt| match stmt.kind {
                    StatementKind::StorageLive(local) => Some(local),
                    _ => None,
                })
                .collect();
            let candidates: FxHashSet<_> = body
                .basic_blocks
                .iter()
                .flat_map(|data| &data.statements)
                .filter_map(|stmt| {
                    let StatementKind::Assign(assign) = &stmt.kind else {
                        return None;
                    };
                    let local = assign.0.as_local()?;
                    (live.contains(&local)
                        && !body.local_decls[local].ty.is_unit()
                        && marked
                            .iter()
                            .any(|(_, span)| matches_span(*span, stmt.source_info.span)))
                    .then_some(local)
                })
                .collect();
            (candidates.len() == 1).then(|| *candidates.iter().next().unwrap())
        })?;
        let unit = body.local_decls[slot].ty.is_unit();
        let writes_result = |statement: &rustc_middle::mir::Statement<'_>| {
            matches_span(span, statement.source_info.span)
                && matches!(&statement.kind, StatementKind::Assign(assign) if assign.0.as_local() == Some(slot))
        };
        let mut blocks = FxHashSet::default();
        let mut destinations = FxHashSet::default();
        let mut visited = FxHashSet::default();
        let mut pending = vec![(region.header, None)];
        while let Some((block, mut write)) = pending.pop() {
            if !visited.insert((block, write)) {
                continue;
            }
            let bb = BasicBlock::from_usize(block);
            let data = &body.basic_blocks[bb];
            if data.is_cleanup {
                return None;
            }
            if matches!(data.rapx_terminator().kind, TerminatorKind::Unreachable) {
                continue;
            }
            if block_outside_except(data, span, writes_result)? {
                if region.blocks.contains(&block)
                    || (!unit && data.statements.iter().any(&writes_result))
                {
                    return None;
                }
                destinations.insert((write?, block));
                continue;
            }
            blocks.insert(block);
            if let Some(index) = data.statements.iter().rposition(&writes_result) {
                write = Some(Location {
                    block: bb,
                    statement_index: index,
                });
            }
            // Replaying the result in the exit state must observe the same
            // operands as the original assignment before the jump.
            if !unit && let Some(result) = write {
                let start = if result.block == bb {
                    result.statement_index + 1
                } else {
                    0
                };
                if data.statements[start..]
                    .iter()
                    .any(|stmt| !storage_marker(&stmt.kind))
                    || !matches!(data.rapx_terminator().kind, TerminatorKind::Goto { .. })
                {
                    return None;
                }
            }
            let next = &graph.cfg_block(block).next;
            if next.is_empty() {
                return None;
            }
            pending.extend(
                next.iter()
                    .map(|&next| (next, if next == region.header { None } else { write })),
            );
        }
        if destinations.is_empty() || !has_single_entry(graph, region.header, &blocks) {
            return None;
        }
        let default: Vec<_> = clauses
            .iter()
            .enumerate()
            .filter_map(|(index, clause)| {
                (clause.name == LoopAnnotationKind::Ensures).then_some(index)
            })
            .collect();
        let mut matched = FxHashSet::default();
        let mut writes = FxHashMap::default();
        let mut exits = FxHashMap::default();
        for (write, destination) in destinations {
            if write.block == header
                || writes
                    .insert(write.block, write)
                    .is_some_and(|old| old != write)
            {
                return None;
            }
            let stmt = &body.basic_blocks[write.block].statements[write.statement_index];
            let mut clause_indices = Vec::new();
            for &(index, span) in &marked {
                if matches_span(span, stmt.source_info.span) {
                    matched.insert(index);
                    clause_indices.push(index);
                }
            }
            if clause_indices.is_empty() {
                clause_indices.clone_from(&default);
            }
            let result = if unit {
                None
            } else {
                Some(result_recipe(graph, write, slot)?)
            };
            exits.insert(
                (write.block.as_usize(), destination),
                ExitContract {
                    clause_indices,
                    result,
                },
            );
        }
        if matched.len() != marked.len() {
            return None;
        }
        let mut omitted = ignored_range_control(graph, header).unwrap_or_default();
        if !unit {
            let result_writes: FxHashSet<_> = writes.into_values().collect();
            let locals = [slot].into_iter().collect();
            let mut uses = OpaqueLocals {
                locals: &locals,
                observed: false,
            };
            for (block, data) in body.basic_blocks.iter_enumerated() {
                let inside = blocks.contains(&block.as_usize());
                for (statement_index, stmt) in data.statements.iter().enumerate() {
                    let location = Location {
                        block,
                        statement_index,
                    };
                    if result_writes.contains(&location)
                        || matches!(stmt.kind, StatementKind::StorageLive(local) | StatementKind::StorageDead(local) if local == slot)
                    {
                        omitted.insert(location);
                    } else if inside && !omitted.contains(&location) {
                        uses.visit_statement(stmt, location);
                    }
                }
                if inside {
                    uses.visit_terminator(
                        data.rapx_terminator(),
                        Location {
                            block,
                            statement_index: data.statements.len(),
                        },
                    );
                }
            }
            if uses.observed {
                return None;
            }
        }
        Some(Self {
            blocks,
            exits,
            omitted,
        })
    }

    pub(super) fn for_path(&self, path: &[usize]) -> Option<&ExitContract> {
        let (&destination, prefix) = path.split_last()?;
        prefix
            .iter()
            .rev()
            .find_map(|&block| self.exits.get(&(block, destination)))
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

/// A discarded item from a standard integer range cannot affect user state.
/// Prove the loop for either outcome of next, without assuming a trip count.
fn ignored_range_control<'tcx>(
    graph: &PathGraph<'tcx>,
    header: BasicBlock,
) -> Option<FxHashSet<Location>> {
    let body = graph.cfg.body();
    let tcx = graph.tcx();
    let is_range = |ty: Ty<'tcx>| {
        matches!(ty.peel_refs().kind(),
        TyKind::Adt(def, args) if lang_api::matches(tcx, def.did(), LangItem::Range)
            && args.type_at(0) == tcx.types.usize)
    };
    let next = body.basic_blocks[header].rapx_terminator();
    let TerminatorKind::Call {
        func,
        args,
        destination,
        target: Some(dispatch),
        ..
    } = &next.kind
    else {
        return None;
    };
    let [receiver] = &args[..] else { return None };
    if !lang_api::matches(tcx, func.const_fn_def()?.0, LangItem::IteratorNext)
        || !is_range(receiver.node.ty(&body.local_decls, tcx))
    {
        return None;
    }
    let span = next.source_info.span;
    let iterator_span = |other: Span| span.lo() == other.lo() && span.hi() == other.hi();
    let output = destination.as_local()?;
    let mut opaque = FxHashSet::default();
    opaque.insert(output);
    let mut skipped = FxHashSet::default();
    skipped.insert(Location {
        block: header,
        statement_index: body.basic_blocks[header].statements.len(),
    });
    let mut borrowed = Vec::new();
    let mut into_iter = false;
    let mut discriminator = None;
    for (bb, data) in body.basic_blocks.iter_enumerated() {
        let term = data.rapx_terminator();
        if iterator_span(term.source_info.span)
            && let TerminatorKind::Call {
                func,
                args,
                destination,
                ..
            } = &term.kind
            && func
                .const_fn_def()
                .is_some_and(|(id, _)| lang_api::matches(tcx, id, LangItem::IntoIterIntoIter))
            && let [range] = &args[..]
            && is_range(range.node.ty(&body.local_decls, tcx))
        {
            if std::mem::replace(&mut into_iter, true) {
                return None;
            }
            opaque.insert(destination.as_local()?);
            skipped.insert(Location {
                block: bb,
                statement_index: data.statements.len(),
            });
        }
        for (index, statement) in data.statements.iter().enumerate() {
            if !iterator_span(statement.source_info.span) {
                continue;
            }
            let StatementKind::Assign(assign) = &statement.kind else {
                continue;
            };
            let Some(dest) = assign.0.as_local() else {
                continue;
            };
            match &assign.1 {
                Rvalue::Use(..) | Rvalue::Aggregate(..)
                    if is_range(body.local_decls[dest].ty)
                        && !body.local_decls[dest].ty.is_ref() => {}
                Rvalue::Ref(_, _, place) if is_range(body.local_decls[dest].ty) => {
                    borrowed.push(place.local);
                }
                Rvalue::Discriminant(place)
                    if bb == *dispatch && place.as_local() == Some(output) =>
                {
                    discriminator = Some(dest);
                }
                _ => continue,
            }
            opaque.insert(dest);
            skipped.insert(Location {
                block: bb,
                statement_index: index,
            });
        }
    }
    let dispatch_data = &body.basic_blocks[*dispatch];
    let TerminatorKind::SwitchInt { discr, .. } = &dispatch_data.rapx_terminator().kind else {
        return None;
    };
    if !into_iter
        || !borrowed.iter().all(|local| opaque.contains(local))
        || !opaque.contains(&receiver.node.place()?.as_local()?)
        || Some(discr.place()?.as_local()?) != discriminator
    {
        return None;
    }
    skipped.insert(Location {
        block: *dispatch,
        statement_index: dispatch_data.statements.len(),
    });
    let mut uses = OpaqueLocals {
        locals: &opaque,
        observed: false,
    };
    for (bb, data) in body.basic_blocks.iter_enumerated() {
        for (index, statement) in data.statements.iter().enumerate() {
            let loc = Location {
                block: bb,
                statement_index: index,
            };
            if matches!(statement.kind, StatementKind::StorageLive(local) | StatementKind::StorageDead(local)
                if opaque.contains(&local))
            {
                skipped.insert(loc);
            } else if !skipped.contains(&loc) {
                uses.visit_statement(statement, loc);
            }
        }
        let loc = Location {
            block: bb,
            statement_index: data.statements.len(),
        };
        if !skipped.contains(&loc) {
            uses.visit_terminator(data.rapx_terminator(), loc);
        }
    }
    (!uses.observed).then_some(skipped)
}

struct OpaqueLocals<'a> {
    locals: &'a FxHashSet<Local>,
    observed: bool,
}

impl<'tcx> Visitor<'tcx> for OpaqueLocals<'_> {
    fn visit_local(&mut self, local: Local, _: PlaceContext, _: Location) {
        self.observed |= self.locals.contains(&local);
    }
}

fn matches_span(outer: Span, inner: Span) -> bool {
    let inner = inner.source_callsite();
    !inner.is_dummy() && outer.contains(inner)
}
