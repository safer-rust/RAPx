//! Admit an arbitrary iteration for bounds checks on stable shared slices.

use rustc_middle::{
    mir::{
        BasicBlock, Body, BorrowKind, CastKind, Local, Location, Operand, Place, ProjectionElem,
        Rvalue, Statement, StatementKind, TerminatorKind,
        visit::{PlaceContext, Visitor},
    },
    ty::{Mutability, TyKind},
};

use crate::{
    analysis::path::graph::PathGraph,
    compat::{FxHashMap, FxHashSet, MirTerminatorExt as _},
    verify::checkpoint::{Checkpoint, CheckpointKind},
};

use super::{
    LoopRegion,
    proof::scalar::{private_operand, private_rvalue, scalar_storage_is_private},
    scalar_place, scalar_value, stable_buffer_bindings,
};

/// Replay the true incoming path to retain stable values such as the slice's
/// length. Havoc all loop-written scalars before assuming its proved invariant.
pub(super) fn checkpoint_writes<'tcx>(
    graph: &PathGraph<'tcx>,
    region: &LoopRegion,
    prefix: &FxHashMap<usize, FxHashSet<usize>>,
    operation: &Checkpoint<'tcx>,
    range_item: Option<Local>,
) -> Option<Vec<Local>> {
    let body = graph.cfg.body();
    let [slice, index] = operation.args.as_slice() else {
        return None;
    };
    let endpoint = &body.basic_blocks[operation.block];
    let statements = endpoint.statements.get(..operation.stmt_index)?;
    if operation.kind != CheckpointKind::UnsafeCall
        || !(stable_shared_slice_argument(body, statements, slice).is_some()
            || range_item.is_some() && array_to_slice(body, statements, slice))
        || index.ty(&body.local_decls, graph.tcx()) != graph.tcx().types.usize
        || !private_operand(body, index)
    {
        return None;
    }
    for &block in prefix.keys() {
        let block = BasicBlock::from_usize(block);
        let data = &body.basic_blocks[block];
        let at_checkpoint = block == operation.block;
        let statements = if at_checkpoint {
            statements
        } else {
            &data.statements
        };
        for (statement_index, statement) in statements.iter().enumerate() {
            match &statement.kind {
                StatementKind::Assign(assign) if assign.0.as_local().is_some() => {
                    // The call to next overwrites the option on every visit.
                    if let Some(item) = range_item
                        && block.as_usize() != region.header
                        && match &assign.1 {
                            Rvalue::Discriminant(place) => place.as_local() == Some(item),
                            Rvalue::Use(op, ..) => op.place().is_some_and(|p| {
                                p.local == item
                                    && matches!(
                                        p.projection.as_ref(),
                                        [ProjectionElem::Downcast(..), ProjectionElem::Field(..)]
                                    )
                            }),
                            _ => false,
                        }
                    {
                        continue;
                    }
                    if scalar_place(body, &assign.0)
                        && !private_rvalue(
                            body,
                            &assign.1,
                            Location {
                                block,
                                statement_index,
                            },
                        )
                    {
                        return None;
                    }
                }
                StatementKind::StorageLive(_)
                | StatementKind::StorageDead(_)
                | StatementKind::Nop => {}
                _ => return None,
            }
        }
        if !at_checkpoint {
            match &data.rapx_terminator().kind {
                TerminatorKind::Call { .. }
                    if range_item.is_some() && block.as_usize() == region.header => {}
                TerminatorKind::Goto { .. } => {}
                TerminatorKind::SwitchInt { discr, .. }
                | TerminatorKind::Assert { cond: discr, .. }
                    if private_operand(body, discr) => {}
                _ => return None,
            }
        }
    }

    loop_scalar_writes(graph, region)
}

fn local_source<'a, 'tcx>(
    statements: &'a [Statement<'tcx>],
    local: Local,
) -> Option<&'a Rvalue<'tcx>> {
    statements
        .iter()
        .rev()
        .find_map(|statement| match &statement.kind {
            StatementKind::Assign(assign) if assign.0.as_local() == Some(local) => Some(&assign.1),
            _ => None,
        })
}

// An unsizing coercion takes its length from the array type, independent
// of the array's contents. This only justifies replaying a bounds check.
fn array_to_slice<'tcx>(
    body: &Body<'tcx>,
    statements: &[Statement<'tcx>],
    operand: &Operand<'tcx>,
) -> bool {
    let Some(local) = operand.place().and_then(|p| p.as_local()) else {
        return false;
    };
    let Some(Rvalue::Cast(CastKind::PointerCoercion(..), source, _)) =
        local_source(statements, local)
    else {
        return false;
    };
    let Some(array) = source.place().and_then(|p| p.as_local()) else {
        return false;
    };
    matches!(body.local_decls[array].ty.kind(), TyKind::Ref(_, ty, Mutability::Not)
        if matches!(ty.kind(), TyKind::Array(..)))
}

pub(super) fn stable_shared_slice_argument<'tcx>(
    body: &Body<'tcx>,
    statements: &[Statement<'tcx>],
    operand: &Operand<'tcx>,
) -> Option<Local> {
    let local = operand.place()?.as_local()?;
    let source = local_source(statements, local);
    let argument = match source {
        None => local,
        Some(Rvalue::Ref(_, BorrowKind::Shared, place))
            if matches!(place.projection.as_ref(), [ProjectionElem::Deref]) =>
        {
            place.local
        }
        Some(Rvalue::Use(operand, ..)) => operand.place()?.as_local()?,
        _ => return None,
    };
    is_stable_shared_slice_argument(body, argument).then_some(argument)
}

pub(super) fn is_stable_shared_slice_argument(body: &Body<'_>, local: Local) -> bool {
    (1..=body.arg_count).contains(&local.as_usize())
        && matches!(body.local_decls[local].ty.kind(), TyKind::Ref(_, ty, Mutability::Not) if matches!(ty.kind(), TyKind::Slice(_)))
        && stable_buffer_bindings(body, &[local])
}

pub(super) fn loop_scalar_writes(graph: &PathGraph<'_>, region: &LoopRegion) -> Option<Vec<Local>> {
    let body = graph.cfg.body();
    if !scalar_storage_is_private(body) {
        return None;
    }
    let mut writes = Writes::default();
    for &block in &region.blocks {
        let block = BasicBlock::from_usize(block);
        let data = &body.basic_blocks[block];
        if matches!(
            &data.rapx_terminator().kind,
            TerminatorKind::InlineAsm { .. }
        ) {
            return None;
        }
        writes.visit_basic_block_data(block, data);
    }
    let mut havoc: Vec<_> = writes
        .locals
        .into_iter()
        .filter(|&local| scalar_value(body.local_decls[local].ty))
        .collect();
    havoc.sort();
    Some(havoc)
}

#[derive(Default)]
struct Writes {
    locals: FxHashSet<Local>,
}

impl<'tcx> Visitor<'tcx> for Writes {
    fn visit_place(&mut self, place: &Place<'tcx>, context: PlaceContext, _: Location) {
        if context.is_mutating_use() {
            self.locals.insert(place.local);
        }
    }
}
