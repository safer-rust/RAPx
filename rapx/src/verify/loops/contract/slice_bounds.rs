//! Admit an arbitrary iteration for bounds checks on stable shared slices.

use rustc_middle::{
    mir::{
        BasicBlock, BorrowKind, Local, Location, Place, ProjectionElem, Rvalue, StatementKind,
        TerminatorKind,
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
) -> Option<Vec<Local>> {
    let body = graph.cfg.body();
    let [slice, index] = operation.args.as_slice() else {
        return None;
    };
    let endpoint = &body.basic_blocks[operation.block];
    let slice = slice.place()?.as_local()?;
    let statements = endpoint.statements.get(..operation.stmt_index)?;
    let source = statements
        .iter()
        .rev()
        .find_map(|statement| match &statement.kind {
            StatementKind::Assign(assign) if assign.0.as_local() == Some(slice) => Some(&assign.1),
            _ => None,
        });
    let argument = match source {
        None => slice,
        Some(Rvalue::Ref(_, BorrowKind::Shared, place))
            if matches!(place.projection.as_ref(), [ProjectionElem::Deref]) =>
        {
            place.local
        }
        Some(Rvalue::Use(operand, ..)) => operand.place()?.as_local()?,
        _ => return None,
    };
    if operation.kind != CheckpointKind::UnsafeCall
        || !(1..=body.arg_count).contains(&argument.as_usize())
        || !matches!(body.local_decls[argument].ty.kind(), TyKind::Ref(_, ty, Mutability::Not) if matches!(ty.kind(), TyKind::Slice(_)))
        || index.ty(&body.local_decls, graph.tcx()) != graph.tcx().types.usize
        || !private_operand(body, index)
        || !stable_buffer_bindings(body, &[argument])
        || !scalar_storage_is_private(body)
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
