//! Project a loop proof onto scalars whose storage the function never exposes.
//!
//! Opaque calls and memory reads may produce any value of the destination type.
//! This projection proves numeric obligations only. It cannot justify discarding
//! the effects of a loop when replaying a continuation.

use rustc_hir::def_id::DefId;
use rustc_middle::mir::{
    BasicBlock, Body, BorrowKind, Location, Operand, ProjectionElem, Rvalue, StatementKind,
    TerminatorKind, visit::Visitor,
};
use rustc_middle::ty::{Mutability, TyCtxt, TyKind};

use crate::{
    analysis::{
        dataflow::call_summary::{CallEffect, effects::lookup_effect},
        dataflow::mir_effects::scalar_call_uses_only_local_storage,
        path::graph::PathGraph,
    },
    compat::MirTerminatorExt as _,
    vm::{LoopContractStep, RelevantItem},
};

use super::super::{returns_slice_metadata, scalar_place, scalar_value, stable_buffer_bindings};

pub(super) fn items<'tcx>(
    graph: &PathGraph<'tcx>,
    path: &[usize],
    head: Option<&LoopContractStep<'tcx>>,
) -> Option<Vec<RelevantItem<'tcx>>> {
    replay(
        graph.tcx(),
        graph.def_id(),
        graph.cfg.body(),
        path,
        head,
        None,
    )
}

pub(in crate::verify) fn replay<'tcx>(
    tcx: TyCtxt<'tcx>,
    def_id: DefId,
    body: &Body<'tcx>,
    path: &[usize],
    head: Option<&LoopContractStep<'tcx>>,
    checkpoint: Option<usize>,
) -> Option<Vec<RelevantItem<'tcx>>> {
    // A call may write through any pointer it can reach. Reject even borrows
    // outside this path because some other iteration could have exposed them.
    if !scalar_storage_is_private(body) {
        return None;
    }

    let mut items: Vec<_> = head
        .cloned()
        .map(RelevantItem::LoopContract)
        .into_iter()
        .collect();
    for (position, &index) in path.iter().enumerate() {
        let block = BasicBlock::from_usize(index);
        let next = path.get(position + 1).copied().map(BasicBlock::from_usize);
        let data = &body.basic_blocks[block];
        if data.is_cleanup {
            return None;
        }
        let end = if next.is_some() {
            data.statements.len()
        } else if let Some(stop) = checkpoint {
            stop
        } else {
            break;
        };
        for (stmt_index, stmt) in data.statements.get(..end)?.iter().enumerate() {
            match &stmt.kind {
                StatementKind::Assign(assign) => {
                    let (dest, value) = &**assign;
                    if !scalar_place(body, dest) {
                        if scalar_value(body.local_decls[dest.local].ty) {
                            return None;
                        }
                        continue;
                    }
                    if !private_rvalue(
                        body,
                        value,
                        Location {
                            block,
                            statement_index: stmt_index,
                        },
                    ) {
                        items.push(RelevantItem::LoopScalarLoad {
                            dest: dest.as_local()?,
                        });
                        continue;
                    }
                }
                StatementKind::StorageLive(local) | StatementKind::StorageDead(local) => {
                    if !scalar_value(body.local_decls[*local].ty) {
                        continue;
                    }
                }
                StatementKind::Nop => continue,
                _ => return None,
            }
            items.push(RelevantItem::Statement {
                def_id,
                block,
                global_block: Some(index),
                stmt_index,
            });
        }
        let Some(next) = next else { break };
        match &data.rapx_terminator().kind {
            TerminatorKind::Goto { .. } => continue,
            TerminatorKind::SwitchInt { discr, .. }
            | TerminatorKind::Assert { cond: discr, .. }
                if private_operand(body, discr) => {}
            TerminatorKind::Call {
                func,
                args,
                destination,
                target: Some(target),
                ..
            } if *target == next => {
                if !scalar_place(body, destination) {
                    if scalar_value(body.local_decls[destination.local].ty) {
                        return None;
                    }
                    continue;
                }
                if checkpoint.is_some()
                    && func
                        .const_fn_def()
                        .is_some_and(|(callee, _)| returns_slice_metadata(tcx, callee))
                    && let [arg] = &args[..]
                    && let Some(local) = arg.node.place().and_then(|place| place.as_local())
                {
                    let source =
                        data.statements
                            .iter()
                            .rev()
                            .find_map(|statement| match &statement.kind {
                                StatementKind::Assign(assign)
                                    if assign.0.as_local() == Some(local) =>
                                {
                                    Some(&assign.1)
                                }
                                _ => None,
                            });
                    let buffer = match source {
                        None => Some(local),
                        Some(Rvalue::Ref(_, BorrowKind::Shared, place))
                            if matches!(place.projection.as_ref(), [ProjectionElem::Deref]) =>
                        {
                            Some(place.local)
                        }
                        _ => None,
                    };
                    if let Some(buffer) = buffer
                        && (1..=body.arg_count).contains(&buffer.as_usize())
                        && matches!(body.local_decls[buffer].ty.kind(), TyKind::Ref(_, ty, Mutability::Not) if matches!(ty.kind(), TyKind::Slice(_)))
                        && stable_buffer_bindings(body, &[buffer])
                    {
                        items.push(RelevantItem::LoopBufferLen {
                            buffer,
                            dest: destination.as_local()?,
                        });
                        continue;
                    }
                }
                let scalar_call = args.iter().all(|arg| private_operand(body, &arg.node))
                    && (matches!(
                        lookup_effect(
                            tcx,
                            def_id,
                            func.const_fn_def().map(|(callee, _)| callee),
                            func
                        )
                        .as_deref(),
                        Some([CallEffect::SelectUnpredictable])
                    ) || scalar_call_uses_only_local_storage(tcx, def_id, func));
                if !scalar_call {
                    items.push(RelevantItem::LoopScalarLoad {
                        dest: destination.as_local()?,
                    });
                    continue;
                }
            }
            _ => return None,
        }
        items.push(RelevantItem::Terminator {
            def_id,
            block,
            global_block: Some(index),
            switch_succ: Some(next),
        });
    }
    Some(items)
}

pub(in crate::verify::loops::contract) fn private_operand<'tcx>(
    body: &Body<'tcx>,
    operand: &Operand<'tcx>,
) -> bool {
    operand
        .place()
        .is_none_or(|place| scalar_place(body, &place))
}

pub(in crate::verify::loops::contract) fn scalar_storage_is_private(body: &Body<'_>) -> bool {
    !body.basic_blocks.iter().any(|block| {
        block.statements.iter().any(|stmt| {
            matches!(&stmt.kind, StatementKind::Assign(assign)
                if matches!(&assign.1, Rvalue::Ref(_, _, place) | Rvalue::RawPtr(_, place)
                    if scalar_value(body.local_decls[place.local].ty)))
        })
    })
}

pub(in crate::verify::loops::contract) fn private_rvalue<'tcx>(
    body: &Body<'tcx>,
    value: &Rvalue<'tcx>,
    location: Location,
) -> bool {
    let mut reads = ScalarReads {
        body,
        private: true,
    };
    reads.visit_rvalue(value, location);
    reads.private
}

struct ScalarReads<'a, 'tcx> {
    body: &'a Body<'tcx>,
    private: bool,
}

impl<'tcx> Visitor<'tcx> for ScalarReads<'_, 'tcx> {
    fn visit_place(
        &mut self,
        place: &rustc_middle::mir::Place<'tcx>,
        _: rustc_middle::mir::visit::PlaceContext,
        _: Location,
    ) {
        self.private &= scalar_place(self.body, place);
    }
}
