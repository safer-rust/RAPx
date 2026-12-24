//! A unit-returning tail loop may permute elements without exposing its
//! final cursor or any particular ordering to the caller. Prove the memory
//! effect separately from numeric induction, including the argument origins.
use super::super::slice_origins::SliceOrigins;
use super::*;
use crate::vm::LoopRangeExchange;
use rustc_middle::mir::{RawPtrKind, UnOp};

pub(super) fn prove(
    graph: &PathGraph<'_>,
    header: BasicBlock,
    span: Option<rustc_span::Span>,
) -> Option<(BasicBlock, LoopRangeExchange)> {
    let body = graph.cfg.body();
    let region = LoopRegion::new(graph, header)?;
    let span = span?;
    let exit = region.unit_return_exit(graph, span, loop_result_slot(body, header, span))?;
    let origins = SliceOrigins::collect(graph)?;
    let mut inputs = Vec::new();
    for &index in &region.blocks {
        let data = &body.basic_blocks[BasicBlock::from(index)];
        for statement in &data.statements {
            match &statement.kind {
                StatementKind::StorageLive(_)
                | StatementKind::StorageDead(_)
                | StatementKind::Nop => {}
                StatementKind::Assign(assign) => {
                    let dest = assign.0.as_local()?;
                    if dest.as_usize() <= body.arg_count {
                        return None;
                    }
                    let plain = |op: &Operand<'_>| {
                        matches!(op, Operand::Constant(_))
                            || op.place().is_some_and(|p| {
                                p.as_local().is_some() && scalar_value(body.local_decls[p.local].ty)
                            })
                    };
                    match &assign.1 {
                        Rvalue::Use(op, ..) if plain(op) => {}
                        Rvalue::BinaryOp(_, pair) if plain(&pair.0) && plain(&pair.1) => {}
                        Rvalue::UnaryOp(UnOp::PtrMetadata, op)
                            if op.place()?.as_local().is_some() => {}
                        Rvalue::RawPtr(RawPtrKind::FakeForPtrMetadata, place)
                            if matches!(&place.projection[..], [ProjectionElem::Deref]) => {}
                        Rvalue::Ref(_, BorrowKind::Mut { .. }, place)
                            if matches!(
                                &place.projection[..],
                                [ProjectionElem::Deref]
                                    | [ProjectionElem::Deref, ProjectionElem::Index(_)]
                            ) && body.local_decls[place.local].ty.is_ref() => {}
                        _ => return None,
                    }
                }
                _ => return None,
            }
        }
        match &data.rapx_terminator().kind {
            TerminatorKind::Goto { .. }
            | TerminatorKind::SwitchInt { .. }
            | TerminatorKind::Assert {
                unwind: UnwindAction::Continue | UnwindAction::Unreachable,
                ..
            } => {}
            TerminatorKind::Call {
                func,
                args,
                destination,
                unwind: UnwindAction::Continue | UnwindAction::Unreachable,
                ..
            } if destination.as_local()?.as_usize() > body.arg_count
                && diagnostic_api::is_mem_swap(graph.tcx(), func.const_fn_def()?.0) =>
            {
                let [left, right] = &args[..] else {
                    return None;
                };
                for operand in [left, right] {
                    inputs.push(origins.indexed_input(body, operand.node.place()?.as_local()?)?);
                }
            }
            _ => return None,
        }
    }
    if inputs.is_empty() {
        return None;
    }
    // The effect is a set of possibly modified inputs. Multiple swaps
    // may touch the same slice, and their order is immaterial for Init.
    inputs.sort_unstable();
    inputs.dedup();
    Some((
        BasicBlock::from(exit),
        LoopRangeExchange::SlicePermutation(inputs),
    ))
}
