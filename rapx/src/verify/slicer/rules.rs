//! Backward relevance rules for MIR statements and terminators.

use crate::analysis::dataflow::mir_effects::may_need_drop;
use rustc_hir::def_id::DefId;
use rustc_middle::mir::{BasicBlock, Body, Statement, Terminator};

use super::BackwardSlicer;
use super::RelevantItem;
use crate::analysis::dataflow::types::DataflowGraph;
use crate::util::def_use::RelevantPlaces;

mod call;
mod dispatch;
mod statement;
mod terminator;

impl<'tcx> BackwardSlicer<'tcx> {
    #[allow(clippy::too_many_arguments)]
    pub(in crate::verify::slicer) fn visit_statement(
        &self,
        def_id: DefId,
        block: BasicBlock,
        stmt_index: usize,
        statement: &'tcx Statement<'tcx>,
        body: &'tcx Body<'tcx>,
        flow: &DataflowGraph,
        relevant: &mut RelevantPlaces,
        items: &mut Vec<RelevantItem<'tcx>>,
    ) {
        dispatch::apply_statement(&mut dispatch::StatementContext {
            slicer: self,
            def_id,
            block,
            stmt_index,
            statement,
            body,
            flow,
            relevant,
            items,
        });
    }

    #[allow(clippy::too_many_arguments)]
    pub(in crate::verify::slicer) fn visit_terminator(
        &self,
        def_id: DefId,
        block: BasicBlock,
        terminator: &Terminator<'tcx>,
        flow: &DataflowGraph,
        body: &Body<'tcx>,
        relevant: &mut RelevantPlaces,
        items: &mut Vec<RelevantItem<'tcx>>,
        successor: Option<BasicBlock>,
    ) {
        dispatch::apply_terminator(&mut dispatch::TerminatorContext {
            slicer: self,
            def_id,
            block,
            terminator,
            flow,
            body,
            relevant,
            items,
            successor,
        });
    }
}
