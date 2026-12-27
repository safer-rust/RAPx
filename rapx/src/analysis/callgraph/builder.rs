//! Collect call sites from local runtime and constant-evaluation MIR.
use super::{CallGraph, CallGraphAnalysis, FnCallMap, resolve::record_call};
use crate::{analysis::Analysis, compat::MirTerminatorExt as _};
use rustc_hir::{def::DefKind, def_id::DefId};
use rustc_middle::{
    mir::{self, Body},
    ty::TyCtxt,
};

pub struct CallGraphAnalyzer<'tcx> {
    pub tcx: TyCtxt<'tcx>,
    pub graph: CallGraph<'tcx>,
}

impl<'tcx> Analysis for CallGraphAnalyzer<'tcx> {
    fn run(&mut self) {
        self.start();
    }
}

impl<'tcx> CallGraphAnalysis for CallGraphAnalyzer<'tcx> {
    fn get_fn_calls(&self) -> FnCallMap {
        self.graph
            .calls()
            .iter()
            .map(|(&caller, sites)| (caller, sites.iter().map(|&(callee, _)| callee).collect()))
            .collect()
    }
}

impl<'tcx> CallGraphAnalyzer<'tcx> {
    pub fn new(tcx: TyCtxt<'tcx>) -> Self {
        Self {
            tcx,
            graph: CallGraph::new(tcx),
        }
    }

    pub fn start(&mut self) {
        self.graph = CallGraph::new(self.tcx);
        for local_def_id in self.tcx.mir_keys(()) {
            let def_id = local_def_id.to_def_id();
            if self.tcx.is_mir_available(def_id) {
                let def_kind = self.tcx.def_kind(def_id);

                let body: &Body<'_> = match def_kind {
                    DefKind::Fn | DefKind::AssocFn | DefKind::Closure => {
                        self.tcx.optimized_mir(def_id)
                    }
                    DefKind::Const
                    | DefKind::Static { .. }
                    | DefKind::AssocConst
                    | DefKind::AnonConst => self.tcx.mir_for_ctfe(def_id),
                    // These don't have MIR or shouldn't be visited
                    _ => {
                        rap_debug!("Skipping def_id {:?} with kind {:?}", def_id, def_kind);
                        continue;
                    }
                };

                let mut call_graph_visitor =
                    CallGraphVisitor::new(self.tcx, def_id, body, &mut self.graph);
                call_graph_visitor.visit();
            }
        }
    }
}

pub struct CallGraphVisitor<'b, 'tcx> {
    tcx: TyCtxt<'tcx>,
    def_id: DefId,
    body: &'tcx mir::Body<'tcx>,
    call_graph_info: &'b mut CallGraph<'tcx>,
}

impl<'b, 'tcx> CallGraphVisitor<'b, 'tcx> {
    pub fn new(
        tcx: TyCtxt<'tcx>,
        def_id: DefId,
        body: &'tcx mir::Body<'tcx>,
        call_graph_info: &'b mut CallGraph<'tcx>,
    ) -> Self {
        Self {
            tcx,
            def_id,
            body,
            call_graph_info,
        }
    }

    pub fn visit(&mut self) {
        self.call_graph_info.register_fn(self.def_id);
        for block in self.body.basic_blocks.iter() {
            let term = block.rapx_terminator();
            if let mir::TerminatorKind::Call { func, .. }
            | mir::TerminatorKind::TailCall { func, .. } = &term.kind
            {
                record_call(self.tcx, self.def_id, func, term, self.call_graph_info);
            }
        }
    }
}
