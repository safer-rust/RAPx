mod bug_records;
mod vm;

use rustc_hir::{def::DefKind, def_id::DefId};
use rustc_middle::ty::TyCtxt;

use crate::analysis::path::default::PathAnalyzer;
use crate::util::source::get_fn_name;
use crate::target_filter::TargetFilter;

pub struct SafeDrop<'tcx> {
    pub tcx: TyCtxt<'tcx>,
}

impl<'tcx> SafeDrop<'tcx> {
    pub fn new(tcx: TyCtxt<'tcx>) -> Self {
        Self { tcx }
    }
    pub fn start(&self) {
        self.start_filtered(TargetFilter::default());
    }

    pub(crate) fn start_filtered(&self, filter: TargetFilter<'_>) {
        let mut path_analyzer = PathAnalyzer::new(self.tcx, false);
        rap_info!("================================");
        let mir_keys = self.tcx.mir_keys(());
        for local_def_id in mir_keys {
            let def_id = local_def_id.to_def_id();
            if filter.matches(self.tcx, def_id)
                && matches!(self.tcx.def_kind(def_id), DefKind::Fn | DefKind::AssocFn)
            {
                query_safedrop(self.tcx, def_id, &mut path_analyzer);
            }
        }
    }
}

fn query_safedrop<'tcx>(tcx: TyCtxt<'tcx>, def_id: DefId, path_analyzer: &mut PathAnalyzer<'tcx>) {
    let fn_name = get_fn_name(tcx, def_id);
    if fn_name
        .as_ref()
        .is_some_and(|s| s.contains("__raw_ptr_deref_dummy"))
    {
        return;
    }
    rap_trace!("query_safedrop: {:?}", fn_name);
    if let Some(_other) = tcx.hir_body_const_context(def_id.expect_local()) {
        return;
    }
    if tcx.is_mir_available(def_id) {
        if let Some(paths) = path_analyzer.analyze(def_id) {
            vm::analyze(tcx, def_id, &paths);
        }
    }
}
