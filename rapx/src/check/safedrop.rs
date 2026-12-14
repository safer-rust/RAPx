mod bug_records;
mod vm;

use rustc_hir::def_id::DefId;
use rustc_middle::ty::TyCtxt;

use crate::analysis::path::default::PathAnalyzer;
use crate::check::target::CheckTargetCollector;
use crate::target_filter::TargetFilter;
use crate::util::source::get_fn_name;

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
        let targets = CheckTargetCollector::new(self.tcx, filter).safedrop_targets();
        let target_count = targets.len();
        for (index, def_id) in targets.into_iter().enumerate() {
            let progress = index + 1;
            let target_path = self.tcx.def_path_str(def_id);
            rap_info!("[rapx::check] SafeDrop [{progress}/{target_count}] Checking {target_path}");
            let started = std::time::Instant::now();
            query_safedrop(self.tcx, def_id, &mut path_analyzer);
            rap_info!(
                "[rapx::check] SafeDrop [{progress}/{target_count}] Finished {target_path} ({:.2}s)",
                started.elapsed().as_secs_f64()
            );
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
