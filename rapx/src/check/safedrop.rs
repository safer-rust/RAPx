mod bug_records;
mod vm;

use rustc_hir::def_id::DefId;
use rustc_middle::ty::TyCtxt;

use crate::analysis::path::default::PathAnalyzer;
use crate::check::target::CheckTargetCollector;
use crate::target_filter::TargetFilter;
use crate::util::dashboard::{Dashboard, Task};
use crate::util::source::get_fn_name;

pub struct SafeDrop<'tcx> {
    pub tcx: TyCtxt<'tcx>,
}

impl<'tcx> SafeDrop<'tcx> {
    pub fn new(tcx: TyCtxt<'tcx>) -> Self {
        Self { tcx }
    }
    pub fn start(&self) {
        self.start_filtered(TargetFilter::default(), 1);
    }

    pub(crate) fn start_filtered(&self, filter: TargetFilter<'_>, jobs: usize) {
        let tcx = self.tcx;
        let dashboard = Dashboard::start("check · SafeDrop", tcx);
        let targets = CheckTargetCollector::new(tcx, filter).safedrop_targets();
        let target_count = targets.len();
        crate::util::dashboard::summary::record(&[
            ("SafeDrop targets", target_count),
            ("Use-after-free findings", 0),
            ("Use-after-drop findings", 0),
            ("Double-free findings", 0),
            ("Dangling pointer findings", 0),
        ]);
        if let Some(dashboard) = &dashboard {
            dashboard.set_total(target_count);
        }
        let check = |(index, def_id)| {
            let progress = index + 1;
            let target_path = tcx.def_path_str(def_id);
            let task = Task::start(tcx, def_id, "extracting paths");
            rap_info!("[rapx::check] SafeDrop [{progress}/{target_count}] Checking {target_path}");
            let started = std::time::Instant::now();
            query_safedrop(tcx, def_id, task.as_ref());
            rap_info!(
                "[rapx::check] SafeDrop [{progress}/{target_count}] Finished {target_path} ({:.2}s)",
                started.elapsed().as_secs_f64()
            );
        };
        let _: Vec<()> = crate::analysis::map_targets(jobs, targets.into_iter().enumerate(), check);
    }
}

fn query_safedrop(tcx: TyCtxt<'_>, def_id: DefId, task: Option<&Task>) {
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
    if let Some(paths) = PathAnalyzer::extract(tcx, def_id) {
        if let Some(task) = task {
            task.set_phase("replaying paths");
        }
        vm::analyze(tcx, def_id, &paths);
    }
}
