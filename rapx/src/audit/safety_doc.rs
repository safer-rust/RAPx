pub mod collector;
pub mod model;
pub mod output;

use crate::audit::safety_doc::{
    collector::DocAuditVisitor, model::AuditReport, output::output_console,
};
use crate::target_filter::TargetFilterArgs;
use crate::util::dashboard::{Dashboard, summary};
use rustc_hir::def_id::LOCAL_CRATE;
use rustc_middle::ty::TyCtxt;

/// Audit `# Safety` documentation for unsafe APIs in the selected crate and module.
pub struct SafetyDocAudit<'tcx> {
    tcx: TyCtxt<'tcx>,
    filter: TargetFilterArgs,
}

impl<'tcx> SafetyDocAudit<'tcx> {
    pub fn new(tcx: TyCtxt<'tcx>, filter: TargetFilterArgs) -> Self {
        Self { tcx, filter }
    }

    pub fn run(&mut self) {
        if let Some(filter) = self.filter.crate_filter.as_deref()
            && !self.filter.as_filter().crate_matches(self.tcx, LOCAL_CRATE)
        {
            rap_warn!("[rapx::audit] --crate \"{filter}\" matched no targets");
            return;
        }
        let crate_name = self.tcx.crate_name(LOCAL_CRATE).as_str().to_string();
        let progress = Dashboard::start("audit", self.tcx);
        if let Some(progress) = &progress {
            progress.set_phase("Reviewing safety documentation");
        }
        let mut visitor = DocAuditVisitor::new(self.tcx, self.filter.module_filter.clone());
        self.tcx.hir_visit_all_item_likes_in_crate(&mut visitor);
        let entries = visitor.into_entries();
        if let Some(filter) = self.filter.module_filter.as_deref()
            && entries.is_empty()
        {
            rap_warn!("[rapx::audit] --module \"{filter}\" matched no unsafe APIs in the crate");
        }

        let report = AuditReport {
            crate_name,
            entries,
        };

        let summary = report.summarize();
        summary::record(&[
            ("Unsafe APIs", summary.overall.total),
            ("With Safety docs", summary.overall.has_safety),
            ("Missing Safety docs", summary.overall.missing_safety()),
        ]);
        if summary.overall.total == 0 && std::env::var_os(summary::DIRECTORY_ENV).is_some() {
            rap_info!("[rapx::audit] {} has no unsafe APIs.", summary.crate_name);
        } else {
            output_console(&summary);
        }
    }
}
