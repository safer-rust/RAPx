pub mod collector;
pub mod model;
pub mod output;

use crate::audit::safety_doc::{
    collector::DocAuditVisitor,
    model::AuditReport,
    output::output_console,
};
use rustc_hir::def_id::LOCAL_CRATE;
use rustc_middle::ty::TyCtxt;

/// Audits `# Safety` documentation coverage for all unsafe APIs (`unsafe fn`, `unsafe method`,
/// `unsafe trait fn`, and `unsafe trait`) in the target crate and logs a Markdown report.
pub struct SafetyDocAudit<'tcx> {
    tcx: TyCtxt<'tcx>,
}

impl<'tcx> SafetyDocAudit<'tcx> {
    pub fn new(tcx: TyCtxt<'tcx>) -> Self {
        Self { tcx }
    }

    pub fn run(&mut self) {
        let crate_name = self.tcx.crate_name(LOCAL_CRATE).as_str().to_string();
        let mut visitor = DocAuditVisitor::new(self.tcx);
        self.tcx.hir_visit_all_item_likes_in_crate(&mut visitor);

        let report = AuditReport {
            crate_name,
            entries: visitor.into_entries(),
        };

        let summary = report.summarize();
        output_console(&summary);
    }
}
