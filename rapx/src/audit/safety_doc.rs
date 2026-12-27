pub mod model;
pub mod output;

use super::collector::Declaration;
use crate::compat;
use crate::util::dashboard::summary;
use model::{AuditReport, DocStatus, UnsafeApiEntry};
use output::output_console;
use rustc_hir::def_id::LocalDefId;
use rustc_middle::ty::TyCtxt;
use rustc_span::Span;

pub(super) fn report(tcx: TyCtxt<'_>, crate_name: &str, declarations: &[Declaration]) {
    let entries = declarations
        .iter()
        .filter_map(|api| {
            let kind = api.unsafe_kind?;
            let id = api.id.to_def_id();
            Some(UnsafeApiEntry {
                def_path: tcx.def_path_str(id),
                module_path: module_path(tcx, crate_name, api.id),
                kind,
                visibility: api.visibility,
                status: analyze_safety_doc(&compat::doc_strings(tcx, id)),
                location: format_location(tcx, api.span),
            })
        })
        .collect();
    let report = AuditReport {
        crate_name: crate_name.to_owned(),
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

fn module_path(tcx: TyCtxt<'_>, crate_name: &str, local_id: LocalDefId) -> String {
    let module = tcx.parent_module_from_def_id(local_id).to_def_id();
    if module.is_crate_root() {
        return crate_name.to_owned();
    }
    let path = tcx.def_path_str(module);
    if path.is_empty() {
        crate_name.to_owned()
    } else {
        format!("{crate_name}::{path}")
    }
}

fn format_location(tcx: TyCtxt<'_>, span: Span) -> String {
    let sm = tcx.sess.source_map();
    let loc = sm.lookup_char_pos(span.source_callsite().lo());
    let file = loc.file.name.prefer_remapped_unconditionally().to_string();
    format!("{}:{}", file, loc.line)
}

/// Analyze doc comment lines for a `# Safety` section with non-empty content.
pub fn analyze_safety_doc(docs: &[String]) -> DocStatus {
    let mut has_any_doc = false;
    let mut in_code_block = false;
    let mut in_safety = false;
    let mut has_safety_body = false;

    for raw_line in docs.iter().flat_map(|s| s.lines()) {
        let trimmed = raw_line.trim();
        if !trimmed.is_empty() {
            has_any_doc = true;
        }

        if trimmed.starts_with("```") || trimmed.starts_with("~~~") {
            in_code_block = !in_code_block;
            if in_safety {
                has_safety_body = true;
            }
            continue;
        }

        if !in_code_block {
            if trimmed == "# Safety" {
                in_safety = true;
                continue;
            } else if in_safety && trimmed.starts_with("# ") {
                in_safety = false;
            }
        }

        if in_safety && !trimmed.is_empty() {
            has_safety_body = true;
        }
    }

    if !has_any_doc {
        DocStatus::NoDoc
    } else if has_safety_body {
        DocStatus::HasSafetyDoc
    } else {
        DocStatus::DocWithoutSafety
    }
}
