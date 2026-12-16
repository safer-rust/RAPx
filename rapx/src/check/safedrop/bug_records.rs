use crate::compat::{FxHashMap, FxHashSet};
use annotate_snippets::{Level, Renderer, Snippet};
use rustc_span::{Span, symbol::Symbol};

use crate::util::span::{
    are_spans_in_same_file, get_basic_block_span, get_variable_name, relative_pos_range,
    span_to_filename, span_to_line_number, span_to_source_code,
};
use rustc_middle::mir::{Body, HasLocalDecls, Local};

#[derive(Debug, Copy, Clone, PartialEq, Eq, Default)]
pub struct LocalSpot {
    pub bb: Option<usize>,
    pub local: Option<usize>,
}

impl LocalSpot {
    pub fn new(bb: usize, local: usize) -> Self {
        Self {
            bb: Some(bb),
            local: Some(local),
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum BugType {
    UseAfterFree,
    UseAfterDrop,
    DoubleFree,
    DanglingPointer,
}

#[derive(Debug)]
pub struct TyBug {
    pub drop_spot: LocalSpot,
    pub trigger_info: LocalSpot,
    pub span: Span,
    pub bug_type: BugType,
}

/*
 * For each bug in the HashMap, the key is local of the value.
 */
#[derive(Debug)]
pub struct BugRecords {
    pub df_bugs: FxHashMap<usize, TyBug>,
    pub df_bugs_unwind: FxHashMap<usize, TyBug>,
    pub uaf_bugs: FxHashMap<usize, TyBug>,
    pub use_after_drop: FxHashMap<usize, TyBug>,
    pub dp_bugs: FxHashMap<usize, TyBug>,
    pub dp_bugs_unwind: FxHashMap<usize, TyBug>,
}

impl BugRecords {
    pub fn new() -> BugRecords {
        BugRecords {
            df_bugs: FxHashMap::default(),
            df_bugs_unwind: FxHashMap::default(),
            uaf_bugs: FxHashMap::default(),
            use_after_drop: FxHashMap::default(),
            dp_bugs: FxHashMap::default(),
            dp_bugs_unwind: FxHashMap::default(),
        }
    }

    pub fn is_bug_free(&self) -> bool {
        self.df_bugs.is_empty()
            && self.df_bugs_unwind.is_empty()
            && self.uaf_bugs.is_empty()
            && self.use_after_drop.is_empty()
            && self.dp_bugs.is_empty()
            && self.dp_bugs_unwind.is_empty()
    }

    pub fn df_bugs_output<'tcx>(&self, body: &Body<'tcx>, fn_name: Symbol, span: Span) {
        self.emit_bug_reports(
            body,
            &self.df_bugs,
            fn_name,
            span,
            "Double free detected",
            "Double free detected.",
            df_uaf_detail,
        );
        self.emit_bug_reports(
            body,
            &self.df_bugs_unwind,
            fn_name,
            span,
            "Double free detected",
            "Double free detected during unwinding.",
            df_uaf_detail,
        );
    }

    pub fn uaf_bugs_output<'tcx>(&self, body: &Body<'tcx>, fn_name: Symbol, span: Span) {
        self.emit_bug_reports(
            body,
            &self.uaf_bugs,
            fn_name,
            span,
            "Use-after-free detected",
            "Use-after-free detected.",
            df_uaf_detail,
        );
    }

    pub fn use_after_drop_output<'tcx>(&self, body: &Body<'tcx>, fn_name: Symbol, span: Span) {
        self.emit_bug_reports(
            body,
            &self.use_after_drop,
            fn_name,
            span,
            "Use-after-drop detected",
            "Use-after-drop detected.",
            df_uaf_detail,
        );
    }

    pub fn dp_bug_output<'tcx>(&self, body: &Body<'tcx>, fn_name: Symbol, span: Span) {
        self.emit_bug_reports(
            body,
            &self.dp_bugs,
            fn_name,
            span,
            "Dangling pointer detected",
            "Dangling pointer detected.",
            |bug, dl, tl, db, _| dp_detail(bug, dl, tl, db),
        );
        self.emit_bug_reports(
            body,
            &self.dp_bugs_unwind,
            fn_name,
            span,
            "Dangling pointer detected during unwinding",
            "Dangling pointer detected during unwinding.",
            |bug, dl, tl, db, _| dp_detail(bug, dl, tl, db),
        );
    }

    #[allow(clippy::too_many_arguments)]
    fn emit_bug_reports<'tcx, F>(
        &self,
        body: &Body<'tcx>,
        bugs: &FxHashMap<usize, TyBug>,
        fn_name: Symbol,
        span: Span,
        log_msg: &str,
        title: &str,
        detail_formatter: F,
    ) where
        F: Fn(&TyBug, &str, &str, &str, &str) -> String,
    {
        let Some(first) = bugs.values().next() else {
            return;
        };

        rap_warn!("{} in function {:?}", log_msg, fn_name);

        let code_source = span_to_source_code(span);
        let filename = span_to_filename(span);
        let renderer = Renderer::styled();
        let mut emitted = 0;
        let mut reported_drops = FxHashSet::default();

        for bug in bugs.values() {
            if are_spans_in_same_file(span, bug.span)
                && (bug.bug_type != BugType::UseAfterDrop
                    || reported_drops.insert((bug.drop_spot.bb, bug.span.source_callsite())))
            {
                let format_local_info = |id: usize| -> String {
                    if id >= body.local_decls().len() {
                        return format!("UNKNWON(_{}) in {}", id, fn_name.as_str());
                    }
                    let local = Local::from_usize(id);
                    let name_opt = get_variable_name(body, id);
                    let decl_span = body.local_decls[local].source_info.span;
                    let location = format!(
                        "{}:{}",
                        span_to_filename(decl_span),
                        span_to_line_number(decl_span)
                    );
                    match name_opt {
                        Some(name) => format!("_{}({}, {})", id, name, location),
                        None => format!("_{}(_, {})", id, location),
                    }
                };

                let format_bb_info = |bb_id: usize| -> String {
                    let bb_span = get_basic_block_span(body, bb_id);
                    let location = format!(
                        "{}:{}",
                        span_to_filename(bb_span),
                        span_to_line_number(bb_span)
                    );
                    format!("BB{}({})", bb_id, location)
                };

                let drop_bb = if let Some(bb) = bug.drop_spot.bb {
                    format_bb_info(bb)
                } else {
                    String::from("NA")
                };
                let drop_local = if let Some(local) = bug.drop_spot.local {
                    format_local_info(local)
                } else {
                    String::from("NA")
                };
                let trigger_bb = if let Some(bb) = bug.trigger_info.bb {
                    format_bb_info(bb)
                } else {
                    String::from("NA")
                };
                let trigger_local = if let Some(local) = bug.trigger_info.local {
                    format_local_info(local)
                } else {
                    String::from("NA")
                };

                let detail =
                    detail_formatter(bug, &drop_local, &trigger_local, &drop_bb, &trigger_bb);

                let mut snippet = Snippet::source(&code_source)
                    .line_start(span_to_line_number(span))
                    .origin(&filename)
                    .fold(false);

                snippet = snippet.annotation(
                    Level::Warning
                        .span(relative_pos_range(span, bug.span))
                        .label(&detail),
                );

                let message = Level::Warning.title(title).snippet(snippet);

                rap_warn!("{}", renderer.render(message));
                emitted += 1;
            }
        }
        let label = match first.bug_type {
            BugType::UseAfterFree => "Use-after-free findings",
            BugType::UseAfterDrop => "Use-after-drop findings",
            BugType::DoubleFree => "Double-free findings",
            BugType::DanglingPointer => "Dangling pointer findings",
        };
        crate::util::dashboard::summary::record(&[(label, emitted)]);
    }
}

impl Default for BugRecords {
    fn default() -> Self {
        Self::new()
    }
}

fn df_uaf_detail(
    bug: &TyBug,
    drop_local: &str,
    trigger_local: &str,
    drop_bb: &str,
    trigger_bb: &str,
) -> String {
    let line = format!(
        "{} line {}.",
        span_to_filename(bug.span),
        span_to_line_number(bug.span)
    );
    match bug.bug_type {
        BugType::UseAfterFree => format!(
            "Use-after-free: Location in file {}\n    | MIR detail: Value {} and {} are alias.\n    | MIR detail: {} is dropped at {}; {} is used at {}.",
            line, drop_local, trigger_local, drop_local, drop_bb, trigger_local, trigger_bb
        ),
        BugType::UseAfterDrop => format!(
            "Use-after-drop: Location in file {}\n    | MIR detail: {} is dropped at {}; {} accesses the dropped value at {}.",
            line, drop_local, drop_bb, trigger_local, trigger_bb
        ),
        _ => format!(
            "Double free: Location in file {}\n    | MIR detail: Value {} and {} are alias.\n    | MIR detail: {} is dropped at {}; {} is dropped at {}.",
            line, drop_local, trigger_local, drop_local, drop_bb, trigger_local, trigger_bb
        ),
    }
}

fn dp_detail(bug: &TyBug, drop_local: &str, trigger_local: &str, drop_bb: &str) -> String {
    format!(
        "Dangling pointer: Location in file {} line {}.\n    | MIR detail: Value {} and {} are alias.\n    | MIR detail: {} is dropped at {}; {} became dangling.",
        span_to_filename(bug.span),
        span_to_line_number(bug.span),
        drop_local,
        trigger_local,
        drop_local,
        drop_bb,
        trigger_local,
    )
}
