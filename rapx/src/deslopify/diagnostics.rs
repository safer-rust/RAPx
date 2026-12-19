//! Render shared source warnings and describe unread values.

use crate::analysis::dataflow::access::Access;
use crate::util::span::{span_to_filename, span_to_line_number};
use annotate_snippets::{Level, Renderer, Snippet};
use rustc_middle::ty::TyCtxt;
use rustc_span::{Pos, Span};

fn source_location(tcx: TyCtxt<'_>, span: Span) -> String {
    let pos = tcx.sess.source_map().lookup_char_pos(span.lo());
    format!("{}:{}", span_to_filename(span), pos.line)
}

pub(super) fn redundant_reason(access: Access) -> &'static str {
    if access.written {
        "is written but never read"
    } else {
        "is not used"
    }
}

pub(super) fn report_source_span(tcx: TyCtxt<'_>, title: &str, reason: &str, span: Span) {
    let source_map = tcx.sess.source_map();
    let line_number = span_to_line_number(span);
    let file = source_map.lookup_source_file(span.lo());
    let Some(source) = file.get_line(line_number - 1) else {
        rap_warn!("{title} ({})", source_location(tcx, span));
        return;
    };
    let start = (span.lo() - file.line_begin_pos(span.lo())).to_usize();
    let end = (start + (span.hi() - span.lo()).to_usize()).min(source.len());
    if start >= end {
        rap_warn!("{title} ({})", source_location(tcx, span));
        return;
    }
    let filename = span_to_filename(span);
    let snippet = Snippet::source(&source)
        .line_start(line_number)
        .origin(&filename)
        .annotation(Level::Warning.span(start..end).label(reason));
    rap_warn!(
        "{}",
        Renderer::styled().render(Level::Warning.title(&title).snippet(snippet))
    );
}
