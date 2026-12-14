//! Per-crate results for the dedicated UTF-8 command.
use super::{EncodingCheck, Verdict};
use rustc_middle::ty::TyCtxt;
use rustc_span::Span;

#[derive(Default)]
pub struct Summary {
    calls: Vec<(Span, Verdict, String)>,
}

impl Summary {
    pub fn record(&mut self, tcx: TyCtxt, function: &str, check: EncodingCheck) {
        let multiple = check.calls.len() > 1;
        for (span, verdict) in check.calls {
            let name = if multiple {
                let pos = tcx.sess.source_map().lookup_char_pos(span.lo());
                format!("{function}:{}:{}", pos.line, pos.col_display + 1)
            } else {
                function.to_owned()
            };
            self.calls.push((span, verdict, name));
        }
    }

    pub fn print(mut self) {
        use Verdict::*;
        self.calls.sort_by_key(|(span, ..)| span.lo());
        let mut output = format!("UTF-8 call sites ({})", self.calls.len());
        for verdict in [ProvedValid, ProvedInvalid, Unknown] {
            let names: Vec<_> = self
                .calls
                .iter()
                .filter(|(_, result, _)| *result == verdict)
                .map(|(_, _, name)| name.as_str())
                .collect();
            let list = if names.is_empty() {
                "-".to_owned()
            } else {
                names.join(", ")
            };
            output.push_str(&format!("\n  {verdict:?} ({}): {list}", names.len()));
        }
        rap_info!("{output}");
    }
}
