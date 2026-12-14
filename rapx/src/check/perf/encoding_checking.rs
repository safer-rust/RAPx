//! Find redundant UTF-8 checks by replaying paths to conversion calls.

mod candidate;
pub(super) mod summary;
mod utf8_solver;

use crate::{
    check::perf::{PerfCheck, report::PerfReport},
    contract::PropertyKind,
    proof::replay::VmCache,
    verify::call_paths,
    vm::session::new_z3_context,
};
use annotate_snippets::Level;
use rustc_hir::def_id::DefId;
use rustc_middle::ty::TyCtxt;
use rustc_span::Span;
use utf8_solver::Verdict;

pub(super) struct EncodingCheck {
    calls: Vec<(Span, Verdict)>,
}

impl EncodingCheck {
    fn proved(&self) -> impl Iterator<Item = Span> + '_ {
        self.calls
            .iter()
            .filter_map(|&(span, verdict)| (verdict == Verdict::ProvedValid).then_some(span))
    }
}

impl PerfCheck for EncodingCheck {
    fn new() -> Self {
        Self { calls: Vec::new() }
    }

    fn check(&mut self, tcx: TyCtxt, def_id: DefId) {
        let candidates = candidate::collect(tcx, def_id);
        if candidates.is_empty() {
            return;
        }

        let context = new_z3_context();
        let mut cache = VmCache::new(&context, tcx, def_id, None);
        for candidate in candidates {
            let paths = call_paths(
                tcx,
                def_id,
                candidate.callee,
                candidate.location,
                &candidate.input,
                PropertyKind::ValidString,
            );

            let mut results = Vec::new();
            for goal in paths.goals {
                let states = cache.states_for(goal);
                if states.is_empty() {
                    results.push(Verdict::Unknown);
                }
                for (state, _) in states.iter() {
                    let result = match candidate.byte_input(state) {
                        Some(input) => utf8_solver::check(state, &input),
                        None => Verdict::Unknown,
                    };
                    results.push(result);
                }
            }

            let verdict = Verdict::combine(&results, paths.complete);
            rap_debug!(
                "UTF-8 {verdict:?} {} at {:?}",
                tcx.def_path_str(def_id),
                candidate.location
            );
            self.calls.push((candidate.span, verdict));
        }
    }

    fn report(&self, body_span: Span, function: &str) {
        for span in self.proved() {
            PerfReport::new(body_span)
                .title(format!("Proved redundant UTF-8 validation: {function}"))
                .annotate(Level::Info, span, "Input is valid UTF-8 on every reachable path to this call.")
                .footer("Preserve ownership, return type, and error behavior when avoiding repeated validation.")
                .emit();
        }
    }

    fn cnt(&self) -> usize {
        self.proved().count()
    }
}
