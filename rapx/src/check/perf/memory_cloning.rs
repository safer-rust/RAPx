//! Suggestions backed by the restricted borrowed-collection proof.

use crate::{
    check::perf::{PerfCheck, report::PerfReport},
    compat::MirTerminatorExt as _,
};
mod borrowed_set;

use annotate_snippets::Level;
use rustc_hir::def_id::DefId;
use rustc_middle::ty::TyCtxt;
use rustc_span::Span;

pub(super) struct BorrowedSetCheck {
    record: Vec<(Span, Span)>,
}

impl PerfCheck for BorrowedSetCheck {
    fn new() -> Self {
        Self { record: Vec::new() }
    }

    fn check(&mut self, tcx: TyCtxt, def_id: DefId) {
        let body = tcx.optimized_mir(def_id);
        if let Some(pairs) = borrowed_set::prove(tcx, def_id, body) {
            self.record = pairs
                .into_iter()
                .map(|(clone, insert)| {
                    (
                        body.basic_blocks[clone].rapx_terminator().source_info.span,
                        body.basic_blocks[insert].rapx_terminator().source_info.span,
                    )
                })
                .collect();
        }
    }

    fn report(&self, body_span: Span, function: &str) {
        for &(clone, insert) in &self.record {
            PerfReport::new(body_span)
                .file_name(clone)
                .title(format!("Proved borrowed-set contents and lifetime: {}", function))
                .annotate(Level::Info, clone, "This String clone can be represented by a borrow from the shared input.")
                .annotate(Level::Info, insert, "Consider HashSet<&String>; all collection uses are covered by the restricted proof.")
                .footer("Proves content equivalence and borrow safety on normal execution, including all loop iterations. Allocation, address, capacity, and panic behavior are outside this proof. This is a suggestion, not an automatic rewrite.")
                .emit();
        }
    }

    fn cnt(&self) -> usize {
        self.record.len()
    }
}
