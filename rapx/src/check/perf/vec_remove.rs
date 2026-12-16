//! Prove queue-style Vec operations before suggesting a container review.

use crate::{
    check::perf::{PerfCheck, report::PerfReport},
    compat::MirTerminatorExt as _,
    def_ids::other_api,
    proof::{query::prove_predicate, replay::VmCache},
    util::resolve,
    vm::solver::with_solver_context,
};
use annotate_snippets::Level;
use rustc_hir::def_id::DefId;
use rustc_middle::{mir::TerminatorKind, ty::TyCtxt};
use rustc_span::Span;

pub(super) struct VecRemoveCheck {
    proved: Vec<Span>,
}

impl PerfCheck for VecRemoveCheck {
    fn new() -> Self {
        Self { proved: Vec::new() }
    }

    fn check(&mut self, tcx: TyCtxt, def_id: DefId) {
        let body = tcx.optimized_mir(def_id);
        let candidates: Vec<_> = body
            .basic_blocks
            .iter_enumerated()
            .filter_map(|(block, data)| {
                let TerminatorKind::Call { func, args, .. } = &data.rapx_terminator().kind else {
                    return None;
                };
                let callee = resolve::resolve_callee_def_id(tcx, def_id, func)?;
                (other_api::is_vec_indexed_shift(tcx, callee) && args.len() >= 2)
                    .then_some((block, data, args))
            })
            .collect();
        if candidates.is_empty() {
            return;
        }
        with_solver_context(Some(crate::limit::Z3_TIMEOUT_MS), || {
            let mut cache = VmCache::new(tcx, def_id, None);
            for (block, data, args) in candidates {
                if super::proof::prove_all_prefixes(
                    tcx,
                    def_id,
                    body,
                    block,
                    super::proof::PrefixKind::ReadOnly,
                    &mut cache,
                    |state, checks| {
                        let index = state.value_of_operand(&args[1].node).z3_term;
                        prove_predicate(state, &index.eq(&state.int(0)), checks)
                    },
                ) {
                    self.proved.push(data.rapx_terminator().source_info.span);
                }
            }
        })
    }

    fn report(&self, body_span: Span, function: &str) {
        for &span in &self.proved {
            PerfReport::new(body_span)
                .title(format!("Proved Vec front operation: {}", function))
                .annotate(Level::Info, span, "The index is zero on every reachable path to this call.")
                .footer("Front operations can shift the remaining elements. Consider VecDeque for queue workloads; review contiguous-storage requirements and panic/return behavior before changing APIs.")
                .emit();
        }
    }

    fn cnt(&self) -> usize {
        self.proved.len()
    }
}
