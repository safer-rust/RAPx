//! Prove redundancy of built-in MIR bounds assertions before executing them.
//!
//! The rewrite rule removes only the assertion: operand evaluation and the
//! indexed operation stay unchanged. We require complete acyclic coverage and
//! a supported prefix, and never use the candidate's success as a premise.

use annotate_snippets::Level;
use rustc_hir::def_id::DefId;
use rustc_middle::{
    mir::{AssertKind, TerminatorKind},
    ty::TyCtxt,
};
use rustc_span::Span;
use z3::ast::{Bool, Int};

use crate::{
    check::perf::{PerfCheck, report::PerfReport},
    compat::MirTerminatorExt as _,
    proof::{query::prove_predicate, replay::VmCache},
    vm::solver::with_solver_context,
};

pub(super) struct BoundsCheck {
    proved: Vec<Span>,
}

impl PerfCheck for BoundsCheck {
    fn new() -> Self {
        Self { proved: Vec::new() }
    }

    fn check(&mut self, tcx: TyCtxt, def_id: DefId) {
        let body = tcx.optimized_mir(def_id);
        let candidates: Vec<_> = body.basic_blocks.iter_enumerated().filter(|(_, data)| {
            matches!(&data.rapx_terminator().kind,
                TerminatorKind::Assert { msg, .. } if matches!(&**msg, AssertKind::BoundsCheck { .. }))
        }).collect();
        if candidates.is_empty() {
            return;
        }
        with_solver_context(Some(crate::limit::Z3_TIMEOUT_MS), || {
            let mut cache = VmCache::new(tcx, def_id, None);
            for (block, data) in candidates {
                let terminator = data.rapx_terminator();
                let TerminatorKind::Assert {
                    cond,
                    expected,
                    msg,
                    ..
                } = &terminator.kind
                else {
                    continue;
                };
                let AssertKind::BoundsCheck { len, index } = &**msg else {
                    continue;
                };
                let proved = super::proof::prove_all_prefixes(
                    tcx,
                    def_id,
                    body,
                    block,
                    super::proof::PrefixKind::ReadOnly,
                    &mut cache,
                    |state, checks| {
                        let index = state.value_of_operand(index).z3_term;
                        let len = state.value_of_operand(len).z3_term;
                        let condition = state.value_of_operand(cond).z3_term;
                        let zero = Int::from_u64(0);
                        let success = if *expected {
                            condition.eq(&zero).not()
                        } else {
                            condition.eq(&zero)
                        };
                        let predicate = Bool::and(&[&index.ge(&zero), &index.lt(&len), &success]);
                        prove_predicate(state, &predicate, checks)
                    },
                );
                if proved {
                    self.proved.push(terminator.source_info.span);
                }
            }
        })
    }

    fn report(&self, body_span: Span, function: &str) {
        for &span in &self.proved {
            PerfReport::new(body_span)
                .title(format!("Proved redundant bounds check: {}", function))
                .annotate(Level::Info, span, "Bounds condition holds before this check.")
                .footer("This bounds check can be eliminated; actual performance benefit depends on code generation.")
                .emit();
        }
    }

    fn cnt(&self) -> usize {
        self.proved.len()
    }
}
