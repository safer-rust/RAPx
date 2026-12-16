//! Prove UTF-8 validation redundant for borrowed byte input, including Vec contents.

use crate::{
    check::perf::{PerfCheck, report::PerfReport},
    compat::MirTerminatorExt as _,
    contract::{ContractExpr, ContractPlace, Property, PropertyArg, PropertyKind},
    def_ids::other_api,
    proof::{query::prove_property, replay::VmCache},
    util::resolve,
    vm::{query_context::QueryContext, solver::with_solver_context},
};
use annotate_snippets::Level;
use rustc_hir::def_id::DefId;
use rustc_middle::{mir::TerminatorKind, ty::TyCtxt};
use rustc_span::Span;

pub(super) struct EncodingCheck {
    proved: Vec<Span>,
}

impl PerfCheck for EncodingCheck {
    fn new() -> Self {
        Self { proved: Vec::new() }
    }

    fn check(&mut self, tcx: TyCtxt, def_id: DefId) {
        let body = tcx.optimized_mir(def_id);
        let candidates: Vec<_> = body
            .basic_blocks
            .iter_enumerated()
            .filter_map(|(block, data)| {
                let TerminatorKind::Call {
                    func,
                    args,
                    destination,
                    ..
                } = &data.rapx_terminator().kind
                else {
                    return None;
                };
                let callee = resolve::resolve_callee_def_id(tcx, def_id, func)?;
                ((other_api::is_str_from_utf8(tcx, callee)
                    || other_api::is_string_from_utf8_lossy(tcx, callee))
                    && args.len() == 1)
                    .then_some((block, data, callee, args, destination))
            })
            .collect();
        if candidates.is_empty() {
            return;
        }
        with_solver_context(Some(crate::limit::Z3_TIMEOUT_MS), || {
            let mut cache = VmCache::new(tcx, def_id, None);
            let target = ContractExpr::Place(ContractPlace::arg(0));
            let property = Property::new_atom(
                PropertyKind::ValidString,
                vec![
                    PropertyArg::Expr(target.clone()),
                    PropertyArg::Ty(tcx.types.u8),
                    PropertyArg::Expr(ContractExpr::Len(Box::new(target), None)),
                ],
            );
            for (block, data, callee, args, destination) in candidates {
                let query = QueryContext {
                    caller: def_id,
                    callee: Some(callee),
                    args: args.iter().map(|arg| arg.node.clone()).collect(),
                    destination: destination.as_local(),
                    block,
                    stmt_index: data.statements.len(),
                    is_mut_ref: false,
                    operation_name: tcx.def_path_str(callee),
                };
                if super::proof::prove_all_prefixes(
                    tcx,
                    def_id,
                    body,
                    block,
                    super::proof::PrefixKind::ByteVec,
                    &mut cache,
                    |state, checks| prove_property(state, &query, &property, checks),
                ) {
                    self.proved.push(data.rapx_terminator().source_info.span);
                }
            }
        })
    }

    fn report(&self, body_span: Span, function: &str) {
        for &span in &self.proved {
            PerfReport::new(body_span)
                .title(format!("Proved redundant UTF-8 validation: {}", function))
                .annotate(Level::Info, span, "Input is valid UTF-8 on every reachable path to this call.")
                .footer("Consider avoiding repeated validation while preserving the return type, ownership, and error behavior. Performance benefit depends on code generation and workload.")
                .emit();
        }
    }

    fn cnt(&self) -> usize {
        self.proved.len()
    }
}
