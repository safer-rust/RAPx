//! Bind a symbolic inline const's arguments to the enclosing instantiation.
//! Only replay straight-line size queries and a final direct call.

use super::{Int, VmExecutor, VmValue};
use crate::{
    compat::{FxHashMap, MirTerminatorExt as _},
    def_ids::diagnostic_api,
    util::mir_utils,
};
use rustc_middle::{
    mir::{Const, Operand, RETURN_PLACE, START_BLOCK, StatementKind, TerminatorKind},
    ty::EarlyBinder,
};

impl<'tcx> VmExecutor<'tcx> {
    /// Direct const arguments bypass MIR assignments. Evaluate their facts
    /// on a private copy so the cached checkpoint state stays query-independent.
    pub(crate) fn with_recursive_const_args(&self, args: &[Operand<'tcx>]) -> Option<Self> {
        let mut state = None;
        for op in args {
            if let Operand::Constant(c) = op
                && let Const::Unevaluated(uv, ty) = c.const_
                && ty == self.tcx.types.usize
                && uv.def.is_local()
            {
                let vm = state.get_or_insert_with(|| self.clone());
                vm.apply_recursive_const(op, &self.value_of_operand(op));
            }
        }
        state
    }

    pub(in crate::vm) fn apply_recursive_const(
        &mut self,
        op: &Operand<'tcx>,
        value: &VmValue<'tcx>,
    ) {
        let Operand::Constant(c) = op else { return };
        let Const::Unevaluated(constant, _) = c.const_ else {
            return;
        };
        let tcx = self.tcx;
        if value.ty != tcx.types.usize || !mir_utils::ctfe_mir_available(tcx, constant.def) {
            return;
        }
        let body = tcx.mir_for_ctfe(constant.def);
        if body.arg_count != 0 {
            return;
        }
        let mut sizes = FxHashMap::default();
        let mut bb = START_BLOCK;
        for _ in 0..body.basic_blocks.len() {
            let data = &body.basic_blocks[bb];
            let bookkeeping = |stmt: &rustc_middle::mir::Statement<'_>| {
                matches!(
                    stmt.kind,
                    StatementKind::StorageLive(_)
                        | StatementKind::StorageDead(_)
                        | StatementKind::ConstEvalCounter
                        | StatementKind::Nop
                )
            };
            if !data.statements.iter().all(bookkeeping) {
                return;
            }
            let TerminatorKind::Call {
                func,
                args,
                destination,
                target: Some(next),
                ..
            } = &data.rapx_terminator().kind
            else {
                return;
            };
            let Some((id, generics)) = func.const_fn_def() else {
                return;
            };
            let Some(local) = destination.as_local() else {
                return;
            };
            if args.is_empty() && diagnostic_api::is_mem_size_of(tcx, id) {
                let ty = EarlyBinder::bind(tcx, generics.type_at(0))
                    .instantiate(tcx, constant.args)
                    .skip_norm_wip();
                sizes.insert(local, ty);
                bb = *next;
                continue;
            }
            let last = &body.basic_blocks[*next];
            if local != RETURN_PLACE
                || !last.statements.iter().all(bookkeeping)
                || !matches!(last.rapx_terminator().kind, TerminatorKind::Return)
            {
                return;
            }
            let facts = self.recursive_facts(id, true);
            if facts.is_empty() || tcx.mir_for_ctfe(id).arg_count != args.len() {
                return;
            }
            let terms = args
                .iter()
                .map(|arg| match &arg.node {
                    Operand::Constant(c) if matches!(c.const_, Const::Val(..)) => {
                        Some(self.value_of_operand(&arg.node).z3_term)
                    }
                    op => Some(self.size_sym(*sizes.get(&op.place()?.as_local()?)?)),
                })
                .collect::<Option<Vec<Int>>>();
            if let Some(terms) = terms {
                self.constrain_integer_input(&value.z3_term, value.ty);
                self.apply_recursive_facts(&facts, &terms, &value.z3_term);
            }
            return;
        }
    }
}
