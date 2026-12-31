//! Bind a symbolic inline const's arguments to the enclosing instantiation.
//! Only replay straight-line size queries and a final direct call.

use super::{Int, Summary, VmExecutor, VmValue, bookkeeping};
use crate::{
    compat::{FxHashMap, MirTerminatorExt as _},
    def_ids::diagnostic_api,
    util::mir_utils,
};
use rustc_middle::{
    mir::{Const, Operand, RETURN_PLACE, START_BLOCK, TerminatorKind},
    ty::{EarlyBinder, Ty},
};
use std::rc::Rc;

enum Argument<'tcx> {
    Literal(Int),
    Size(Ty<'tcx>),
}

struct ConstCall<'tcx> {
    summary: Rc<dyn Summary>,
    args: Vec<Argument<'tcx>>,
}

impl<'tcx> ConstCall<'tcx> {
    fn apply(self, vm: &mut VmExecutor<'tcx>, value: &VmValue<'tcx>) {
        let terms: Vec<_> = self
            .args
            .into_iter()
            .map(|arg| match arg {
                Argument::Literal(term) => term,
                Argument::Size(ty) => vm.size_sym(ty),
            })
            .collect();
        vm.constrain_integer_input(&value.z3_term, value.ty);
        vm.apply_summary(self.summary.as_ref(), &terms, &value.z3_term);
    }
}

impl<'tcx> VmExecutor<'tcx> {
    /// Direct const arguments bypass assignments. Clone the checkpoint only
    /// after finding a proved summary that actually contributes constraints.
    pub(crate) fn with_recursive_const_args(&self, args: &[Operand<'tcx>]) -> Option<Self> {
        let mut state = None;
        for op in args {
            if let Some(call) = self.recursive_const(op) {
                call.apply(
                    state.get_or_insert_with(|| self.clone()),
                    &self.value_of_operand(op),
                );
            }
        }
        state
    }

    pub(in crate::vm) fn apply_recursive_const(
        &mut self,
        op: &Operand<'tcx>,
        value: &VmValue<'tcx>,
    ) {
        if let Some(call) = self.recursive_const(op) {
            call.apply(self, value);
        }
    }

    fn recursive_const(&self, op: &Operand<'tcx>) -> Option<ConstCall<'tcx>> {
        let cache = self.path_state.constraints.recursive.as_ref()?;
        let Operand::Constant(c) = op else {
            return None;
        };
        let Const::Unevaluated(constant, ty) = c.const_ else {
            return None;
        };
        let tcx = self.tcx;
        if ty != tcx.types.usize || !mir_utils::ctfe_mir_available(tcx, constant.def) {
            return None;
        }
        let body = tcx.mir_for_ctfe(constant.def);
        if body.arg_count != 0 {
            return None;
        }
        let mut sizes = FxHashMap::default();
        let mut bb = START_BLOCK;
        for _ in 0..body.basic_blocks.len() {
            let data = &body.basic_blocks[bb];
            if !data.statements.iter().all(bookkeeping) {
                return None;
            }
            let TerminatorKind::Call {
                func,
                args,
                destination,
                target: Some(next),
                ..
            } = &data.rapx_terminator().kind
            else {
                return None;
            };
            let (id, generics) = func.const_fn_def()?;
            let local = destination.as_local()?;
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
                return None;
            }
            let summary = self.recursive_summary(cache, id, true, args.len())?;
            let args = args
                .iter()
                .map(|arg| match &arg.node {
                    Operand::Constant(c) if matches!(c.const_, Const::Val(..)) => {
                        Some(Argument::Literal(self.value_of_operand(&arg.node).z3_term))
                    }
                    op => Some(Argument::Size(*sizes.get(&op.place()?.as_local()?)?)),
                })
                .collect::<Option<_>>()?;
            return Some(ConstCall { summary, args });
        }
        None
    }
}
