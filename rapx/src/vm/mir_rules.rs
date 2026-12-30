use rustc_middle::mir::{BasicBlock, Place, Rvalue, Statement, Terminator};

use super::state::{VmExecutor, VmValue};

#[must_use]
#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum RuleFlow {
    Continue,
    Pruned,
}

impl RuleFlow {
    pub(crate) fn continues(self) -> bool {
        self == Self::Continue
    }
}

mod call;
mod dispatch;
mod rvalue;
mod statement;
mod terminator;

pub(in crate::vm) use rvalue::pointer_free_bits;
pub(crate) use terminator::forced_inline_switch_target;

pub(crate) fn eval_rvalue<'tcx>(
    state: &mut VmExecutor<'tcx>,
    place: &Place<'tcx>,
    rvalue: &Rvalue<'tcx>,
) -> VmValue<'tcx> {
    dispatch::eval_rvalue(state, place, rvalue)
}

/// Execute a terminator and report whether the selected successor remains possible.
pub(crate) fn exec_terminator<'tcx>(
    state: &mut VmExecutor<'tcx>,
    terminator: &Terminator<'tcx>,
    switch_succ: Option<BasicBlock>,
) -> RuleFlow {
    dispatch::exec_terminator(state, terminator, switch_succ)
}

/// Execute `statement` on `state` and on its pending alternatives.
pub(crate) fn exec_statement<'tcx>(state: &mut VmExecutor<'tcx>, statement: &Statement<'tcx>) {
    state.for_each_alternative(|state| dispatch::exec_statement(state, statement));
}

pub(crate) fn exec_contract_method_statement<'tcx>(
    state: &mut VmExecutor<'tcx>,
    statement: &Statement<'tcx>,
) {
    dispatch::exec_statement(state, statement);
    statement::refine_contract_method_const(state, statement);
}
