//! Replay one invocation with independent symbolic arguments. Inline static
//! calls until the cycle returns to the root. Only that edge may use induction.

use super::{ReturnPath, VmExecutor, VmValue, solver};
use crate::{
    compat::MirTerminatorExt as _,
    limit::{PATH_LIMIT, verify_budget_expired},
    vm::{
        frame::{FrameState, InstantiatedBody},
        mir_rules,
    },
};
use rustc_hir::def_id::DefId;
use rustc_middle::{
    mir::{
        BasicBlock, BinOp, Body, Const, Local, Operand, RETURN_PLACE, Rvalue, START_BLOCK,
        StatementKind, TerminatorKind,
    },
    ty::{TyCtxt, TyKind},
};
use z3::ast::{Bool, Int};

#[derive(Clone)]
struct Path<'tcx> {
    vm: VmExecutor<'tcx>,
    callers: Vec<(FrameState<'tcx>, Local, BasicBlock)>,
    calls: Vec<(Vec<Int>, Int)>,
    remainders: Vec<(Int, Int, Int)>,
}

// Unevaluated constants can introduce hidden calls, and pointers and aggregates
// can carry effects. Only scalar operands and checked arithmetic pairs enter.
fn scalar(op: &Operand<'_>) -> bool {
    match op {
        Operand::Copy(_) | Operand::Move(_) => true,
        Operand::Constant(c) => {
            matches!(c.const_, Const::Val(..))
                && matches!(c.const_.ty().kind(), TyKind::Uint(_) | TyKind::Bool)
        }
        _ => false,
    }
}

fn term<'tcx>(vm: &VmExecutor<'tcx>, op: &Operand<'tcx>) -> Option<Int> {
    scalar(op).then(|| vm.value_of_operand(op).z3_term)
}

impl<'tcx> Path<'tcx> {
    fn statements(&mut self, body: &Body<'tcx>, block: BasicBlock) -> Option<()> {
        let vm = &mut self.vm;
        for stmt in &body.basic_blocks[block].statements {
            let StatementKind::Assign(assign) = &stmt.kind else {
                match stmt.kind {
                    StatementKind::StorageLive(_)
                    | StatementKind::StorageDead(_)
                    | StatementKind::ConstEvalCounter
                    | StatementKind::Nop => continue,
                    _ => return None,
                }
            };
            let (place, rhs) = &**assign;
            let dest = place.as_local()?;
            let mut rem = None;
            match rhs {
                Rvalue::Use(op, ..) if scalar(op) => {}
                Rvalue::BinaryOp(op, args) if scalar(&args.0) && scalar(&args.1) => match op {
                    BinOp::Rem | BinOp::Div => {
                        let divisor = term(vm, &args.1)?;
                        if !vm.path_implies_with(&divisor.gt(0), solver::check_range_probe) {
                            return None;
                        }
                        if *op == BinOp::Rem {
                            rem = Some((term(vm, &args.0)?, divisor));
                        }
                    }
                    BinOp::Eq
                    | BinOp::Ne
                    | BinOp::Lt
                    | BinOp::Le
                    | BinOp::Gt
                    | BinOp::Ge
                    | BinOp::Add
                    | BinOp::Sub
                    | BinOp::Mul
                    | BinOp::AddWithOverflow
                    | BinOp::SubWithOverflow
                    | BinOp::MulWithOverflow => {}
                    _ => return None,
                },
                _ => return None,
            }
            mir_rules::exec_statement(vm, stmt);
            if vm.path_state.diagnostics.is_unsupported() {
                return None;
            }
            if let Some((x, y)) = rem {
                let r = vm.local_value(dest)?.z3_term.clone();
                vm.push_path_constraint(r.ge(0));
                vm.push_path_constraint(r.lt(&y));
                self.remainders.push((x, y, r));
            }
        }
        Some(())
    }
}

fn scalar_locals<'tcx>(tcx: TyCtxt<'tcx>, body: &Body<'tcx>) -> bool {
    let ty = body.return_ty();
    body.local_decls.iter().all(|d| {
        d.ty == ty
            || d.ty == tcx.types.bool
            || matches!(d.ty.kind(), TyKind::Tuple(fields)
                if fields.len() == 2 && fields[0] == ty && fields[1] == tcx.types.bool)
    })
}

pub(super) fn collect<'tcx>(
    tcx: TyCtxt<'tcx>,
    id: DefId,
    body: &'tcx Body<'tcx>,
    ctfe: bool,
) -> Option<(Vec<Int>, Vec<ReturnPath>)> {
    let ty = body.return_ty();
    if !scalar_locals(tcx, body) {
        return None;
    }
    let mut vm = VmExecutor::new(tcx, id, Some(body), Default::default());
    let inputs: Vec<_> = body
        .args_iter()
        .map(|local| {
            let input = vm.fresh_integer_input("recursive_input", ty);
            vm.set_local(local, VmValue::new(input.clone(), ty));
            input
        })
        .collect();
    let mut decreasing: Vec<_> = (0..inputs.len()).collect();
    let mut work = vec![(
        START_BLOCK,
        Path {
            vm,
            callers: Vec::new(),
            calls: Vec::new(),
            remainders: Vec::new(),
        },
    )];
    let mut returns = Vec::new();
    let mut budget = PATH_LIMIT;
    while let Some((bb, mut path)) = work.pop() {
        budget = budget.checked_sub(1)?;
        if verify_budget_expired() {
            return None;
        }
        let body = path.vm.frame_body();
        path.statements(body, bb)?;
        let vm = &mut path.vm;
        let next = match &body.basic_blocks[bb].rapx_terminator().kind {
            TerminatorKind::Goto { target, .. } => *target,
            TerminatorKind::SwitchInt { discr, targets } => {
                let key = term(vm, discr)?;
                if targets.all_targets().len() > budget {
                    return None;
                }
                let mut other = Vec::new();
                for (v, target) in targets.iter() {
                    let mut branch = path.clone();
                    let test = key.eq(Int::from_u128(v));
                    branch.vm.push_path_constraint(test.clone());
                    work.push((target, branch));
                    other.push(test.not());
                }
                path.vm.push_path_constraint(Bool::and(&other));
                targets.otherwise()
            }
            TerminatorKind::Assert {
                cond,
                expected,
                target,
                ..
            } => {
                let ok = term(vm, cond)?.eq(u64::from(*expected));
                if !vm.path_implies_with(&ok, solver::check_range_probe) {
                    return None;
                }
                vm.push_path_constraint(ok);
                *target
            }
            TerminatorKind::Call {
                func,
                args,
                destination,
                target: Some(target),
                ..
            } => {
                let (callee, _) = func.const_fn_def()?;
                let dest = destination.as_local()?;
                let args: Vec<_> = args
                    .iter()
                    .map(|arg| term(vm, &arg.node))
                    .collect::<Option<_>>()?;
                if callee != id {
                    // A nested cycle avoiding the root needs its own induction.
                    if callee == vm.current_def_id()
                        || path
                            .callers
                            .iter()
                            .any(|(f, _, _)| f.current_def_id == callee)
                    {
                        return None;
                    }
                    let body = super::scalar_body(tcx, callee, ctfe)?;
                    if body.return_ty() != ty
                        || body.arg_count != args.len()
                        || !scalar_locals(tcx, body)
                    {
                        return None;
                    }
                    let caller = vm.enter_frame(
                        callee,
                        Some(InstantiatedBody {
                            body,
                            typing_owner: callee,
                        }),
                    );
                    path.callers.push((caller, dest, *target));
                    for (local, arg) in body.args_iter().zip(args) {
                        vm.set_local(local, VmValue::new(arg, ty));
                    }
                    work.push((START_BLOCK, path));
                    continue;
                }
                if args.len() != inputs.len() {
                    return None;
                }
                // One and the same unsigned parameter must strictly decrease
                // at every self call. No candidate facts justify termination.
                decreasing.retain(|&i| {
                    let smaller = Bool::and(&[args[i].ge(0), args[i].lt(&inputs[i])]);
                    vm.path_implies_with(&smaller, solver::check_range_probe)
                });
                if decreasing.is_empty() {
                    return None;
                }
                let result = vm.fresh_integer_input("induction_return", ty);
                vm.set_local(dest, VmValue::new(result.clone(), ty));
                path.calls.push((args, result));
                *target
            }
            TerminatorKind::Return => {
                let result = vm.local_value(RETURN_PLACE)?.z3_term.clone();
                if let Some((caller, dest, target)) = path.callers.pop() {
                    vm.path_state.current_frame = caller;
                    vm.set_local(dest, VmValue::new(result, ty));
                    work.push((target, path));
                    continue;
                }
                returns.push(ReturnPath {
                    result,
                    conditions: path.vm.path_state.constraints.assertions,
                    calls: path.calls,
                    remainders: path.remainders,
                });
                continue;
            }
            _ => return None,
        };
        work.push((next, path));
    }
    (returns.iter().any(|p| p.calls.is_empty()) && returns.iter().any(|p| !p.calls.is_empty()))
        .then_some((inputs, returns))
}
