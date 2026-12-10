//! Checkpoint-bound contract expression evaluation over symbolic VM values.

use crate::compat::MirTerminatorExt as _;
#[cfg(not(rapx_ty_kind_ref))]
use crate::compat::TyKindRef as _;
use crate::contract::{ContractExpr, ContractProjection, PlaceBase};
use crate::util::mir_utils;
use crate::verify::checkpoint::Checkpoint;
use rustc_hir::def_id::DefId;
use rustc_middle::{
    mir::{Local, Operand, Place, TerminatorKind},
    ty::{GenericArgKind, Ty, TyKind},
};
use z3::ast::{Ast, Int};

use crate::vm::state::{VmExecutor, VmValue};
use crate::vm::u128_term;

impl<'z3, 'tcx> VmExecutor<'z3, 'tcx> {
    pub(crate) fn eval_contract_tree(
        &self,
        expr: &ContractExpr<'tcx>,
        checkpoint: Option<&Checkpoint<'tcx>>,
    ) -> Option<Int<'z3>> {
        match expr {
            ContractExpr::Const(value) => Some(u128_term(self.z3_ctx, *value)),
            ContractExpr::Binary { op, lhs, rhs } => {
                let left = self.eval_contract_tree(lhs, checkpoint)?;
                let right = self.eval_contract_tree(rhs, checkpoint)?;
                self.contract_binary_term(*op, &left, &right)
            }
            ContractExpr::Unary { op, expr } => {
                let value = self.eval_contract_tree(expr, checkpoint)?;
                Some(self.contract_unary_term(*op, &value))
            }
            ContractExpr::If {
                cond,
                then_expr,
                else_expr,
            } => {
                let left = self.eval_contract_tree(&cond.lhs, checkpoint)?;
                let right = self.eval_contract_tree(&cond.rhs, checkpoint)?;
                let condition = self.contract_relop_bool(cond.op, &left, &right);
                match condition.simplify().as_bool() {
                    Some(true) => self.eval_contract_tree(then_expr, checkpoint),
                    Some(false) => self.eval_contract_tree(else_expr, checkpoint),
                    None => {
                        let then_value = self.eval_contract_tree(then_expr, checkpoint)?;
                        let else_value = self.eval_contract_tree(else_expr, checkpoint)?;
                        Some(condition.ite(&then_value, &else_value))
                    }
                }
            }
            _ => self.eval_contract_expr_check_leaf(checkpoint, expr),
        }
    }

    pub(crate) fn instantiate_callsite_ty(
        &self,
        checkpoint: &Checkpoint<'tcx>,
        ty: Ty<'tcx>,
    ) -> Ty<'tcx> {
        let TyKind::Param(param) = ty.kind() else {
            return ty;
        };
        if checkpoint.callee.is_none() {
            return ty;
        };

        let body = self.frame_body();
        let terminator = &body.basic_blocks[checkpoint.block].rapx_terminator();
        let TerminatorKind::Call { func, .. } = &terminator.kind else {
            return ty;
        };
        let Operand::Constant(func_constant) = func else {
            return ty;
        };
        let TyKind::FnDef(_, args) = func_constant.const_.ty().kind_ref() else {
            return ty;
        };
        let Some(arg) = args.skip_binder().get(param.index as usize) else {
            return ty;
        };
        match arg.kind() {
            GenericArgKind::Type(actual_ty) => actual_ty,
            _ => ty,
        }
    }

    fn instantiate_callsite_const(
        &self,
        checkpoint: &Checkpoint<'tcx>,
        index: u32,
    ) -> Option<Int<'z3>> {
        let body = self.frame_body();
        let terminator = &body.basic_blocks[checkpoint.block].rapx_terminator();
        let TerminatorKind::Call { func, .. } = &terminator.kind else {
            return None;
        };
        let Operand::Constant(func_constant) = func else {
            return None;
        };
        let TyKind::FnDef(callee_def_id, args) = func_constant.const_.ty().kind_ref() else {
            return None;
        };
        let arg = args.skip_binder().get(index as usize)?;
        match arg.kind() {
            GenericArgKind::Const(actual_const) => {
                let value = actual_const
                    .try_to_target_usize(self.tcx)
                    .or_else(|| mir_utils::const_int_from_debug(&format!("{actual_const:?}")));
                let param = self
                    .tcx
                    .generics_of(*callee_def_id)
                    .param_at(index as usize, self.tcx);
                let param_ty = self.tcx.type_of(param.def_id).instantiate_identity();
                let param_ty = param_ty.skip_norm_wip();
                Some(match value {
                    Some(value) => self.int(value),
                    None => Int::new_const(
                        self.z3_ctx,
                        format!(
                            "const_{:?}",
                            rustc_middle::mir::Const::Ty(param_ty, actual_const)
                        ),
                    ),
                })
            }
            _ => None,
        }
    }

    fn is_caller_type_param(&self, ty: Ty<'tcx>) -> bool {
        let TyKind::Param(param_ty) = ty.kind() else {
            return false;
        };
        let generics = self.tcx.generics_of(self.current_def_id());
        generics.own_params.iter().any(|p| {
            matches!(p.kind, rustc_middle::ty::GenericParamDefKind::Type { .. })
                && p.name == param_ty.name
        })
    }

    fn eval_contract_method_call(
        &self,
        receiver: &ContractExpr<'tcx>,
        method: DefId,
        args: &[ContractExpr<'tcx>],
        checkpoint: Option<&Checkpoint<'tcx>>,
    ) -> Option<Int<'z3>> {
        let value = self.eval_contract_expr_to_value(checkpoint, receiver)?;
        let local = match receiver {
            ContractExpr::Place(cp) => match cp.base {
                PlaceBase::Arg(index) => checkpoint
                    .and_then(|ck| ck.args.get(index))
                    .and_then(|operand| operand.place())
                    .map(|place| place.local),
                PlaceBase::Local(index) => Some(Local::from_usize(index)),
                PlaceBase::Return => Some(Local::from_usize(0)),
            },
            _ => None,
        };
        let args = args
            .iter()
            .map(|arg| self.eval_contract_tree(arg, checkpoint))
            .collect::<Option<Vec<_>>>()?;
        self.eval_contract_method(method, value, local, args)
    }
    fn eval_contract_expr_check_leaf(
        &self,
        checkpoint: Option<&Checkpoint<'tcx>>,
        expr: &ContractExpr<'tcx>,
    ) -> Option<Int<'z3>> {
        match expr {
            ContractExpr::SizeOf(ty) => {
                // A callee's type parameter takes the caller's type at this call.
                let ty = match checkpoint {
                    Some(ck)
                        if ck.callee.is_some()
                            && matches!(ty.kind(), TyKind::Param(_))
                            && !self.is_caller_type_param(*ty) =>
                    {
                        self.instantiate_callsite_ty(ck, *ty)
                    }
                    _ => *ty,
                };
                Some(self.contract_size_of(ty))
            }
            ContractExpr::AlignOf(ty) => {
                let align = self.align_of_ty(*ty);
                if align > 0 {
                    Some(self.int(align.max(1)))
                } else {
                    Some(self.int(0))
                }
            }
            ContractExpr::StrongRefCount { ptr, field_path } => {
                let checkpoint = checkpoint?;
                let owner_ty = crate::util::name::get_adt_self_ty(self.tcx, checkpoint.callee?)?;
                let value = self.eval_contract_expr_to_value(Some(checkpoint), ptr)?;
                let value = self.resolve_pointer_provenance(value);
                self.strong_ref_count_at(&value, owner_ty, field_path)
            }
            ContractExpr::RcOwnerCount { ptr, owner } => {
                let checkpoint = checkpoint?;
                let value = self.eval_contract_expr_to_value(Some(checkpoint), ptr)?;
                let value = self.resolve_pointer_provenance(value);
                self.rc_owner_count(&value, *owner)
            }
            ContractExpr::Place(cp) => self.eval_contract_place(checkpoint, cp),
            ContractExpr::Len(inner, method) => {
                let val = self.eval_contract_expr_to_value(checkpoint, inner)?;
                if let Some(method) = method {
                    let local = match &**inner {
                        ContractExpr::Place(cp) if cp.projections.is_empty() => match cp.base {
                            PlaceBase::Return => Some(Local::from_usize(0)),
                            PlaceBase::Local(n) => Some(Local::from_usize(n)),
                            PlaceBase::Arg(n) => checkpoint
                                .and_then(|ck| ck.args.get(n))
                                .and_then(|op| op.place())
                                .map(|place| place.local),
                        },
                        _ => None,
                    };
                    if let Some(result) = self.cached_method_result(*method, &val).or_else(|| {
                        self.eval_contract_method(*method, val.clone(), local, Vec::new())
                    }) {
                        return Some(result);
                    }
                }
                if let Some(ck) = checkpoint
                    && let Some(term) = self.try_iter_len_from_fields(ck, inner)
                {
                    return Some(term);
                }
                if self.is_local_adt_receiver(&val) {
                    return None;
                }
                self.len_from_value(&val)
            }
            ContractExpr::MethodCall {
                receiver,
                method,
                args,
            } => self.eval_contract_method_call(receiver, *method, args, checkpoint),
            ContractExpr::IsEmpty(inner, method) => {
                let method = (*method)?;
                let receiver = self.eval_contract_expr_to_value(checkpoint, inner)?;
                self.cached_method_result(method, &receiver)
            }
            ContractExpr::ConstParam { index, .. } => match checkpoint {
                Some(checkpoint) => self.instantiate_callsite_const(checkpoint, *index),
                None => self.symbolic_const_generic(*index).map(|(term, _)| term),
            },
            _ => None,
        }
    }

    pub(crate) fn eval_contract_expr_to_value(
        &self,
        checkpoint: Option<&Checkpoint<'tcx>>,
        expr: &ContractExpr<'tcx>,
    ) -> Option<VmValue<'z3, 'tcx>> {
        match expr {
            ContractExpr::Place(cp) => {
                if cp
                    .projections
                    .iter()
                    .any(|projection| matches!(projection, ContractProjection::Downcast { .. }))
                {
                    let args = checkpoint.map_or(&[][..], |ck| ck.args.as_slice());
                    return self.callsite_contract_place_value(args, cp);
                }
                if cp.projections.is_empty() {
                    return match cp.base {
                        PlaceBase::Return => self.local_value(Local::from_usize(0)).cloned(),
                        PlaceBase::Arg(n) => {
                            checkpoint?.args.get(n).map(|op| self.value_of_operand(op))
                        }
                        PlaceBase::Local(n) => {
                            let ck = checkpoint?;
                            if let Some(op) = self.callsite_operand_for_local(ck, n) {
                                return Some(self.value_of_operand(op));
                            }
                            self.local_value(Local::from_usize(n)).cloned()
                        }
                    };
                }
                let base_local = match cp.base {
                    PlaceBase::Return => Local::from_usize(0),
                    PlaceBase::Arg(n) => {
                        let op = checkpoint?.args.get(n)?;
                        match op {
                            Operand::Copy(p) | Operand::Move(p) => p.local,
                            _ => return None,
                        }
                    }
                    PlaceBase::Local(n) => Local::from_usize(n),
                };
                let field_path = cp.plain_field_path()?;
                self.field_value(base_local, &field_path).cloned()
            }
            _ => None,
        }
    }

    fn eval_contract_place(
        &self,
        checkpoint: Option<&Checkpoint<'tcx>>,
        cp: &crate::contract::ContractPlace,
    ) -> Option<Int<'z3>> {
        if cp
            .projections
            .iter()
            .any(|projection| matches!(projection, ContractProjection::Downcast { .. }))
        {
            let args = checkpoint.map_or(&[][..], |ck| ck.args.as_slice());
            return self
                .callsite_contract_place_value(args, cp)
                .map(|value| value.z3_term);
        }
        let field_path = cp.plain_field_path()?;

        let base_local: Option<Local> = match cp.base {
            PlaceBase::Return => Some(Local::from_usize(0)),
            PlaceBase::Arg(n) => {
                if field_path.is_empty() {
                    return checkpoint.and_then(|ck| {
                        let op = ck.args.get(n)?;
                        self.eval_contract_operand(op)
                    });
                }
                checkpoint
                    .and_then(|ck| ck.args.get(n))
                    .and_then(|op| match op {
                        Operand::Copy(p) | Operand::Move(p) => Some(p.local),
                        _ => None,
                    })
            }
            PlaceBase::Local(n) => {
                if field_path.is_empty()
                    && let Some(ck) = checkpoint
                    && let Some(op) = self.callsite_operand_for_local(ck, n)
                    && let Some(v) = self.eval_contract_operand(op)
                {
                    return Some(v);
                }
                Some(Local::from_usize(n))
            }
        };

        let local = base_local?;
        if field_path.is_empty() {
            self.local_value(local).map(|v| v.z3_term.clone())
        } else {
            self.field_value(local, &field_path)
                .map(|v| v.z3_term.clone())
        }
    }

    fn eval_contract_operand(&self, op: &Operand<'tcx>) -> Option<Int<'z3>> {
        match op {
            Operand::Constant(c) => {
                let const_text = format!("{:?}", c.const_);
                let typing_env = rustc_middle::ty::TypingEnv::fully_monomorphized();
                if let Ok(val) = c.const_.eval(self.tcx, typing_env, rustc_span::DUMMY_SP)
                    && let Some(scalar) = val.try_to_scalar_int()
                {
                    let bits = scalar.to_bits(scalar.size());
                    if bits != 0
                        || !(const_text.contains("AlignOf")
                            || const_text.contains("SizeOf")
                            || const_text.contains("min_align_of")
                            || const_text.contains("min_size_of"))
                    {
                        return self.scalar_bits_term(c.const_.ty(), bits);
                    }
                }
                Some(
                    mir_utils::const_int_from_debug(&const_text)
                        .map(|v| self.int(v))
                        .unwrap_or_else(|| {
                            Int::new_const(self.z3_ctx, format!("const_{:?}", c.const_))
                        }),
                )
            }
            Operand::Copy(p) | Operand::Move(p) if p.projection.is_empty() => {
                self.local_value(p.local).map(|v| v.z3_term.clone())
            }
            _ => None,
        }
    }

    fn try_iter_len_from_fields(
        &self,
        checkpoint: &Checkpoint<'tcx>,
        expr: &ContractExpr<'tcx>,
    ) -> Option<Int<'z3>> {
        let ContractExpr::Place(cp) = expr else {
            return None;
        };
        let op: &Operand<'tcx> = match cp.base {
            PlaceBase::Arg(n) => checkpoint.args.get(n)?,
            PlaceBase::Local(n) => {
                let callee = checkpoint.callee?;
                let idx = mir_utils::callee_param_index_for_local(self.tcx, callee, n)?;
                checkpoint.args.get(idx)?
            }
            _ => return None,
        };
        let place: &Place<'tcx> = match op {
            Operand::Copy(p) | Operand::Move(p) => p,
            _ => return None,
        };
        let local = place.local;
        let local_val = self.local_value(local)?;
        if let Some(len) = self.std_slice_iter_len(local) {
            return Some(len);
        }
        let mut length = None;
        for (scan_local, scan_val) in self.all_local_values() {
            if scan_val.z3_term.simplify() != local_val.z3_term.simplify() {
                continue;
            }
            if let Some(len) = self.std_slice_iter_len(scan_local) {
                if length
                    .as_ref()
                    .is_some_and(|previous: &Int<'z3>| previous.simplify() != len.simplify())
                {
                    return None;
                }
                length = Some(len);
            }
        }
        length
    }
}
