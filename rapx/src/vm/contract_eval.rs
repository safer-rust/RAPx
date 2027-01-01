//! Contract expression evaluation over symbolic VM values.

use crate::compat::MirTerminatorExt as _;
#[cfg(not(rapx_ty_kind_ref))]
use crate::compat::TyKindRef as _;
use crate::contract::{BinOp, ContractExpr, ContractProjection, PlaceBase, UnaryOp};
use crate::util::mir_utils;
use crate::vm::query_context::QueryContext;
use rustc_hir::def_id::DefId;
use rustc_middle::{
    mir::{Local, NonDivergingIntrinsic, Operand, Place, StatementKind, TerminatorKind},
    ty::{GenericArgKind, Ty, TyKind},
};
use safety_tags::formula::MemoryLogic;
use z3::ast::{Ast, Int};

use crate::vm::integer::IntLayout;
use crate::vm::state::{VmExecutor, VmValue};
use crate::vm::u128_term;

impl<'tcx> VmExecutor<'tcx> {
    pub(crate) fn eval_contract_tree(
        &self,
        expr: &ContractExpr<'tcx>,
        query: Option<&QueryContext<'tcx>>,
    ) -> Option<Int> {
        self.eval_contract_tree_with_arithmetic(expr, query, false)
    }

    /// User-authored numeric predicates use Rust's integer width. Native
    /// safety contracts use mathematical arithmetic to express no-overflow
    /// requirements such as `self + rhs <= Self::MAX`.
    pub(crate) fn eval_user_numeric_contract_tree(
        &self,
        expr: &ContractExpr<'tcx>,
        query: Option<&QueryContext<'tcx>>,
    ) -> Option<Int> {
        self.eval_contract_tree_with_arithmetic(expr, query, true)
    }

    fn eval_contract_tree_with_arithmetic(
        &self,
        expr: &ContractExpr<'tcx>,
        query: Option<&QueryContext<'tcx>>,
        machine_arithmetic: bool,
    ) -> Option<Int> {
        match expr {
            ContractExpr::Const(value) => Some(u128_term(*value)),
            ContractExpr::Binary { op, lhs, rhs } => {
                let left =
                    self.eval_contract_tree_with_arithmetic(lhs, query, machine_arithmetic)?;
                let right =
                    self.eval_contract_tree_with_arithmetic(rhs, query, machine_arithmetic)?;
                if machine_arithmetic {
                    let layout = self.contract_binary_layout(lhs, rhs, query);
                    match (op, layout) {
                        (BinOp::Div | BinOp::Rem, None | Some(IntLayout { signed: true, .. })) => {
                            // Rust truncates toward zero. Both operators panic on
                            // MIN / -1 or a zero divisor, even in release builds.
                            if !self.path_implies(&right.eq(self.int(0)).not()) {
                                return None;
                            }
                            if let Some(ty) = layout
                                && !self.path_implies(
                                    &left
                                        .eq(ty.min())
                                        .implies(&right.eq(Int::from_i64(-1)).not()),
                                )
                            {
                                return None;
                            }
                            let (quotient, remainder) =
                                super::integer::signed_div_rem(&left, &right);
                            return Some(if *op == BinOp::Div {
                                quotient
                            } else {
                                remainder
                            });
                        }
                        (BinOp::Add | BinOp::Sub | BinOp::Mul, Some(layout)) => {
                            let raw = self.contract_binary_term(*op, &left, &right)?;
                            return Some(layout.wrap(&raw).simplify());
                        }
                        _ => {}
                    }
                }
                self.contract_binary_term(*op, &left, &right)
            }
            ContractExpr::Unary { op, expr } => {
                let value =
                    self.eval_contract_tree_with_arithmetic(expr, query, machine_arithmetic)?;
                if machine_arithmetic
                    && let Some(layout) = self.contract_expr_integer_layout(expr, query)
                {
                    return Some(
                        match op {
                            UnaryOp::Not => layout.bitnot(&value),
                            UnaryOp::Neg => layout.wrap(&self.contract_unary_term(*op, &value)),
                        }
                        .simplify(),
                    );
                }
                Some(self.contract_unary_term(*op, &value))
            }
            ContractExpr::If {
                cond,
                then_expr,
                else_expr,
            } => {
                let left =
                    self.eval_contract_tree_with_arithmetic(&cond.lhs, query, machine_arithmetic)?;
                let right =
                    self.eval_contract_tree_with_arithmetic(&cond.rhs, query, machine_arithmetic)?;
                let condition = crate::solver::numeric::compare(cond.op, &left, &right);
                match condition.simplify().as_bool() {
                    Some(true) => self.eval_contract_tree_with_arithmetic(
                        then_expr,
                        query,
                        machine_arithmetic,
                    ),
                    Some(false) => self.eval_contract_tree_with_arithmetic(
                        else_expr,
                        query,
                        machine_arithmetic,
                    ),
                    None => {
                        let evaluate = |guard, branch| {
                            let mut state = self.clone();
                            state.push_path_constraint(guard);
                            state.eval_contract_tree_with_arithmetic(
                                branch,
                                query,
                                machine_arithmetic,
                            )
                        };
                        let then_value = evaluate(condition.clone(), then_expr)?;
                        let else_value = evaluate(condition.not(), else_expr)?;
                        Some(condition.ite(&then_value, &else_value))
                    }
                }
            }
            _ if machine_arithmetic && query.is_none() => self.eval_contract_expr_simple_leaf(expr),
            _ => self.eval_contract_expr_check_leaf(query, expr),
        }
    }

    fn contract_binary_layout(
        &self,
        lhs: &ContractExpr<'tcx>,
        rhs: &ContractExpr<'tcx>,
        query: Option<&QueryContext<'tcx>>,
    ) -> Option<IntLayout> {
        match (
            self.contract_expr_integer_layout(lhs, query),
            self.contract_expr_integer_layout(rhs, query),
        ) {
            (Some(a), Some(b)) if a == b => Some(a),
            (Some(a), None) | (None, Some(a)) => Some(a),
            _ => None,
        }
    }

    fn contract_expr_integer_layout(
        &self,
        expr: &ContractExpr<'tcx>,
        query: Option<&QueryContext<'tcx>>,
    ) -> Option<IntLayout> {
        match expr {
            ContractExpr::Place(place) => {
                let value = match query {
                    Some(_) => self.eval_contract_expr_to_value(query, expr),
                    None => self.bound_contract_place_value(place),
                }?;
                self.integer_layout(value.ty)
            }
            ContractExpr::SizeOf(_) | ContractExpr::AlignOf(_) | ContractExpr::Len(..) => {
                self.integer_layout(self.tcx.types.usize)
            }
            ContractExpr::Binary { lhs, rhs, .. } => self.contract_binary_layout(lhs, rhs, query),
            ContractExpr::Unary { expr, .. } => self.contract_expr_integer_layout(expr, query),
            _ => None,
        }
    }

    pub(crate) fn instantiate_callsite_ty(
        &self,
        query: &QueryContext<'tcx>,
        ty: Ty<'tcx>,
    ) -> Ty<'tcx> {
        if !matches!(
            ty.kind(),
            TyKind::Param(_) | TyKind::Array(..) | TyKind::Slice(_)
        ) {
            return ty;
        };
        if query.callee.is_none() {
            return ty;
        };

        let body = self.frame_body();
        let block = &body.basic_blocks[query.block];
        // A lowered copy has no call terminator. Its two pointers share
        // the element type, available directly on the MIR operands.
        if let Some(stmt) = block.statements.get(query.stmt_index)
            && let StatementKind::Intrinsic(intrinsic) = &stmt.kind
            && let NonDivergingIntrinsic::CopyNonOverlapping(copy) = &**intrinsic
            && matches!(ty.kind(), TyKind::Param(_))
        {
            return mir_utils::pointee_ty(copy.src.ty(body, self.tcx)).unwrap_or(ty);
        }
        let terminator = &block.rapx_terminator();
        let TerminatorKind::Call { func, .. } = &terminator.kind else {
            return ty;
        };
        let Operand::Constant(func_constant) = func else {
            return ty;
        };
        let TyKind::FnDef(callee, args) = func_constant.const_.ty().kind_ref() else {
            return ty;
        };
        let args = args.skip_binder();
        // A sequence's element type is expressed in the callee's generic context.
        if let TyKind::Slice(elem) = ty.kind_ref()
            && query.callee == Some(*callee)
        {
            return Ty::new_slice(self.tcx, self.instantiate_callsite_ty(query, *elem));
        }
        // A missing or differently typed argument leaves the parameter symbolic.
        if let TyKind::Array(elem, len) = ty.kind_ref()
            && query.callee == Some(*callee)
        {
            let elem = self.instantiate_callsite_ty(query, *elem);
            let len = match len.kind() {
                rustc_middle::ty::ConstKind::Param(param) => args
                    .get(param.index as usize)
                    .and_then(|arg| arg.as_const())
                    .unwrap_or(*len),
                _ => *len,
            };
            return Ty::new_array_with_const_len(self.tcx, elem, len);
        }
        let TyKind::Param(param) = ty.kind() else {
            return ty;
        };
        let Some(arg) = args.get(param.index as usize) else {
            return ty;
        };
        match arg.kind() {
            GenericArgKind::Type(actual_ty) => actual_ty,
            _ => ty,
        }
    }

    fn instantiate_callsite_const(&self, query: &QueryContext<'tcx>, index: u32) -> Option<Int> {
        let body = self.frame_body();
        let terminator = &body.basic_blocks[query.block].rapx_terminator();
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
                let param = self
                    .tcx
                    .generics_of(*callee_def_id)
                    .param_at(index as usize, self.tcx);
                let param_ty = self.tcx.type_of(param.def_id).instantiate_identity();
                let param_ty = param_ty.skip_norm_wip();
                let constant = rustc_middle::mir::Const::Ty(param_ty, actual_const);
                Some(
                    mir_utils::eval_const_bits(self.tcx, self.current_def_id(), constant)
                        .and_then(|bits| self.scalar_bits_term(param_ty, bits))
                        .unwrap_or_else(|| Int::new_const(format!("const_{constant:?}"))),
                )
            }
            _ => None,
        }
    }

    fn eval_contract_method_call(
        &self,
        receiver: &ContractExpr<'tcx>,
        method: DefId,
        args: &[ContractExpr<'tcx>],
        query: Option<&QueryContext<'tcx>>,
    ) -> Option<Int> {
        let value = self.eval_contract_expr_to_value(query, receiver)?;
        let local = match receiver {
            ContractExpr::Place(cp) => match cp.base {
                PlaceBase::Arg(index) => query
                    .and_then(|ck| ck.args.get(index))
                    .and_then(|operand| operand.place())
                    .map(|place| place.local),
                PlaceBase::Local(index) => Some(Local::from_usize(index)),
                PlaceBase::Return => Some(Local::from_usize(0)),
            },
            _ => None,
        };
        let args = self.contract_method_args(
            method,
            args,
            |arg| self.eval_contract_tree(arg, query),
            |arg| self.eval_contract_expr_to_value(query, arg),
        )?;
        self.eval_contract_method(method, value, local, args)
    }

    /// Resolve a layout operand in the contract's context. Callee generic
    /// arguments are positional, even when the caller uses the same names.
    pub(super) fn eval_layout_expr(
        &self,
        query: Option<&QueryContext<'tcx>>,
        expr: &ContractExpr<'tcx>,
    ) -> Option<Int> {
        let resolve = |ty| query.map_or(ty, |q| self.instantiate_callsite_ty(q, ty));
        match expr {
            ContractExpr::SizeOf(ty) => Some(self.size_sym_read(resolve(*ty))),
            ContractExpr::AlignOf(ty) => Some(self.align_sym_read(resolve(*ty))),
            _ => None,
        }
    }

    fn eval_contract_expr_check_leaf(
        &self,
        query: Option<&QueryContext<'tcx>>,
        expr: &ContractExpr<'tcx>,
    ) -> Option<Int> {
        match expr {
            ContractExpr::SizeOf(_) | ContractExpr::AlignOf(_) => {
                self.eval_layout_expr(query, expr)
            }
            ContractExpr::Memory { op, ptr } => {
                let pointer = self.eval_contract_expr_to_value(query, ptr)?;
                self.memory_operand(*op, &pointer)
            }
            ContractExpr::StrongRefCount { ptr, field_path } => {
                let query = query?;
                let callee = query.callee?;
                let owner_ty = crate::util::name::get_adt_self_ty(self.tcx, callee)?;
                let value = self.eval_contract_expr_to_value(Some(query), ptr)?;
                let value = self.resolve_pointer_provenance(value);
                self.strong_ref_count_at(&value, owner_ty, field_path)
            }
            ContractExpr::RcOwnerCount { ptr, owner } => {
                let query = query?;
                let value = self.eval_contract_expr_to_value(Some(query), ptr)?;
                let value = self.resolve_pointer_provenance(value);
                self.rc_owner_count(&value, *owner)
            }
            ContractExpr::Place(cp) => self.eval_contract_place(query, cp),
            ContractExpr::Len(inner, method) => {
                let val = self.eval_contract_expr_to_value(query, inner)?;
                if let Some(method) = method {
                    let local = match &**inner {
                        ContractExpr::Place(cp) if cp.projections.is_empty() => match cp.base {
                            PlaceBase::Return => Some(Local::from_usize(0)),
                            PlaceBase::Local(n) => Some(Local::from_usize(n)),
                            PlaceBase::Arg(n) => query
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
                if let Some(ck) = query
                    && let Some(term) = self.try_iter_len_from_fields(ck, inner)
                {
                    return Some(term);
                }
                self.contract_len(&val)
            }
            ContractExpr::MethodCall {
                receiver,
                method,
                args,
            } => self.eval_contract_method_call(receiver, *method, args, query),
            ContractExpr::IsEmpty(inner, method) => {
                let method = (*method)?;
                let receiver = self.eval_contract_expr_to_value(query, inner)?;
                self.cached_method_result(method, &receiver)
            }
            ContractExpr::ConstParam { index, .. } => match query {
                Some(query) => self.instantiate_callsite_const(query, *index),
                None => self.symbolic_const_generic(*index).map(|(term, _)| term),
            },
            _ => None,
        }
    }

    pub(crate) fn eval_contract_expr_to_value(
        &self,
        query: Option<&QueryContext<'tcx>>,
        expr: &ContractExpr<'tcx>,
    ) -> Option<VmValue<'tcx>> {
        match expr {
            ContractExpr::Place(cp) => {
                if cp
                    .projections
                    .iter()
                    .any(|projection| matches!(projection, ContractProjection::Downcast { .. }))
                {
                    let args = query.map_or(&[][..], |ck| ck.args.as_slice());
                    return self.callsite_contract_place_value(args, cp);
                }
                if cp.projections.is_empty() {
                    return match cp.base {
                        PlaceBase::Return => self.local_value(Local::from_usize(0)).cloned(),
                        PlaceBase::Arg(n) => query?.args.get(n).map(|op| self.value_of_operand(op)),
                        PlaceBase::Local(n) => {
                            let ck = query?;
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
                        let op = query?.args.get(n)?;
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
        query: Option<&QueryContext<'tcx>>,
        cp: &crate::contract::ContractPlace,
    ) -> Option<Int> {
        if cp
            .projections
            .iter()
            .any(|projection| matches!(projection, ContractProjection::Downcast { .. }))
        {
            let args = query.map_or(&[][..], |ck| ck.args.as_slice());
            return self
                .callsite_contract_place_value(args, cp)
                .map(|value| value.z3_term);
        }
        let field_path = cp.plain_field_path()?;

        let base_local: Option<Local> = match cp.base {
            PlaceBase::Return => Some(Local::from_usize(0)),
            PlaceBase::Arg(n) => {
                if field_path.is_empty() {
                    return query.and_then(|ck| {
                        let op = ck.args.get(n)?;
                        self.eval_contract_operand(op)
                    });
                }
                query.and_then(|ck| ck.args.get(n)).and_then(|op| match op {
                    Operand::Copy(p) | Operand::Move(p) => Some(p.local),
                    _ => None,
                })
            }
            PlaceBase::Local(n) => {
                if field_path.is_empty()
                    && let Some(ck) = query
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
            self.contract_field_term(local, &field_path)
        }
    }

    /// A field inside a transparent wrapper can be stored at the wrapper's
    /// path. Numeric expressions and memory counts must read the same term.
    pub(super) fn contract_field_term(&self, local: Local, path: &[usize]) -> Option<Int> {
        self.field_value(local, path)
            .map(|v| v.z3_term.clone())
            .or_else(|| {
                let alloc = self.local_alloc_id(local)?;
                let ty = self.frame_body().local_decls[local].ty;
                let field_ty = mir_utils::projected_field_ty(self.tcx, ty, path)?;
                self.load_transparent_field(alloc, ty, path, field_ty)
                    .map(|value| value.z3_term)
            })
    }

    fn eval_contract_operand(&self, op: &Operand<'tcx>) -> Option<Int> {
        match op {
            Operand::Constant(_) => Some(self.value_of_operand(op).z3_term),
            Operand::Copy(p) | Operand::Move(p) if p.projection.is_empty() => {
                self.local_value(p.local).map(|v| v.z3_term.clone())
            }
            _ => None,
        }
    }

    fn try_iter_len_from_fields(
        &self,
        query: &QueryContext<'tcx>,
        expr: &ContractExpr<'tcx>,
    ) -> Option<Int> {
        let ContractExpr::Place(cp) = expr else {
            return None;
        };
        let op: &Operand<'tcx> = match cp.base {
            PlaceBase::Arg(n) => query.args.get(n)?,
            PlaceBase::Local(n) => {
                let callee = query.callee?;
                let idx = mir_utils::callee_param_index_for_local(self.tcx, callee, n)?;
                query.args.get(idx)?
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
                    .is_some_and(|previous: &Int| previous.simplify() != len.simplify())
                {
                    return None;
                }
                length = Some(len);
            }
        }
        length
    }
}
