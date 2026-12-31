//! Shared helpers for the property checkers.
//!
//! Argument/place resolution (`target_value`, `eval_contract_expr`), the
//! `smt_check` "negate and prove" primitive, and size/byte-width utilities used
//! by every checker family.

#[cfg(not(rapx_ty_kind_ref))]
use crate::compat::TyKindRef as _;
use crate::contract::{
    ContractExpr, ContractPlace, ContractProjection, Property, PropertyArg,
    place::{projected_ty, split_property_place},
    type_invariants::get_type_invariants_from_json,
};
use crate::def_ids::type_ids;
use crate::proof::cache::PropertyCache;
use crate::proof::result::{CheckResult, UnknownReason};
use crate::util::{def_use::PlaceKey, mir_utils};
use crate::vm::query_context::QueryContext;
use crate::vm::state::{AllocId, OffsetKind, VmExecutor, VmValue};
use rustc_middle::{
    mir::{Operand, Rvalue, StatementKind},
    ty::{GenericArg, GenericArgKind, Ty, TyKind},
};
use z3::{
    SatResult, Solver,
    ast::{Bool, Int},
};

use super::PropertyChecker;

/// The conditions that the enums on the way to `place` hold the variants that
/// it goes through, as far as the VM knows their discriminants.
pub(super) fn variant_conditions<'tcx>(
    vm: &VmExecutor<'tcx>,
    query: &QueryContext<'tcx>,
    place: &ContractPlace,
) -> Vec<Bool> {
    vm.contract_variant_conditions(&query.args, place)
        .into_iter()
        .flatten()
        .collect()
}

fn place_has_absent_variant<'tcx>(
    vm: &VmExecutor<'tcx>,
    query: &QueryContext<'tcx>,
    place: &ContractPlace,
    cache: &PropertyCache,
) -> bool {
    variant_conditions(vm, query, place)
        .into_iter()
        .any(|condition| {
            let absent = condition.not();
            *cache
                .absent_variants
                .borrow_mut()
                .entry(absent.clone())
                .or_insert_with(|| vm.path_implies_with(&absent, crate::solver::check_linear_first))
        })
}

fn expr_has_absent_variant<'tcx>(
    vm: &VmExecutor<'tcx>,
    query: &QueryContext<'tcx>,
    expr: &ContractExpr<'tcx>,
    cache: &PropertyCache,
) -> bool {
    match expr {
        ContractExpr::Place(place) => place_has_absent_variant(vm, query, place, cache),
        ContractExpr::Len(inner, _)
        | ContractExpr::IsEmpty(inner, _)
        | ContractExpr::Unary { expr: inner, .. }
        | ContractExpr::Memory { ptr: inner, .. }
        | ContractExpr::StrongRefCount { ptr: inner, .. }
        | ContractExpr::RcOwnerCount { ptr: inner, .. } => {
            expr_has_absent_variant(vm, query, inner, cache)
        }
        ContractExpr::IndexAccess { slice, index }
        | ContractExpr::Binary {
            lhs: slice,
            rhs: index,
            ..
        } => {
            expr_has_absent_variant(vm, query, slice, cache)
                || expr_has_absent_variant(vm, query, index, cache)
        }
        ContractExpr::MethodCall { receiver, args, .. } => {
            expr_has_absent_variant(vm, query, receiver, cache)
                || args
                    .iter()
                    .any(|arg| expr_has_absent_variant(vm, query, arg, cache))
        }
        // Conditional expressions select one branch; an absent variant in an
        // unselected branch does not make the whole expression vacuous.
        ContractExpr::If { .. } => false,
        _ => false,
    }
}

impl PropertyChecker {
    pub(super) fn target_value<'tcx>(
        &self,
        vm_state: &VmExecutor<'tcx>,
        query: &QueryContext<'tcx>,
        property: &Property<'tcx>,
    ) -> Option<VmValue<'tcx>> {
        vm_state.callsite_contract_target_value(&query.args, property)
    }

    /// An enum payload is vacuous for another variant; `iter()` keeps its element rule.
    pub(crate) fn is_vacuous_projected_property<'tcx>(
        &self,
        vm_state: &VmExecutor<'tcx>,
        query: &QueryContext<'tcx>,
        property: &Property<'tcx>,
        cache: &PropertyCache,
    ) -> bool {
        if property.args().iter().any(|arg| match arg {
            PropertyArg::Expr(expr) | PropertyArg::ForEach(expr) => {
                expr_has_absent_variant(vm_state, query, expr, cache)
            }
            PropertyArg::Predicates(predicates) => predicates.iter().any(|pred| {
                expr_has_absent_variant(vm_state, query, &pred.lhs, cache)
                    || expr_has_absent_variant(vm_state, query, &pred.rhs, cache)
            }),
            _ => false,
        }) {
            return true;
        }
        let Some(
            PropertyArg::Expr(ContractExpr::Place(cp))
            | PropertyArg::ForEach(ContractExpr::Place(cp)),
        ) = property.args().first()
        else {
            return false;
        };
        if cp
            .projections
            .iter()
            .any(|p| matches!(p, ContractProjection::ForEach))
        {
            return self
                .target_value(vm_state, query, property)
                .is_none_or(|value| value.provenance.is_none());
        }
        false
    }

    /// Whether `property` is a type invariant of a reference that this function
    /// received. Such a reference is valid by its type.
    pub(super) fn is_invariant_of_received_reference<'tcx>(
        &self,
        vm_state: &VmExecutor<'tcx>,
        property: &Property<'tcx>,
    ) -> bool {
        let Some((place, invariant)) = split_property_place(property) else {
            return false;
        };
        let key = PlaceKey::from_contract_place(&place);
        key.local().is_some_and(|local| {
            let tcx = vm_state.tcx;
            let local_ty = vm_state.frame_body().local_decls[local].ty;
            vm_state.is_received_reference(local, &key.fields)
                && projected_ty(tcx, local_ty, &place.projections).is_some_and(|ty| {
                    ty.is_ref()
                        && get_type_invariants_from_json(tcx, ty, place.base).contains(&invariant)
                })
        })
    }

    pub(super) fn smt_check(&self, solver: &Solver, condition: &Bool) -> CheckResult {
        crate::proof::query::check_negated(solver, condition)
    }

    /// A field is contained in its enclosing layout even when the container
    /// size is unknown. Check the access against the field's own extent.
    pub(super) fn field_size<'tcx>(vm: &VmExecutor<'tcx>, value: &VmValue<'tcx>) -> Option<Int> {
        if !matches!(
            value.provenance.as_ref()?.offset_kind,
            Some(OffsetKind::Field)
        ) {
            return None;
        }
        Some(
            mir_utils::pointee_ty(value.ty)
                .map(|ty| vm.size_sym_read(ty))
                .unwrap_or_else(|| vm.int(1)),
        )
    }

    /// Both Allocated and InBound use the same layout case split. The caller
    /// supplies the ordinary solver so index-specific constraints stay local.
    pub(super) fn check_byte_range(
        vm: &VmExecutor<'_>,
        id: AllocId,
        access: &Int,
        negated: &Bool,
        ordinary_solver: impl FnOnce() -> Solver,
    ) -> CheckResult {
        let alloc = vm.alloc(id);
        // Missing layout facts can make a generic byte inequality satisfiable
        // without establishing a concrete counterexample.
        let on_sat = if alloc
            .element_ty
            .as_ty()
            .is_some_and(|ty| matches!(ty.kind(), TyKind::Param(_)))
            && alloc.size.as_u64().is_none()
            && access.as_u64().is_none()
        {
            CheckResult::Unknown(UnknownReason::Unimplemented)
        } else {
            CheckResult::Failed
        };
        if let Some(width) = vm.generic_elem_size(id) {
            return Self::smt_check_size_split(vm, &width, negated, on_sat);
        }
        match crate::proof::query::check_negated(&ordinary_solver(), negated) {
            CheckResult::Failed => on_sat,
            result => result,
        }
    }

    /// Prove `goal_negated` is unsatisfiable under a case split on a *generic*
    /// element size `S`: the ZST branch (`S = 0`) and the non-ZST branch
    /// (`S ≥ 1`, where the `S` factor cancels).  Both branches must be UNSAT.
    /// `on_sat` is the result when either branch is satisfiable.
    pub(super) fn smt_check_size_split<'tcx>(
        vm_state: &VmExecutor<'tcx>,
        elem_size: &Int,
        goal_negated: &Bool,
        on_sat: CheckResult,
    ) -> CheckResult {
        let solver = Solver::new();

        solver.push();
        vm_state.assert_all(&solver);
        solver.assert(&elem_size.eq(&vm_state.int(0)));
        solver.assert(goal_negated);
        let r_zst = crate::solver::check(&solver);
        let zst_reason = (r_zst == SatResult::Unknown).then(|| UnknownReason::from_solver(&solver));
        solver.pop(1).expect("solver scope was pushed");

        solver.push();
        vm_state.assert_all(&solver);
        solver.assert(&elem_size.ge(&vm_state.int(1)));
        solver.assert(goal_negated);
        let r_non_zst = if crate::solver::prove_symbolic_division_bound(&solver, goal_negated) {
            SatResult::Unsat
        } else {
            crate::solver::check(&solver)
        };
        let non_zst_reason =
            (r_non_zst == SatResult::Unknown).then(|| UnknownReason::from_solver(&solver));
        solver.pop(1).expect("solver scope was pushed");

        match (r_zst, r_non_zst) {
            (SatResult::Unsat, SatResult::Unsat) => CheckResult::ProvedBySmt,
            (SatResult::Sat, _) | (_, SatResult::Sat) => on_sat,
            _ => CheckResult::Unknown(match (zst_reason, non_zst_reason) {
                (Some(left), Some(right)) => left.merge(right),
                (Some(reason), None) | (None, Some(reason)) => reason,
                (None, None) => unreachable!(),
            }),
        }
    }

    pub(super) fn resolve_arg_term<'tcx>(
        &self,
        vm_state: &VmExecutor<'tcx>,
        query: &QueryContext<'tcx>,
        arg: &PropertyArg<'tcx>,
    ) -> Option<Int> {
        self.resolve_operand_term(vm_state, query, arg.expr()?)
    }

    pub(super) fn resolve_operand_term<'tcx>(
        &self,
        vm_state: &VmExecutor<'tcx>,
        query: &QueryContext<'tcx>,
        expr: &ContractExpr<'tcx>,
    ) -> Option<Int> {
        match expr {
            ContractExpr::Const(n) if *n <= u64::MAX as u128 => Some(vm_state.int(*n as u64)),
            ContractExpr::Place(cp) => vm_state.contract_place_term_at(query, cp),
            _ => self.eval_contract_expr(vm_state, Some(query), expr),
        }
    }

    pub(super) fn memory_access<'tcx>(
        &self,
        vm: &VmExecutor<'tcx>,
        query: &QueryContext<'tcx>,
        property: &Property<'tcx>,
    ) -> Option<(Option<Ty<'tcx>>, Int)> {
        let (ty, count) = property.memory_access(|arg| self.resolve_arg_term(vm, query, arg))?;
        Some((ty.map(|t| vm.instantiate_callsite_ty(query, t)), count))
    }

    pub(super) fn zst_guard<'tcx>(
        &self,
        vm_state: &VmExecutor<'tcx>,
        query: &QueryContext<'tcx>,
        property: &Property<'tcx>,
    ) -> bool {
        let required_ty = property.try_type_arg_at(1);
        self.is_zst_type(vm_state, query, required_ty)
    }

    pub(super) fn is_zst_type<'tcx>(
        &self,
        vm_state: &VmExecutor<'tcx>,
        query: &QueryContext<'tcx>,
        ty: Option<Ty<'tcx>>,
    ) -> bool {
        let ty = match ty {
            Some(t) => t,
            None => return false,
        };
        if self.is_concrete_zst(vm_state, ty) {
            return true;
        }
        let resolved = vm_state.instantiate_callsite_ty(query, ty);
        self.is_concrete_zst(vm_state, resolved)
            || vm_state.contract_type_size(resolved).is_some_and(|size| {
                size.as_u64().map_or_else(
                    || vm_state.path_implies(&size.eq(vm_state.int(0))),
                    |n| n == 0,
                )
            })
    }

    // Empty slice references have no backing storage obligation. Their
    // address must still pass the independent NonNull and Align checks.
    pub(super) fn empty_slice_storage<'tcx>(
        &self,
        vm: &VmExecutor<'tcx>,
        value: &VmValue<'tcx>,
    ) -> bool {
        let TyKind::Ref(_, target, _) = value.ty.kind() else {
            return false;
        };
        let TyKind::Slice(elem) = target.kind_ref() else {
            return false;
        };
        vm.contract_type_size(*elem)
            .is_some_and(|size| vm.path_implies(&size.eq(vm.int(0))))
            || vm
                .len_from_value(value)
                .is_some_and(|len| vm.path_implies(&len.eq(vm.int(0))))
    }

    pub(super) fn is_concrete_zst<'tcx>(&self, vm_state: &VmExecutor<'tcx>, ty: Ty<'tcx>) -> bool {
        // An unknown layout is not a ZST: `[T; N]` may have any size.
        !self.is_generic_ty(ty) && vm_state.known_size_of_ty(ty) == Some(0)
    }

    pub(super) fn is_generic_ty<'tcx>(&self, ty: Ty<'tcx>) -> bool {
        matches!(
            ty.kind_ref(),
            TyKind::Param(_) | TyKind::Alias(..) | TyKind::Error(_)
        )
    }

    pub(super) fn resolve_ty_params<'tcx>(
        &self,
        vm_state: &VmExecutor<'tcx>,
        query: &QueryContext<'tcx>,
        ty: Ty<'tcx>,
    ) -> Ty<'tcx> {
        match ty.kind_ref() {
            TyKind::Param(_) => vm_state.instantiate_callsite_ty(query, ty),
            TyKind::Adt(adt_def, substs) => {
                let mut changed = false;
                let resolved_substs: Vec<_> = substs
                    .iter()
                    .map(|arg| match arg.kind() {
                        GenericArgKind::Type(t) => {
                            let resolved = self.resolve_ty_params(vm_state, query, t);
                            if resolved != t {
                                changed = true;
                                GenericArg::from(resolved)
                            } else {
                                arg
                            }
                        }
                        _ => arg,
                    })
                    .collect();
                if changed {
                    Ty::new_adt(
                        vm_state.tcx,
                        *adt_def,
                        vm_state.tcx.mk_args(&resolved_substs),
                    )
                } else {
                    ty
                }
            }
            _ => ty,
        }
    }

    pub(super) fn eval_contract_expr<'tcx>(
        &self,
        vm_state: &VmExecutor<'tcx>,
        query: Option<&QueryContext<'tcx>>,
        expr: &ContractExpr<'tcx>,
    ) -> Option<Int> {
        vm_state.eval_contract_tree(expr, query)
    }

    pub(super) fn trace_value<'tcx>(
        &self,
        vm_state: &VmExecutor<'tcx>,
        op: &Operand<'tcx>,
    ) -> VmValue<'tcx> {
        let place = match op {
            Operand::Copy(p) | Operand::Move(p) => p,
            _ => return vm_state.value_of_operand(op),
        };
        if !place.projection.is_empty() {
            return vm_state.value_of_operand(op);
        }
        let local = place.local;
        if local.as_usize() <= vm_state.frame_body().arg_count {
            return vm_state.value_of_operand(op);
        }
        for block in vm_state.frame_body().basic_blocks.iter() {
            for stmt in &block.statements {
                if let StatementKind::Assign(assign) = &stmt.kind {
                    let (dest, rvalue) = &**assign;
                    if dest.local == local
                        && dest.projection.is_empty()
                        && let Rvalue::Use(src_op, ..) = rvalue
                    {
                        return self.trace_value(vm_state, src_op);
                    }
                }
            }
        }
        vm_state.value_of_operand(op)
    }
}

/// Unwrap `MaybeUninit<T>` to `T` (or `None` for any other type).  `MaybeUninit`
/// is `#[repr(transparent)]` over a union, so `MaybeUninit<T>` and `T` share
/// size and alignment.
pub(super) fn maybe_uninit_inner(ty: Ty<'_>) -> Option<Ty<'_>> {
    if let TyKind::Adt(adt_def, substs) = ty.kind_ref()
        && type_ids::is_maybe_uninit_type(adt_def.did())
        && let Some(inner) = substs.first().and_then(|s| s.as_type())
    {
        return Some(inner);
    }
    None
}

/// The pointee type tracked after resolving a smart pointer's heap allocation.
pub(super) fn smart_pointer_pointee(ty: Ty<'_>) -> Option<Ty<'_>> {
    match ty.kind_ref() {
        TyKind::RawPtr(e, _) | TyKind::Ref(_, e, _) => Some(*e),
        TyKind::Adt(adt, args) => {
            let did = adt.did();
            if type_ids::is_std_box(did)
                || type_ids::is_std_vec(did)
                || type_ids::is_std_nonnull(did)
                || type_ids::is_std_cstring(did)
                || type_ids::is_std_rc(did)
            {
                args.types().next()
            } else {
                None
            }
        }
        _ => None,
    }
}
