//! Shared helpers for the property checkers.
//!
//! Argument/place resolution (`target_value`, `eval_contract_expr`), the
//! `smt_check` "negate and prove" primitive, and size/byte-width utilities used
//! by every checker family.

#[cfg(not(rapx_ty_kind_ref))]
use crate::compat::TyKindRef as _;
use crate::contract::{ContractExpr, ContractPlace, ContractProjection, Property, PropertyArg};
use crate::def_ids::type_ids;
use crate::util::def_use::{PlaceBaseKey, PlaceKey};
use crate::verify::checkpoint::Checkpoint;
use crate::verify::proof_cache::PropertyCache;
use crate::verify::report::{CheckResult, UnknownReason};
use crate::vm::state::{VmExecutor, VmValue};
use rustc_abi::VariantIdx;
use rustc_middle::{
    mir::{Local, Operand, Rvalue, StatementKind},
    ty::{GenericArg, GenericArgKind, Ty, TyKind},
};
use z3::{
    SatResult, Solver,
    ast::{Ast, Bool, Int},
};

use super::PropertyChecker;

fn place_has_absent_variant<'z3, 'tcx>(
    vm: &VmExecutor<'z3, 'tcx>,
    checkpoint: &Checkpoint<'tcx>,
    place: &ContractPlace,
    cache: &PropertyCache<'z3>,
) -> bool {
    for (index, projection) in place.projections.iter().enumerate() {
        let ContractProjection::Downcast { variant_index, .. } = projection else {
            continue;
        };
        let mut container = place.clone();
        container.projections.truncate(index);
        let Some(value) = vm.callsite_contract_place_value(&checkpoint.args, &container) else {
            continue;
        };
        let TyKind::Adt(adt, _) = value.ty.kind_ref() else {
            continue;
        };
        if !adt.is_enum() {
            continue;
        }
        let Some(discr) = value.discriminant() else {
            continue;
        };
        let Some(target) =
            vm.variant_discriminant_term(value.ty, VariantIdx::from_usize(*variant_index))
        else {
            continue;
        };
        let condition = discr._eq(&target).not();
        let absent = *cache
            .absent_variants
            .borrow_mut()
            .entry(condition.clone())
            .or_insert_with(|| vm.path_implies(&condition));
        if absent {
            return true;
        }
    }
    false
}

fn expr_has_absent_variant<'z3, 'tcx>(
    vm: &VmExecutor<'z3, 'tcx>,
    checkpoint: &Checkpoint<'tcx>,
    expr: &ContractExpr<'tcx>,
    cache: &PropertyCache<'z3>,
) -> bool {
    match expr {
        ContractExpr::Place(place) => place_has_absent_variant(vm, checkpoint, place, cache),
        ContractExpr::Len(inner, _)
        | ContractExpr::IsEmpty(inner, _)
        | ContractExpr::Unary { expr: inner, .. }
        | ContractExpr::StrongRefCount { ptr: inner, .. }
        | ContractExpr::RcOwnerCount { ptr: inner, .. } => {
            expr_has_absent_variant(vm, checkpoint, inner, cache)
        }
        ContractExpr::IndexAccess { slice, index }
        | ContractExpr::Binary {
            lhs: slice,
            rhs: index,
            ..
        } => {
            expr_has_absent_variant(vm, checkpoint, slice, cache)
                || expr_has_absent_variant(vm, checkpoint, index, cache)
        }
        ContractExpr::MethodCall { receiver, args, .. } => {
            expr_has_absent_variant(vm, checkpoint, receiver, cache)
                || args
                    .iter()
                    .any(|arg| expr_has_absent_variant(vm, checkpoint, arg, cache))
        }
        // Conditional expressions select one branch; an absent variant in an
        // unselected branch does not make the whole expression vacuous.
        ContractExpr::If { .. } => false,
        _ => false,
    }
}

impl PropertyChecker {
    pub(super) fn target_value<'z3, 'tcx>(
        &self,
        vm_state: &VmExecutor<'z3, 'tcx>,
        checkpoint: &Checkpoint<'tcx>,
        property: &Property<'tcx>,
    ) -> Option<VmValue<'z3, 'tcx>> {
        vm_state.callsite_contract_target_value(&checkpoint.args, property)
    }

    /// An enum payload is vacuous for another variant; `iter()` keeps its element rule.
    pub(super) fn is_vacuous_projected_property<'z3, 'tcx>(
        &self,
        vm_state: &VmExecutor<'z3, 'tcx>,
        checkpoint: &Checkpoint<'tcx>,
        property: &Property<'tcx>,
        cache: &PropertyCache<'z3>,
    ) -> bool {
        if property.args().iter().any(|arg| match arg {
            PropertyArg::Expr(expr) | PropertyArg::ForEach(expr) => {
                expr_has_absent_variant(vm_state, checkpoint, expr, cache)
            }
            PropertyArg::Predicates(predicates) => predicates.iter().any(|pred| {
                expr_has_absent_variant(vm_state, checkpoint, &pred.lhs, cache)
                    || expr_has_absent_variant(vm_state, checkpoint, &pred.rhs, cache)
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
                .target_value(vm_state, checkpoint, property)
                .is_none_or(|value| value.provenance.is_none());
        }
        false
    }

    /// Whether `place` is null, in the vacuity sense of the `Null(p)` guard:
    /// true when the value provably equals 0, or carries no provenance and is
    /// not known non-null (e.g. an `Option::None` or an unmodeled value).  The
    /// implicit counterpart is [`Self::is_vacuous_projected_property`], which
    /// handles enum payloads and `iter()` projections without an explicit guard.
    pub(super) fn is_null<'z3, 'tcx>(
        &self,
        vm_state: &VmExecutor<'z3, 'tcx>,
        checkpoint: &Checkpoint<'tcx>,
        place: &ContractPlace,
    ) -> bool {
        let key = PlaceKey::from_contract_place(place);
        let local = match key.base {
            PlaceBaseKey::Local(n) => Local::from_usize(n),
            PlaceBaseKey::Arg(n) => checkpoint
                .args
                .get(n)
                .and_then(|op| match op {
                    Operand::Copy(place) | Operand::Move(place) => Some(place.local),
                    _ => None,
                })
                .unwrap_or(Local::from_usize(n + 1)),
            PlaceBaseKey::Return => Local::from_usize(0),
        };
        let val = if key.fields.is_empty() {
            vm_state.local_value(local).cloned()
        } else {
            vm_state.field_value(local, &key.fields).cloned()
        };
        match val {
            Some(v) => {
                // A pointer without a `non_null` fact is possibly null: either it
                // carries no provenance, or its provenance is an external
                // placeholder (a raw-pointer field/param), which does not imply
                // non-nullness.
                if !v.facts.non_null {
                    let possibly_null = match &v.provenance {
                        None => true,
                        Some(prov) => vm_state.alloc(prov.alloc_id).is_raw_storage(),
                    };
                    if possibly_null {
                        return true;
                    }
                }
                if let Some(term_zero) = v.z3_term.simplify().as_u64()
                    && term_zero == 0
                {
                    return true;
                }
                false
            }
            None => true,
        }
    }

    pub(super) fn smt_check<'z3>(
        &self,
        solver: &Solver<'z3>,
        condition: &Bool<'z3>,
    ) -> CheckResult {
        solver.push();
        solver.assert(condition);
        let r = match solver.check() {
            SatResult::Unsat => CheckResult::ProvedBySmt,
            SatResult::Sat => CheckResult::Failed,
            SatResult::Unknown => CheckResult::Unknown(UnknownReason::from_solver(&solver)),
        };
        solver.pop(1);
        r
    }

    /// Prove `goal_negated` is unsatisfiable under a case split on a *generic*
    /// element size `S`: the ZST branch (`S = 0`) and the non-ZST branch
    /// (`S ≥ 1`, where the `S` factor cancels).  Both branches must be UNSAT.
    /// `on_sat` is the result when either branch is satisfiable.
    pub(super) fn smt_check_size_split<'z3, 'tcx>(
        vm_state: &VmExecutor<'z3, 'tcx>,
        elem_size: &Int<'z3>,
        goal_negated: &Bool<'z3>,
        on_sat: CheckResult,
    ) -> CheckResult {
        let solver = Solver::new(vm_state.z3_ctx);

        solver.push();
        vm_state.assert_all(&solver);
        solver.assert(&elem_size._eq(&vm_state.int(0)));
        solver.assert(goal_negated);
        let r_zst = crate::vm::solver::check(&solver);
        let zst_reason = (r_zst == SatResult::Unknown).then(|| UnknownReason::from_solver(&solver));
        solver.pop(1);

        solver.push();
        vm_state.assert_all(&solver);
        solver.assert(&elem_size.ge(&vm_state.int(1)));
        solver.assert(goal_negated);
        let r_non_zst = if crate::vm::solver::prove_symbolic_division_bound(&solver, goal_negated) {
            SatResult::Unsat
        } else {
            crate::vm::solver::check(&solver)
        };
        let non_zst_reason =
            (r_non_zst == SatResult::Unknown).then(|| UnknownReason::from_solver(&solver));
        solver.pop(1);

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

    pub(super) fn resolve_arg_term<'z3, 'tcx>(
        &self,
        vm_state: &VmExecutor<'z3, 'tcx>,
        checkpoint: &Checkpoint<'tcx>,
        arg: &PropertyArg<'tcx>,
    ) -> Option<Int<'z3>> {
        match arg {
            PropertyArg::Expr(ContractExpr::Const(n))
            | PropertyArg::ForEach(ContractExpr::Const(n))
                if *n <= u64::MAX as u128 =>
            {
                Some(vm_state.int(*n as u64))
            }
            PropertyArg::Expr(ContractExpr::Place(cp))
            | PropertyArg::ForEach(ContractExpr::Place(cp)) => {
                vm_state.contract_place_term_at(checkpoint, cp)
            }
            PropertyArg::Expr(expr) | PropertyArg::ForEach(expr) => {
                self.eval_contract_expr(vm_state, Some(checkpoint), expr)
            }
            _ => None,
        }
    }

    /// Whether the element-count argument (defaulting to `args[2]`, the
    /// `[Target, Ty, Expr]` layout) evaluates to the constant `0`, making any
    /// InBound/Allocated byte-range check trivially satisfied.  `count_arg`
    /// overrides the index for two-argument forms like `Init(self, n)`.
    pub(super) fn count_is_zero<'z3, 'tcx>(
        &self,
        vm_state: &VmExecutor<'z3, 'tcx>,
        checkpoint: &Checkpoint<'tcx>,
        property: &Property<'tcx>,
        count_arg: usize,
    ) -> bool {
        property
            .args()
            .get(count_arg)
            .and_then(|a| self.resolve_arg_term(vm_state, checkpoint, a))
            .and_then(|ct| ct.as_u64())
            == Some(0)
    }

    pub(super) fn access_bytes<'z3, 'tcx>(
        &self,
        vm_state: &VmExecutor<'z3, 'tcx>,
        property: &Property<'tcx>,
        ty_arg: usize,
        count_arg: usize,
        checkpoint: &Checkpoint<'tcx>,
        value: &VmValue<'z3, 'tcx>,
    ) -> Int<'z3> {
        let required_ty = property
            .try_type_arg_at(ty_arg)
            .map(|ty| vm_state.instantiate_callsite_ty(checkpoint, ty));
        let count = property
            .args()
            .get(count_arg)
            .and_then(|arg| self.resolve_arg_term(vm_state, checkpoint, arg))
            .unwrap_or_else(|| vm_state.int(1));
        vm_state.access_bytes(value, required_ty, count)
    }

    pub(super) fn zst_guard<'z3, 'tcx>(
        &self,
        vm_state: &VmExecutor<'z3, 'tcx>,
        checkpoint: &Checkpoint<'tcx>,
        property: &Property<'tcx>,
    ) -> bool {
        let required_ty = property.try_type_arg_at(1);
        self.is_zst_type(vm_state, checkpoint, required_ty)
    }

    pub(super) fn is_zst_type<'z3, 'tcx>(
        &self,
        vm_state: &VmExecutor<'z3, 'tcx>,
        checkpoint: &Checkpoint<'tcx>,
        ty: Option<Ty<'tcx>>,
    ) -> bool {
        let ty = match ty {
            Some(t) => t,
            None => return false,
        };
        if self.is_concrete_zst(vm_state, ty) {
            return true;
        }
        let resolved = vm_state.instantiate_callsite_ty(checkpoint, ty);
        if resolved != ty {
            return self.is_concrete_zst(vm_state, resolved);
        }
        false
    }

    pub(super) fn is_concrete_zst<'z3, 'tcx>(
        &self,
        vm_state: &VmExecutor<'z3, 'tcx>,
        ty: Ty<'tcx>,
    ) -> bool {
        // An unknown layout is not a ZST: `[T; N]` may have any size.
        !self.is_generic_ty(ty) && vm_state.known_size_of_ty(ty) == Some(0)
    }

    pub(super) fn is_generic_ty<'tcx>(&self, ty: Ty<'tcx>) -> bool {
        matches!(
            ty.kind_ref(),
            TyKind::Param(_) | TyKind::Alias(..) | TyKind::Error(_)
        )
    }

    pub(super) fn resolve_ty_params<'z3, 'tcx>(
        &self,
        vm_state: &VmExecutor<'z3, 'tcx>,
        checkpoint: &Checkpoint<'tcx>,
        ty: Ty<'tcx>,
    ) -> Ty<'tcx> {
        match ty.kind_ref() {
            TyKind::Param(_) => vm_state.instantiate_callsite_ty(checkpoint, ty),
            TyKind::Adt(adt_def, substs) => {
                let mut changed = false;
                let resolved_substs: Vec<_> = substs
                    .iter()
                    .map(|arg| match arg.kind() {
                        GenericArgKind::Type(t) => {
                            let resolved = self.resolve_ty_params(vm_state, checkpoint, t);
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

    pub(super) fn eval_contract_expr<'z3, 'tcx>(
        &self,
        vm_state: &VmExecutor<'z3, 'tcx>,
        checkpoint: Option<&Checkpoint<'tcx>>,
        expr: &ContractExpr<'tcx>,
    ) -> Option<Int<'z3>> {
        vm_state.eval_contract_tree(expr, checkpoint)
    }

    pub(super) fn trace_value<'z3, 'tcx>(
        &self,
        vm_state: &VmExecutor<'z3, 'tcx>,
        op: &Operand<'tcx>,
    ) -> VmValue<'z3, 'tcx> {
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

/// Peel one level of smart-pointer indirection to the pointee type:
/// `Box<T>`/`Vec<T>`/`NonNull<T>`/`Rc<T>`/`CString` (matched by `DefId`), plus
/// raw pointers and references.  Used by `check_allocated` to discharge
/// `Allocated(p, Box<T>, n)` after provenance resolution has already penetrated
/// `p` (e.g. a `&mut ManuallyDrop<Box<T>>`) down to the `T` allocation: the
/// box's *pointee* is what actually occupies the allocation.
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
