//! Checkers for memory-shape properties: `Align`, `NonNull`, `Allocated`,
//! `Init`, and `Alive`.
//!
//! These consume the VM's provenance/invariant facts (e.g. `align_n`,
//! `in_bounds`, `non_null`) with fast paths, falling back to SMT over
//! `value.z3_term` and allocation base/size.

use crate::analysis::dataflow::call_write;
#[cfg(not(rapx_ty_kind_ref))]
use crate::compat::TyKindRef as _;
use crate::contract::{
    PlaceBase, Property, PropertyArg, PropertyKind, is_static_lifetime_ident, place::projected_ty,
    type_invariants::has_owner_ptr_invariant,
};
use crate::def_ids::type_ids;
use crate::proof::result::{CheckResult, UnknownReason};
use crate::util::mir_utils;
use crate::vm::liveness::{
    fn_arg_ty, fn_return_region, fn_return_ty, region_outlives, region_outlives_implied,
};
use crate::vm::query_context::QueryContext;
use crate::vm::state::{AllocId, AllocKind, OffsetKind, ValueSource, VmExecutor, VmValue};
use rustc_hash::FxHashSet;
use rustc_middle::{
    mir::{Local, Operand, Rvalue, StatementKind},
    ty::{Region, TyKind},
};
use safety_tags::predicate::AddressPredicate;
use safety_tags::spec::{Alive, Allocated, Init};
use z3::{
    DeclKind, SatResult, Solver,
    ast::{Ast, Int},
};

use super::PropertyChecker;
use super::util::maybe_uninit_inner;

/// Prove divisibility from the expression tree of a pointer offset.
/// Unknown forms return false, so they continue to the SMT check.
fn multiple_of(term: &Int, divisor: u64, depth: usize) -> bool {
    if divisor == 0 {
        return false;
    }
    if let Some(n) = term.as_u64() {
        return n % divisor == 0;
    }
    if depth == 0 {
        return false;
    }
    let child = |index| term.nth_child(index).and_then(|ast| ast.as_int());
    match term.decl().kind() {
        DeclKind::Add | DeclKind::Sub => (0..term.num_children())
            .all(|i| child(i).is_some_and(|c| multiple_of(&c, divisor, depth - 1))),
        DeclKind::Mul => (0..term.num_children())
            .any(|i| child(i).is_some_and(|c| multiple_of(&c, divisor, depth - 1))),
        DeclKind::Uminus => child(0).is_some_and(|c| multiple_of(&c, divisor, depth - 1)),
        DeclKind::Ite => {
            child(1).is_some_and(|c| multiple_of(&c, divisor, depth - 1))
                && child(2).is_some_and(|c| multiple_of(&c, divisor, depth - 1))
        }
        _ => false,
    }
}

/// Remove operations that cannot change the residue modulo a concrete
/// alignment. In particular, a machine wrap modulo 2^N can introduce a
/// large and unnecessary coefficient into a much smaller alignment query.
fn alignment_operand(term: &Int, align: u64, depth: usize) -> Int {
    if depth == 0 {
        return term.clone();
    }

    if multiple_of(term, align, depth) {
        return Int::from_u64(0);
    }
    let child = |i| term.nth_child(i).and_then(|ast| ast.as_int());
    match term.decl().kind() {
        DeclKind::Mod => {
            if let (Some(value), Some(modulus)) = (child(0), child(1)) {
                let modulus = modulus.simplify();
                let divisor = Int::from_u64(align);
                if modulus.gt(&Int::from_u64(0)).simplify().as_bool() == Some(true)
                    && modulus.modulo(&divisor).simplify().as_u64() == Some(0)
                {
                    return alignment_operand(&value, align, depth - 1);
                }
            }
        }
        DeclKind::Add | DeclKind::Sub | DeclKind::Uminus => {
            let terms: Option<Vec<_>> = (0..term.num_children())
                .map(|i| child(i).map(|value| alignment_operand(&value, align, depth - 1)))
                .collect();
            if let Some(terms) = terms {
                let terms: Vec<_> = terms.iter().collect();
                return match term.decl().kind() {
                    DeclKind::Add => Int::add(&terms),
                    DeclKind::Sub => Int::sub(&terms),
                    _ => -terms[0].clone(),
                };
            }
        }
        _ => {}
    }
    term.clone()
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn alignment_rewrite_only_removes_compatible_moduli() {
        let x = Int::new_const("x");
        let four = Int::from_u64(4);
        let offset = Int::mul(&[&four, &Int::new_const("n")]);
        let sum = Int::add(&[&x, &offset]);
        let word_modulus = Int::from_u128(1 << 64);
        let wrapped = sum.modulo(&word_modulus);
        assert_eq!(alignment_operand(&wrapped, 4, 16).simplify(), x);

        let remainder = sum.modulo(&Int::from_u64(6));
        assert_eq!(alignment_operand(&remainder, 4, 16), remainder);
        let undefined_remainder = sum.modulo(&Int::from_u64(0));
        assert_eq!(
            alignment_operand(&undefined_remainder, 4, 16),
            undefined_remainder
        );
    }
}

impl PropertyChecker {
    // The VM has no descriptor table or temporal pin history. Only reject
    // provably invalid operands, retaining Unknown for missing evidence.
    pub(super) fn check_opened<'tcx>(
        &self,
        vm: &VmExecutor<'tcx>,
        query: &QueryContext<'tcx>,
        property: &Property<'tcx>,
    ) -> CheckResult {
        let evidence = self
            .target_value(vm, query, property)
            .filter(|fd| matches!(fd.ty.kind(), TyKind::Int(_)))
            .and_then(|fd| {
                safety_tags::spec::Opened::check(vm.path_implies(&fd.z3_term.lt(0)), None)
            });
        evidence.map_or(
            CheckResult::Unknown(UnknownReason::UnsupportedProperty),
            |ok| CheckResult::from_evidence(Some(ok)),
        )
    }

    pub(super) fn check_pinned<'tcx>(
        &self,
        vm: &VmExecutor<'tcx>,
        query: &QueryContext<'tcx>,
        property: &Property<'tcx>,
    ) -> CheckResult {
        let evidence = self
            .target_value(vm, query, property)
            .filter(|ptr| ptr.ty.is_raw_ptr())
            .and_then(|ptr| {
                safety_tags::spec::Pinned::check(vm.path_implies(&ptr.z3_term.eq(vm.int(0))), None)
            });
        evidence.map_or(
            CheckResult::Unknown(UnknownReason::UnsupportedProperty),
            |ok| CheckResult::from_evidence(Some(ok)),
        )
    }

    pub(super) fn check_address_predicate<'tcx>(
        &self,
        vm_state: &VmExecutor<'tcx>,
        query: &QueryContext<'tcx>,
        property: &Property<'tcx>,
        predicate: AddressPredicate,
    ) -> CheckResult {
        let Some(value) = self.target_value(vm_state, query, property) else {
            return CheckResult::Unknown(UnknownReason::Unimplemented);
        };
        if predicate == AddressPredicate::NON_ZERO
            && (value.facts.non_null
                || value.facts.in_bounds
                || value
                    .provenance
                    .as_ref()
                    .is_some_and(|prov| !vm_state.alloc(prov.alloc_id).is_raw_storage()))
        {
            return CheckResult::ProvedByRule;
        }
        if matches!(predicate, AddressPredicate::Address(_)) {
            // A reference produced by this dereference can share the pointer's
            // term. Asserting derived facts from it would prove its own premise.
            let local = Solver::new();
            vm_state.assert_path_constraints(&local);
            let condition = predicate
                .evaluate(vm_state, &value.z3_term, None)
                .expect("address comparisons need no layout");
            return self.smt_check(&local, &condition.not());
        }

        // Even a zero-sized type can require alignment greater than one.
        let align = match property.try_type_arg_at(1) {
            Some(ty) => {
                let mut resolved = vm_state.instantiate_callsite_ty(query, ty);
                // Generic MIR can name the pointee as a projection such as
                // `<I as SliceIndex<[T]>>::Output`. Use the pointee type of the
                // checked value instead, as `check_allocated` does.
                if matches!(resolved.kind(), TyKind::Alias(..)) {
                    resolved = mir_utils::pointee_ty(value.ty).unwrap_or(resolved);
                }
                // A projection that is still unresolved has no known alignment,
                // so it must not reach the checks below. Only an `Align` fact
                // that names it, such as a callee `ensures`, aligns the value.
                if matches!(resolved.kind(), TyKind::Alias(..)) {
                    return match (vm_state.cached_align(resolved), &value.facts.align_n) {
                        (Some(align), Some(known))
                            if predicate == AddressPredicate::ALIGNED
                                && vm_state.path_implies(&known.ge(align)) =>
                        {
                            CheckResult::ProvedBySmt
                        }
                        _ => CheckResult::Unknown(UnknownReason::Unimplemented),
                    };
                }
                vm_state.align_sym_read(resolved)
            }
            None => return CheckResult::Unknown(UnknownReason::Unimplemented),
        };
        if predicate != AddressPredicate::ALIGNED {
            return self.check_remainder(vm_state, &value, &align, predicate);
        }
        if align.simplify().as_u64() == Some(1) {
            return CheckResult::ProvedByRule;
        }
        // A pointer whose term is a known local's *stack address* is aligned to
        // that local's own type alignment, regardless of the value's provenance.
        // A borrow of a `Box`/`Vec` local (`&mut _1` / `&raw mut (*&mut _1)`)
        // carries the pointee's *heap* provenance, so the provenance-based
        // alignment below would compare against the pointee's alignment; the
        // pointer itself, however, is aligned to the stack slot's type
        // (`align_of::<Box<i32>>() = 8`).  Require a provenance so a pointer
        // local whose value fell back to its own stack-address default (and is
        // really some unaligned offset) is not mistaken for a stack borrow.
        if value.provenance.is_some()
            && let Some(local) = vm_state.find_local_by_address(&value.z3_term)
        {
            let local_ty = vm_state.frame_body().local_decls[local].ty;
            let local_align = vm_state.align_sym_read(local_ty);
            if let Some(local_align_u64) = local_align.simplify().as_u64()
                && local_align_u64 != 1
                && let Some(align_u64) = align.simplify().as_u64()
                && local_align_u64 >= align_u64
            {
                return CheckResult::ProvedByRule;
            }
        }
        // Symbolic fast-path: if the value is known to be at least `align`-aligned
        // (its effective alignment satisfies `align_n >= align`, both powers of
        // two), the check holds without a modulo query — Z3 cannot discharge
        // `% align_T == 0` for a symbolic divisor, but `align_n >= align` is a
        // linear inequality it *can* decide given the tracked bounds.
        //
        // For a field-offset pointer (`base + offset_of!(Container, field)`) the
        // effective alignment is the *field's* own type alignment, not the
        // container's.
        let effective_align_n = if value
            .provenance
            .as_ref()
            .is_some_and(|prov| matches!(prov.offset_kind, Some(OffsetKind::Field)))
        {
            mir_utils::pointee_ty(value.ty).map(|ty| vm_state.align_sym_read(ty))
        } else {
            value.facts.align_n.clone()
        };
        if let Some(known_align) = effective_align_n {
            if let (Some(known_u64), Some(align_u64)) =
                (known_align.simplify().as_u64(), align.simplify().as_u64())
                && known_u64 >= align_u64
            {
                return CheckResult::ProvedByRule;
            }
            let solver = Solver::new();
            solver.push();
            vm_state.assert_all(&solver);
            solver.assert(&known_align.lt(&align));
            let r = crate::solver::check(&solver);
            solver.pop(1).expect("solver scope was pushed");
            // `align_n` is only a *lower bound* on the value's alignment: even
            // when `align_n >= align` is satisfiable (not implied), the pointer
            // may still be `align`-aligned through a separate path condition
            // (e.g. `ptr.align_offset(align)` guarantees
            // `(ptr + off*elem) % align == 0`).  Fall through to the full
            // modulo query rather than reporting `Failed` prematurely.
            if matches!(r, SatResult::Unsat) {
                return CheckResult::ProvedBySmt;
            }
        }
        if let Some(prov) = &value.provenance
            && let Some(aligned_ty) = vm_state.content(prov.alloc_id).element_facts.aligned_ty
        {
            let fa = vm_state.align_sym_read(aligned_ty);
            if let (Some(fa_u64), Some(align_u64)) =
                (fa.simplify().as_u64(), align.simplify().as_u64())
                && fa_u64 >= align_u64
            {
                return CheckResult::ProvedByRule;
            }
        }
        if let Some(ref prov) = value.provenance {
            let alloc = vm_state.alloc(prov.alloc_id);
            // `MaybeUninit<T>` and T share alignment; an array has its
            // element's alignment. A live stack local carries that guarantee
            // even when the full generic layout is symbolic.
            if !alloc.is_raw_storage()
                && let Some(required) = align.simplify().as_u64()
                && let Some(local) = vm_state
                    .local_allocations()
                    .find_map(|(local, id)| (id == prov.alloc_id).then_some(local))
            {
                let mut local_ty = vm_state.frame_body().local_decls[local].ty;
                let mut peeled = false;
                loop {
                    if let Some(inner) = maybe_uninit_inner(local_ty) {
                        local_ty = inner;
                    } else if let TyKind::Array(elem, _) = local_ty.kind_ref() {
                        local_ty = *elem;
                    } else {
                        break;
                    }
                    peeled = true;
                }
                if peeled
                    && vm_state.align_of_ty(local_ty) >= required
                    && multiple_of(&prov.offset, required, 24)
                {
                    return CheckResult::ProvedByRule;
                }
            }
            let off_u64 = prov
                .offset
                .as_u64()
                .or_else(|| prov.offset.simplify().as_u64());
            if let (Some(off), Some(align_u64), Some(alloc_align_u64)) = (
                off_u64,
                align.simplify().as_u64(),
                alloc.align.simplify().as_u64(),
            ) && alloc_align_u64 >= align_u64
            {
                return if off % align_u64 == 0 {
                    CheckResult::ProvedByRule
                } else {
                    CheckResult::Failed
                };
            }
        }
        if let Some(ref prov) = value.provenance {
            let alloc = vm_state.alloc(prov.alloc_id);
            if let (Some(alloc_align_u64), Some(align_u64)) =
                (alloc.align.simplify().as_u64(), align.simplify().as_u64())
                && alloc_align_u64 < align_u64
                && let Some(off) = prov.offset.as_u64()
                && off % align_u64 != 0
            {
                return CheckResult::Failed;
            }
        }
        self.check_remainder(vm_state, &value, &align, predicate)
    }

    fn check_remainder<'tcx>(
        &self,
        vm_state: &VmExecutor<'tcx>,
        value: &VmValue<'tcx>,
        align_term: &Int,
        predicate: AddressPredicate,
    ) -> CheckResult {
        let local = Solver::new();
        local.push();
        if let Some(ref prov) = value.provenance {
            let alloc = vm_state.alloc(prov.alloc_id);
            local.assert(&value.z3_term.eq(&Int::add(&[&alloc.base, &prov.offset])));
            local.assert(&alloc.base.eq(&vm_state.int(0)).not());
            local.assert(&alloc.base.ge(&vm_state.int(0)));
            if alloc.align.simplify().as_u64() != Some(1) {
                local.assert(&alloc.base.rem(&alloc.align).eq(&vm_state.int(0)));
            }
        }
        if let ValueSource::ExposedAddress {
            address,
            provenance,
        } = &value.source
        {
            let alloc = vm_state.alloc(provenance.alloc_id);
            local.assert(&address.eq(&Int::add(&[&alloc.base, &provenance.offset])));
            local.assert(&alloc.base.ge(&vm_state.int(0)));
            local.assert(&alloc.base.eq(&vm_state.int(0)).not());
            if alloc.align.simplify().as_u64() != Some(1) {
                local.assert(&alloc.base.rem(&alloc.align).eq(&vm_state.int(0)));
            }
        }
        if let Some(known_align) = value.facts.align_n.as_ref() {
            local.assert(&value.z3_term.rem(known_align).eq(&vm_state.int(0)));
        }
        vm_state.assert_path_constraints(&local);
        let operand = match align_term.simplify().as_u64() {
            Some(required) if required.is_power_of_two() => {
                alignment_operand(&value.z3_term.simplify(), required, 16).simplify()
            }
            _ => value.z3_term.clone(),
        };
        let condition = predicate
            .evaluate(vm_state, &operand, Some(align_term))
            .expect("remainder has a resolved alignment");
        local.assert(condition.not());
        let r = match crate::solver::check(&local) {
            z3::SatResult::Sat
                if value.provenance.is_none()
                    && value.facts.align_n.is_none()
                    && !matches!(&value.source, ValueSource::ExposedAddress { .. })
                    && value.z3_term.simplify().as_u64().is_none() =>
            {
                CheckResult::Unknown(UnknownReason::Unimplemented)
            }
            z3::SatResult::Sat => CheckResult::Failed,
            z3::SatResult::Unsat => CheckResult::ProvedBySmt,
            z3::SatResult::Unknown => CheckResult::Unknown(UnknownReason::from_solver(&local)),
        };
        local.pop(1).expect("solver scope was pushed");
        if matches!(r, CheckResult::Failed) {
            rap_debug!(
                "align=Failed vterm={} align_n={:?} off={}",
                value.z3_term.to_string(),
                value.facts.align_n,
                value
                    .provenance
                    .as_ref()
                    .map(|p| p.offset.to_string())
                    .unwrap_or_default()
            );
        }
        r
    }

    pub(super) fn value_aligned_to<'tcx>(
        vm_state: &VmExecutor<'tcx>,
        value: &VmValue<'tcx>,
        align: u64,
    ) -> bool {
        if align <= 1 {
            return true;
        }
        if let Some(n) = value
            .facts
            .align_n
            .as_ref()
            .and_then(|n| n.simplify().as_u64())
            && n >= align
            && n % align == 0
        {
            return true;
        }
        let solver = Solver::new();
        solver.push();
        if let Some(ref prov) = value.provenance {
            let alloc = vm_state.alloc(prov.alloc_id);
            solver.assert(&value.z3_term.eq(&Int::add(&[&alloc.base, &prov.offset])));
            solver.assert(&alloc.base.ge(&vm_state.int(0)));
            if alloc.align.simplify().as_u64() != Some(1) {
                solver.assert(&alloc.base.rem(&alloc.align).eq(&vm_state.int(0)));
            }
        }
        vm_state.assert_path_constraints(&solver);
        let align_term = vm_state.int(align);
        solver.assert(&value.z3_term.rem(&align_term).eq(&vm_state.int(0)).not());
        let r = crate::solver::check(&solver) == SatResult::Unsat;
        solver.pop(1).expect("solver scope was pushed");
        r
    }

    pub(super) fn check_allocated<'tcx>(
        &self,
        vm_state: &VmExecutor<'tcx>,
        query: &QueryContext<'tcx>,
        property: &Property<'tcx>,
    ) -> CheckResult {
        let Some(value) = self.target_value(vm_state, query, property) else {
            return CheckResult::Unknown(UnknownReason::Unimplemented);
        };
        // Ordinary pointer accesses use the pointed-to allocation. The
        // ManuallyDrop model additionally checks the owner's backing storage.
        let value = if crate::def_ids::is_manually_drop_drop(vm_state.tcx, query.callee) {
            vm_state.resolve_pointer_provenance(value)
        } else {
            value
        };

        if value.provenance_alloc_id().is_some_and(|id| {
            let root = vm_state.root_alloc(id);
            vm_state.alloc(root).drop_may_free
                && !vm_state.has_available_transfer(root)
                && !vm_state.local_allocations().any(|(local, header)| {
                    let ty = vm_state.frame_body().local_decls[local].ty;
                    !vm_state.alloc(header).dead
                        && vm_state.container_ptr_field(ty).is_some_and(|path| {
                            has_owner_ptr_invariant(
                                vm_state.tcx,
                                ty,
                                &path,
                                PropertyKind::Allocated,
                            )
                        })
                        && vm_state
                            .container_data_alloc(header, ty)
                            .is_some_and(|data| vm_state.root_alloc(data) == root)
                })
        }) {
            return CheckResult::Unknown(UnknownReason::Unimplemented);
        }

        if self.zst_guard(vm_state, query, property) {
            return CheckResult::ProvedByRule;
        }
        if self.is_concrete_zst(vm_state, value.ty) {
            return CheckResult::ProvedByRule;
        }

        if self.count_is_zero(vm_state, query, property, 2) {
            return CheckResult::ProvedByRule;
        }

        let Some(alloc_id) = value.provenance_alloc_id() else {
            if value.facts.dangling {
                return CheckResult::Failed;
            }
            if crate::def_ids::is_manually_drop_drop(vm_state.tcx, query.callee) {
                return CheckResult::ProvedByRule;
            }
            if value.z3_term.simplify().as_u64() == Some(0) {
                return CheckResult::Failed;
            }
            if let ValueSource::ExternalStatic(def_id) = value.source {
                return CheckResult::Unknown(UnknownReason::UnsupportedMir(vec![format!(
                    "linked definition unavailable for extern static {}",
                    vm_state.tcx.def_path_str(def_id)
                )]));
            }
            if value.z3_term.to_string().contains("const_") {
                return CheckResult::Failed;
            }
            return CheckResult::Unknown(UnknownReason::Unimplemented);
        };

        if vm_state.allocation_is_dead(alloc_id) {
            if !vm_state.is_maybe_uninit_ptr(&value, alloc_id) {
                let is_param_ref = vm_state.resolve_origin(&value).is_some_and(|origin| {
                    origin.local.as_usize() <= vm_state.frame_body().arg_count
                        && origin.local != Local::from_usize(0)
                });
                if !is_param_ref {
                    return CheckResult::Failed;
                }
            }
        }

        let required_ty = property
            .args()
            .get(1)
            .and_then(|a| {
                if let PropertyArg::Ty(ty) = a {
                    Some(*ty)
                } else {
                    None
                }
            })
            .map(|ty| vm_state.instantiate_callsite_ty(query, ty));

        if let Some(required_ty) = required_ty.map(|ty| {
            if matches!(ty.kind(), TyKind::Alias(..)) {
                mir_utils::pointee_ty(value.ty).unwrap_or(ty)
            } else {
                ty
            }
        }) && property
            .args()
            .get(2)
            .and_then(|arg| self.resolve_arg_term(vm_state, query, arg))
            .is_none_or(|count| count.simplify().as_u64() == Some(1))
            && vm_state.has_bounded_object_span(alloc_id, &value, required_ty)
        {
            return CheckResult::ProvedByRule;
        }

        // `Allocated(container.iter(), T, n)` for_each: every element pointer
        // backs `>= n` `T` elements, so a pointer loaded from the container
        // (whose provenance names the container allocation) satisfies
        // `Allocated(cur, T, n)`.
        if let Some((t, n)) = &vm_state.content(alloc_id).element_facts.allocated {
            let resolved_t = vm_state.instantiate_callsite_ty(query, *t);
            if Some(resolved_t) == required_ty {
                let req_count = property
                    .args()
                    .get(2)
                    .and_then(|a| self.resolve_arg_term(vm_state, query, a));
                let count_ok = match (
                    n.simplify().as_u64(),
                    req_count.as_ref().and_then(|c| c.simplify().as_u64()),
                ) {
                    (Some(fact_n), Some(req_n)) => fact_n >= req_n,
                    _ => false,
                };
                if count_ok {
                    return CheckResult::ProvedByRule;
                }
            }
        }

        let alloc = vm_state.alloc(alloc_id);
        if let (Some(alloc_elem_ty), Some(req_ty)) = (alloc.element_ty.as_ty(), required_ty) {
            // `MaybeUninit<T>` is `#[repr(transparent)]` over a union, so it has
            // exactly the size/alignment of `T`.  An allocation of
            // `MaybeUninit<T>` is therefore a valid allocation of `T` (and vice
            // versa).  This lets `assume_init_ref`/`assume_init_mut`
            // (`&[MaybeUninit<T>]` → `&[T]`) and `assume_init_drop` discharge
            // `Allocated(p, T, n)` against the `MaybeUninit<T>` allocation whose
            // symbolic size would otherwise be a distinct constant.
            if maybe_uninit_inner(alloc_elem_ty) == Some(req_ty)
                || maybe_uninit_inner(req_ty) == Some(alloc_elem_ty)
            {
                return CheckResult::ProvedByRule;
            }
            // Cross-type generic fast-path: when allocation element type
            // and required type are both generic params (e.g. T vs U),
            // sizes are opaque. If the pointer is derived from the same
            // function's slice parameter, the byte-level layout is
            // compatible by Rust's type system.
            if matches!(
                (alloc_elem_ty.kind(), req_ty.kind()),
                (TyKind::Param(_), TyKind::Param(_))
            ) {
                return CheckResult::ProvedByRule;
            }
            // Smart-pointer indirection: `Allocated(slot, Box<T>, n)` after
            // provenance penetration (`&mut ManuallyDrop<Box<T>>` → the `T`
            // allocation) declares the wrapper type while the allocation holds
            // its pointee. Peeling the wrapper down to `T` discharges the check
            // (only when the declared type *wraps* the allocation element, so a
            // plain type mismatch still falls through to the size check).
            if req_ty != alloc_elem_ty {
                let mut peeled = req_ty;
                loop {
                    match super::util::smart_pointer_pointee(peeled) {
                        Some(inner) if inner != peeled => {
                            if inner == alloc_elem_ty {
                                return CheckResult::ProvedByRule;
                            }
                            peeled = inner;
                        }
                        _ => break,
                    }
                }
            }
        }

        // A live `&mut MaybeUninit<T>` (or `&MaybeUninit<T>`) reference points at
        // a `MaybeUninit<T>` whose size/alignment equal `T`'s (`#[repr(transparent)]`
        // over a union), so `Allocated(p, T, n)` holds regardless of the provenance
        // the VM recorded for an iterator-deref pointer (`array_try_from_fn_ext`).
        if let Some(req_ty) = required_ty {
            let val_pointee = mir_utils::pointee_ty(value.ty);
            if val_pointee.and_then(maybe_uninit_inner) == Some(req_ty)
                || maybe_uninit_inner(req_ty) == val_pointee
            {
                return CheckResult::ProvedByRule;
            }
        }

        let base = vm_state.allocation_base(alloc_id).clone();
        let size = vm_state.allocation_size(alloc_id).clone();

        let access = self.access_bytes(vm_state, property, 1, 2, query, &value);

        // A field-offset pointer (`byte_add(offset_of!())`) is allocated within
        // the *field* it addresses: the accessed range must fit in the field's
        // own size.  "The field lies inside its container" is a layout
        // invariant that needs no proof here (and the container's generic
        // layout may be unknown, e.g. `Option<T>`).
        if value
            .provenance
            .as_ref()
            .is_some_and(|prov| matches!(prov.offset_kind, Some(OffsetKind::Field)))
        {
            let field_size = mir_utils::pointee_ty(value.ty)
                .map(|ty| vm_state.size_sym_read(ty))
                .unwrap_or_else(|| vm_state.int(1));
            let solver = Solver::new();
            solver.push();
            vm_state.assert_all(&solver);
            solver.assert(
                &Allocated::covers(
                    vm_state,
                    &vm_state.int(0),
                    &field_size,
                    &vm_state.int(0),
                    &access,
                )
                .not(),
            );
            let r = match crate::solver::check(&solver) {
                SatResult::Unsat => CheckResult::ProvedBySmt,
                SatResult::Sat => CheckResult::Failed,
                _ => CheckResult::Unknown(UnknownReason::from_solver(&solver)),
            };
            solver.pop(1).expect("solver scope was pushed");
            return r;
        }

        // Unknown extent cannot establish coverage of the requested range.
        // Falling through with the sentinel as a numeric bound is also unsound.
        if vm_state.alloc(alloc_id).has_unbounded_size() {
            return if vm_state.has_bounded_range(alloc_id, &value.z3_term, &access) {
                CheckResult::ProvedBySmt
            } else {
                CheckResult::Unknown(UnknownReason::Unimplemented)
            };
        }

        if let (Some(off), Some(size_val), Some(access_val)) = (
            value
                .provenance
                .as_ref()
                .and_then(|p| p.offset.simplify().as_u64()),
            size.as_u64(),
            access.as_u64(),
        ) {
            if !Allocated::covers_at(size_val, off, access_val) {
                return CheckResult::Failed;
            }
            return CheckResult::ProvedByRule;
        }

        // Generic element type: both size and access use max(1) fallback,
        // making the check about element counts. When the pointer's offset
        // cannot be determined concretely, the byte-level inequality
        // "offset + count <= total_len" relies on facts (split_at, etc.)
        // that may not be in path conditions. Fall back to Unknown rather
        // than Failed for generic-element allocations.
        let alloc_elem_is_generic = vm_state
            .alloc(alloc_id)
            .element_ty
            .as_ty()
            .is_some_and(|ty| matches!(ty.kind(), TyKind::Param(_)));
        let elem_size = vm_state.generic_elem_size(alloc_id);
        if alloc_elem_is_generic && !size.as_u64().is_some() && !access.as_u64().is_some() {
            return Self::allocation_covers_access(
                vm_state,
                &value,
                &access,
                &base,
                &size,
                CheckResult::Unknown(UnknownReason::Unimplemented),
                elem_size.as_ref(),
            );
        }

        Self::allocation_covers_access(
            vm_state,
            &value,
            &access,
            &base,
            &size,
            CheckResult::Failed,
            elem_size.as_ref(),
        )
    }

    /// Prove that `value + access` fits within `[base, base + size)`.
    ///
    /// `on_sat` is the result when the overflow is satisfiable: `Failed` for
    /// concrete sizes, `Unknown` for generic-element allocations whose byte
    /// layout cannot be resolved.  `elem_size`, when present, is the *generic*
    /// element-size term: the check is then discharged by a case split on `S = 0`
    /// (ZST) vs `S ≥ 1` (non-ZST) rather than a single nonlinear query.
    fn allocation_covers_access<'tcx>(
        vm_state: &VmExecutor<'tcx>,
        value: &VmValue<'tcx>,
        access: &Int,
        base: &Int,
        size: &Int,
        on_sat: CheckResult,
        elem_size: Option<&Int>,
    ) -> CheckResult {
        let negated = Allocated::covers(vm_state, base, size, &value.z3_term, access).not();

        if let Some(s) = elem_size {
            return Self::smt_check_size_split(vm_state, s, &negated, on_sat);
        }

        let solver = Solver::new();
        solver.push();
        vm_state.assert_all(&solver);
        solver.assert(&negated);
        let r = match crate::solver::check(&solver) {
            SatResult::Unsat => CheckResult::ProvedBySmt,
            SatResult::Sat => on_sat,
            _ => CheckResult::Unknown(UnknownReason::from_solver(&solver)),
        };
        solver.pop(1).expect("solver scope was pushed");
        r
    }

    pub(super) fn check_init<'tcx>(
        &self,
        vm_state: &VmExecutor<'tcx>,
        query: &QueryContext<'tcx>,
        property: &Property<'tcx>,
    ) -> CheckResult {
        if self.zst_guard(vm_state, query, property) {
            return CheckResult::ProvedByRule;
        }
        let Some(value) = self.target_value(vm_state, query, property) else {
            return CheckResult::Unknown(UnknownReason::Unimplemented);
        };
        if self.is_concrete_zst(vm_state, value.ty) {
            return CheckResult::ProvedByRule;
        }

        if self.count_is_zero(vm_state, query, property, 2) {
            return CheckResult::ProvedByRule;
        }

        let contract_ty = property
            .try_type_arg_at(1)
            .map(|ty| vm_state.instantiate_callsite_ty(query, ty));
        if let Some(mut payload_ty) = contract_ty {
            // MaybeUninit accepts uninitialized contents. Arrays and slices
            // of it do too, while reading a pointer still needs a valid value.
            while let TyKind::Array(inner, _) | TyKind::Slice(inner) = payload_ty.kind_ref() {
                payload_ty = *inner;
            }
            if maybe_uninit_inner(payload_ty).is_some() {
                return CheckResult::ProvedByRule;
            }
        }

        let access = self.access_bytes(vm_state, property, 1, 2, query, &value);
        let requested_ty = contract_ty.and_then(|ty| {
            if !matches!(ty.kind(), TyKind::Param(_)) {
                return Some(ty);
            }
            if let TyKind::Adt(def, args) = value.ty.kind()
                && type_ids::is_maybe_uninit_type(def.did())
            {
                return args.first().and_then(|arg| arg.as_type());
            }
            mir_utils::pointee_ty(value.ty)
                .and_then(|pointee| match pointee.kind() {
                    TyKind::Adt(def, args) if type_ids::is_maybe_uninit_type(def.did()) => {
                        args.first().and_then(|arg| arg.as_type())
                    }
                    _ => Some(pointee),
                })
                .or(Some(ty))
        });

        if Self::ty_is_maybe_uninit(value.ty)
            && let Some(Operand::Copy(place) | Operand::Move(place)) = query.args.first()
            && let Some(id) = vm_state.local_alloc_id(place.local)
            && let TyKind::Adt(_, args) = value.ty.kind()
            && let Some(inner_ty) = args
                .first()
                .and_then(|arg| arg.as_type())
                .map(|ty| vm_state.instantiate_callsite_ty(query, ty))
            && requested_ty == Some(inner_ty)
        {
            let size = vm_state.size_of_ty(inner_ty) as usize;
            if size > 0 && size <= 4096 && (0..size).all(|offset| vm_state.is_byte_init(id, offset))
            {
                return CheckResult::ProvedByRule;
            }
        }
        if Self::ty_is_maybe_uninit(value.ty)
            && let Some(Operand::Copy(place) | Operand::Move(place)) = query.args.first()
            && self
                .trace_alloc_ids(vm_state, place.local)
                .iter()
                .any(|id| {
                    vm_state.content(*id).facts.inner_uninit
                        && vm_state.content(*id).facts.written_pointee_ty.is_none()
                })
        {
            return CheckResult::Failed;
        }
        if let Some(id) = value.provenance_alloc_id() {
            rap_debug!(
                "check_init: alloc={} init_set={} access={:?}",
                id.0,
                vm_state.content(id).facts.init,
                access.as_u64()
            );
            if vm_state.allocation_is_dead(id) {
                // `assume_init_drop` (and other MaybeUninit drop/read ops)
                // legitimately consume an initialized element from storage that
                // may be going out of scope; the `Init` requirement concerns
                // whether the element was written, not whether the allocation is
                // still live. Mirror the `check_allocated` exception.
                if !vm_state.is_maybe_uninit_ptr(&value, id) {
                    return CheckResult::Failed;
                }
            }
            if let Some(prov) = &value.provenance {
                let count = property.args().get(2).map_or_else(
                    || Some(vm_state.int(1)),
                    |arg| self.resolve_arg_term(vm_state, query, arg),
                );
                if let Some((ty, count)) = requested_ty.zip(count) {
                    if vm_state.initialized_prefix_covers(prov, ty, &count) {
                        return CheckResult::ProvedByRule;
                    }
                    // Other type views of a byte prefix still require Typed.
                    if prov.offset.simplify().as_u64() == Some(0)
                        && let Some((ty, len)) = &vm_state.content(id).copied_prefix
                        && *ty == vm_state.tcx.types.u8
                        && vm_state.path_implies(&z3::ast::Bool::and(&[
                            &count.ge(&vm_state.int(0)),
                            &access.le(len),
                        ]))
                    {
                        return CheckResult::ProvedByRule;
                    }
                }
            }
            let backing_maybe_uninit = vm_state
                .alloc(id)
                .element_ty
                .as_ty()
                .is_some_and(Self::ty_is_maybe_uninit);
            if backing_maybe_uninit
                && let Some(prov) = &value.provenance
                && prov.offset.simplify().as_u64() == Some(0)
                && vm_state.content(id).facts.written_pointee_ty.is_some()
                && vm_state.content(id).facts.written_pointee_ty
                    == requested_ty.or_else(|| mir_utils::pointee_ty(value.ty))
            {
                let count = property
                    .args()
                    .get(2)
                    .and_then(|arg| self.resolve_arg_term(vm_state, query, arg))
                    .unwrap_or_else(|| vm_state.int(1));
                if vm_state.path_implies(&count.le(&vm_state.int(1))) {
                    return CheckResult::ProvedByRule;
                }
            }
            let requires_field_evidence = vm_state.init_requires_field_evidence(id, requested_ty);
            if let Some(access_val) = access.as_u64()
                && access_val > 0
                && let Some(prov) = &value.provenance
            {
                if let Some(prov_off) = prov.offset.simplify().as_u64()
                    && let Ok(start) = usize::try_from(prov_off)
                    && let Ok(size) = usize::try_from(access_val)
                    && let Some(end) = start.checked_add(size)
                    && (start..end).all(|off| vm_state.is_byte_init(id, off))
                {
                    return CheckResult::ProvedByRule;
                }
                if let Some(ty) = requested_ty
                    && vm_state.initialized_maybe_uninit_elements_cover(prov, ty, access_val)
                {
                    return CheckResult::ProvedByRule;
                }
                if requires_field_evidence && vm_state.initialized_fields_cover(prov, access_val) {
                    return CheckResult::ProvedByRule;
                }
            }
            if vm_state.content(id).facts.init && !backing_maybe_uninit && !requires_field_evidence
            {
                let size = vm_state.allocation_size(id);
                if let (Some(access_val), Some(size_val)) = (access.as_u64(), size.as_u64()) {
                    // `size_val == 0` means the element type is generic
                    // (size unknown), so the required access can't exceed a
                    // meaningful allocation size; skip the bound check.
                    if size_val > 0 && access_val > size_val {
                        return CheckResult::Failed;
                    }
                }
                return CheckResult::ProvedByRule;
            }
            if requested_ty == Some(vm_state.tcx.types.u8)
                && let Some(prov) = &value.provenance
                && vm_state.initialized_scalar_covers(prov, &access)
            {
                return CheckResult::ProvedByRule;
            }
            if value.facts.init
                && !backing_maybe_uninit
                && value.facts.non_null
                && vm_state.is_value_aligned(&value)
                && matches!(value.ty.kind(), TyKind::RawPtr(..))
                && !vm_state.alloc(id).dead
                && call_write::write_target_arg(vm_state.tcx, query.callee).is_some_and(|arg| {
                    property
                        .target_place()
                        .is_some_and(|place| place.base == PlaceBase::Arg(arg))
                })
            {
                return CheckResult::ProvedByRule;
            }
            if let Some(prov) = &value.provenance
                && let Some(size) = vm_state.allocation_size(id).as_u64()
            {
                let checked_prefix = size.min(4096);
                if checked_prefix > 0
                    && (0..checked_prefix as usize).all(|off| vm_state.is_byte_init(id, off))
                    && vm_state.path_implies(&Init::prefix(
                        vm_state,
                        &vm_state.int(checked_prefix),
                        &prov.offset,
                        &access,
                    ))
                {
                    return CheckResult::ProvedByRule;
                }
            }
            return CheckResult::Failed;
        }
        if Self::ty_is_maybe_uninit(value.ty) {
            return CheckResult::Unknown(UnknownReason::Unimplemented);
        }
        if let Some(origin_op) = query.args.first() {
            let origin_val = vm_state.value_of_operand(origin_op);
            if let Some(prov) = &origin_val.provenance
                && vm_state.content(prov.alloc_id).facts.init
                && !vm_state.init_requires_field_evidence(prov.alloc_id, requested_ty)
            {
                let size = vm_state.allocation_size(prov.alloc_id);
                if let (Some(access_val), Some(size_val)) = (access.as_u64(), size.as_u64()) {
                    if access_val <= size_val {
                        return CheckResult::ProvedByRule;
                    }
                } else {
                    return CheckResult::ProvedByRule;
                }
            }
            if let Operand::Copy(place) | Operand::Move(place) = origin_op {
                for alloc_id in self.trace_alloc_ids(vm_state, place.local) {
                    if vm_state.content(alloc_id).facts.init
                        && !vm_state.init_requires_field_evidence(alloc_id, requested_ty)
                    {
                        let size = vm_state.allocation_size(alloc_id);
                        if let (Some(access_val), Some(size_val)) = (access.as_u64(), size.as_u64())
                        {
                            if access_val <= size_val {
                                return CheckResult::ProvedByRule;
                            }
                        } else {
                            return CheckResult::ProvedByRule;
                        }
                    }
                }
            }
            if let Operand::Copy(place) | Operand::Move(place) = origin_op {
                let allocs = self.trace_alloc_ids(vm_state, place.local);
                if !allocs.is_empty() && allocs.iter().all(|id| !vm_state.content(*id).facts.init) {
                    return CheckResult::Failed;
                }
            }
        }
        CheckResult::Unknown(UnknownReason::Unimplemented)
    }

    pub(super) fn trace_alloc_ids<'tcx>(
        &self,
        vm_state: &VmExecutor<'tcx>,
        local: Local,
    ) -> Vec<AllocId> {
        let mut result = Vec::new();
        if let Some(id) = vm_state.local_alloc_id(local) {
            result.push(id);
        }
        let mut worklist = vec![local];
        let mut visited = FxHashSet::default();
        visited.insert(local);
        while let Some(cur) = worklist.pop() {
            for block in vm_state.frame_body().basic_blocks.iter() {
                for stmt in &block.statements {
                    if let StatementKind::Assign(assign) = &stmt.kind {
                        let (dest, rvalue) = &**assign;
                        if dest.local != cur || !dest.projection.is_empty() {
                            continue;
                        }
                        let src_local = match rvalue {
                            Rvalue::Use(Operand::Copy(p) | Operand::Move(p), ..)
                                if p.projection.is_empty() =>
                            {
                                Some(p.local)
                            }
                            Rvalue::CopyForDeref(p) if p.projection.is_empty() => Some(p.local),
                            Rvalue::Cast(_, Operand::Copy(p) | Operand::Move(p), _)
                                if p.projection.is_empty() =>
                            {
                                Some(p.local)
                            }
                            Rvalue::RawPtr(_, p) if p.projection.is_empty() => Some(p.local),
                            _ => None,
                        };
                        if let Some(src) = src_local
                            && visited.insert(src)
                        {
                            if let Some(id) = vm_state.local_alloc_id(src) {
                                result.push(id);
                            }
                            worklist.push(src);
                        }
                    }
                }
            }
        }
        result
    }

    pub(super) fn check_alive<'tcx>(
        &self,
        vm_state: &VmExecutor<'tcx>,
        query: &QueryContext<'tcx>,
        property: &Property<'tcx>,
    ) -> CheckResult {
        let Some(value) = self.target_value(vm_state, query, property) else {
            return CheckResult::Unknown(UnknownReason::Unimplemented);
        };
        // `Alive` on a struct does not implicitly target one of its pointer fields.
        if matches!(value.ty.kind(), TyKind::Adt(..)) {
            return CheckResult::Unknown(UnknownReason::UnsupportedProperty);
        }
        if value.facts.dangling {
            return CheckResult::Failed;
        }
        // Non-nullness and initialization do not establish a live allocation.
        let Some(id) = value.provenance_alloc_id() else {
            return CheckResult::Unknown(UnknownReason::Unimplemented);
        };

        if vm_state.allocation_is_dead(id) {
            if let Some(origin) = vm_state.resolve_origin(&value) {
                let is_param = origin.local.as_usize() <= vm_state.frame_body().arg_count
                    && origin.local != Local::from_usize(0);
                if is_param {
                    return CheckResult::ProvedByRule;
                }
            }
            return CheckResult::Failed;
        }

        // Classify by the value's type: `resolve_origin` can classify a raw
        // pointer field as a reference when both share an allocation.
        let is_raw_ptr = matches!(value.ty.kind(), TyKind::RawPtr(..))
            || matches!(value.ty.kind(), TyKind::Pat(inner, _) if matches!(inner.kind(), TyKind::RawPtr(..)));
        let root_id = vm_state.root_alloc(id);
        let root = vm_state.alloc(root_id);
        let check_region = property.args().get(1).and_then(|arg| match arg {
            PropertyArg::Region(region) => Some(*region),
            PropertyArg::Ident(name) if is_static_lifetime_ident(name) => {
                Some(vm_state.tcx.lifetimes.re_static)
            }
            // A callee's unbound lifetime does not require a temporary
            // reborrow of a typed object to live for the caller's return.
            PropertyArg::Ident(_) if root.is_raw_storage() => {
                fn_return_region(vm_state.tcx, query.caller)
            }
            _ => None,
        });

        let outlives = |source: Region<'tcx>, required: Region<'tcx>| {
            region_outlives(vm_state.tcx, query.caller, source, required)
                || fn_arg_ty(vm_state.tcx, query.caller, 0).is_some_and(|self_ty| {
                    region_outlives_implied(vm_state.tcx, source, self_ty, required)
                })
        };

        if is_raw_ptr {
            if matches!(root.kind, AllocKind::Allocator { .. }) && !root.dead {
                if check_region == Some(vm_state.tcx.lifetimes.re_static) {
                    let owned_here = vm_state.local_allocations().any(|(local, id)| {
                        !vm_state.alloc(id).dead
                            && vm_state.container_data_alloc(
                                id,
                                vm_state.frame_body().local_decls[local].ty,
                            ) == Some(root_id)
                    });
                    return CheckResult::from_evidence(Alive::static_heap(owned_here));
                }
                if value.facts.non_null
                    && value
                        .provenance
                        .as_ref()
                        .is_some_and(|p| p.offset.as_u64() == Some(0))
                    && value.z3_term == vm_state.alloc(root_id).base
                {
                    return CheckResult::ProvedByRule;
                }
                let solver = Solver::new();
                vm_state.assert_path_constraints(&solver);
                return self.smt_check(&solver, &vm_state.alloc(root_id).base.eq(&vm_state.int(0)));
            }
            if !root.dead && (root.liveness.is_some() || !root.is_raw_storage()) {
                return CheckResult::from_evidence(Alive::covers(
                    root.liveness,
                    check_region,
                    outlives,
                ));
            }
            // A raw pointer derived from a live reference or owner is alive.
            let body = vm_state.frame_body();
            let matches_live_reference = (1..=body.arg_count).any(|i| {
                let param_local = Local::from_usize(i);
                let param_ty = body.local_decls[param_local].ty;
                if !matches!(param_ty.kind(), TyKind::Ref(..)) {
                    return false;
                }
                vm_state
                    .local_value(param_local)
                    .and_then(|v| v.provenance_alloc_id())
                    .is_some_and(|pid| pid == root_id)
            });
            let matches_live_owner = vm_state.alloc(root_id).owning.is_some()
                && vm_state.local_allocations().any(|(local, header)| {
                    !vm_state.alloc(header).dead
                        && vm_state.container_data_alloc(header, body.local_decls[local].ty)
                            == Some(root_id)
                });
            return CheckResult::from_evidence(Alive::external(
                matches_live_reference,
                matches_live_owner,
                || vm_state.resolve_origin(&value).is_some(),
            ));
        }

        // A returned reference is used after the function returns, so its memory
        // must be live for the region that the signature gives it.
        if let Some(required) = returned_region(vm_state, query, property)
            && let Some(source) = vm_state.source_region(id)
            && !outlives(source, required)
        {
            return CheckResult::Failed;
        }
        CheckResult::ProvedByRule
    }
}

/// The region that the signature gives to the returned reference `property` is
/// about, such as `'a` for element 0 of a returned `(&'a T, &'b U)`.
fn returned_region<'tcx>(
    vm_state: &VmExecutor<'tcx>,
    query: &QueryContext<'tcx>,
    property: &Property<'tcx>,
) -> Option<Region<'tcx>> {
    let place = property.target_place()?;
    if place.base != PlaceBase::Return {
        return None;
    }
    let tcx = vm_state.tcx;
    let output = fn_return_ty(tcx, query.caller)?;
    match projected_ty(tcx, output, &place.projections)?.kind_ref() {
        TyKind::Ref(region, _, _) => Some(*region),
        _ => None,
    }
}
