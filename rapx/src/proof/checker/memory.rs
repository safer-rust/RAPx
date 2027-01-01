//! Checkers for memory-shape properties: `Align`, `NonNull`, `Allocated`, and `Init`.
//!
//! These consume the VM's provenance/invariant facts (e.g. `align_n`,
//! `in_bounds`, `non_null`) with fast paths, falling back to SMT over
//! `value.z3_term` and allocation base/size.

use crate::analysis::dataflow::call_write;
#[cfg(not(rapx_ty_kind_ref))]
use crate::compat::TyKindRef as _;
use crate::contract::{
    ContractExpr, PlaceBase, Property, PropertyKind, type_invariants::has_owner_ptr_invariant,
};
use crate::def_ids::type_ids;
use crate::proof::result::{CheckResult, UnknownReason};
use crate::util::mir_utils;
use crate::vm::query_context::QueryContext;
use crate::vm::state::{AllocId, AllocKind, OffsetKind, ValueSource, VmExecutor, VmValue};
use rustc_hash::FxHashSet;
use rustc_middle::{
    mir::{Local, Operand, Rvalue, StatementKind},
    ty::{Ty, TyKind},
};
use safety_tags::formula::MemoryLogic;
use safety_tags::predicate::AddressPredicate;
use safety_tags::spec::{Allocated, CheckRequest, Init};
use z3::{
    DeclKind, SatResult, Solver,
    ast::{Ast, Int},
};

use super::PropertyChecker;
use super::util::{MemoryAccess, maybe_uninit_inner};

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

fn has_parameter_origin<'tcx>(vm: &VmExecutor<'tcx>, value: &VmValue<'tcx>) -> bool {
    vm.resolve_origin(value)
        .is_some_and(|origin| (1..=vm.frame_body().arg_count).contains(&origin.local.as_usize()))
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
        let evidence = safety_tags::spec::OpenedArgs::from_property(property)
            .and_then(|args| vm.callsite_contract_target_expr(&query.args, args.fd.expr()?))
            .filter(|fd| matches!(fd.ty.kind(), TyKind::Int(_)))
            .and_then(|fd| {
                safety_tags::spec::Opened::check(vm.path_implies(&fd.z3_term.lt(0)), None)
            });
        evidence.map_or(
            CheckResult::Unknown(UnknownReason::UnsupportedProperty),
            CheckResult::from_evidence,
        )
    }

    pub(super) fn check_pinned<'tcx>(
        &self,
        vm: &VmExecutor<'tcx>,
        query: &QueryContext<'tcx>,
        property: &Property<'tcx>,
    ) -> CheckResult {
        let evidence = safety_tags::spec::PinnedArgs::from_property(property)
            .and_then(|args| vm.callsite_contract_target_expr(&query.args, args.p.expr()?))
            .filter(|ptr| ptr.ty.is_raw_ptr())
            .and_then(|ptr| {
                safety_tags::spec::Pinned::check(vm.path_implies(&ptr.z3_term.eq(vm.int(0))), None)
            });
        evidence.map_or(
            CheckResult::Unknown(UnknownReason::UnsupportedProperty),
            CheckResult::from_evidence,
        )
    }

    pub(super) fn check_address_predicate<'tcx>(
        &self,
        vm_state: &VmExecutor<'tcx>,
        query: &QueryContext<'tcx>,
        property: &Property<'tcx>,
        predicate: AddressPredicate,
    ) -> CheckResult {
        let (target, ty) = match CheckRequest::from_property(property) {
            Some(CheckRequest::Align(args)) => (args.p.expr(), Some(args.t)),
            Some(CheckRequest::NonNull(args)) => (args.p.expr(), None),
            Some(CheckRequest::Null(args)) => (args.p.expr(), None),
            _ => return CheckResult::Unknown(UnknownReason::Unimplemented),
        };
        let Some(value) =
            target.and_then(|p| vm_state.callsite_contract_target_expr(&query.args, p))
        else {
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
            return crate::proof::query::check_negated(&local, &condition.not());
        }

        // Even a zero-sized type can require alignment greater than one.
        let align = match ty {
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
        let direct = || self.check_pointer_alignment(vm_state, &value, &align);
        let Some(known_align) = effective_align_n else {
            return direct();
        };
        if let (Some(known), Some(required)) =
            (known_align.simplify().as_u64(), align.simplify().as_u64())
        {
            return if known >= required {
                CheckResult::ProvedByRule
            } else {
                direct()
            };
        }

        // A lower bound is sufficient, but the address may be aligned even
        // when the bound is too weak. Try the address before an expensive retry.
        let check_bound = |check: fn(&Solver) -> SatResult| {
            let solver = Solver::new();
            vm_state.assert_all(&solver);
            solver.assert(known_align.lt(&align));
            check(&solver)
        };
        let probe = check_bound(crate::solver::check_range_probe);
        if probe == SatResult::Unsat {
            return CheckResult::ProvedBySmt;
        }
        let result = direct();
        if !result.is_proved()
            && probe == SatResult::Unknown
            && check_bound(crate::solver::check) == SatResult::Unsat
        {
            return CheckResult::ProvedBySmt;
        }
        result
    }

    fn check_pointer_alignment<'tcx>(
        &self,
        vm_state: &VmExecutor<'tcx>,
        value: &VmValue<'tcx>,
        align: &Int,
    ) -> CheckResult {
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
            // Slice element alignments are powers of two. A symbolic
            // lower bound on the base alignment suffices when the byte
            // displacement is a multiple of the concrete requirement.
            if matches!(alloc.kind, AllocKind::Slice { .. })
                && alloc.parent.is_none()
                && alloc.align.simplify().as_u64().is_none()
                && let Some(required) = align.simplify().as_u64()
                && required.is_power_of_two()
                && vm_state.path_implies(&(alloc.align.ge(align) & prov.offset.modulo(align).eq(0)))
            {
                return CheckResult::ProvedByRule;
            }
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
                    && vm_state
                        .known_align_of_ty(local_ty)
                        .is_some_and(|align| align >= required)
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
        self.check_remainder(vm_state, value, align, AddressPredicate::ALIGNED)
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
        let Some(MemoryAccess {
            ty: required_ty,
            count: Some(count),
        }) = self.memory_access(vm_state, query, property)
        else {
            return CheckResult::Unknown(UnknownReason::Unimplemented);
        };
        let Some(value) = self.target_value(vm_state, query, property) else {
            return CheckResult::Unknown(UnknownReason::Unimplemented);
        };
        // Ordinary pointer accesses use the pointed-to allocation. The
        // ManuallyDrop model additionally checks the owner's backing storage.
        let manual_drop = query
            .callee
            .is_some_and(|id| crate::def_ids::other_api::is_manually_drop(vm_state.tcx, id));
        let value = if manual_drop {
            vm_state.resolve_pointer_provenance(value)
        } else {
            value
        };

        let allocation = vm_state.allocation(&value);
        if allocation.is_some_and(|id| {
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

        let zst = std::cell::LazyCell::new(|| self.is_zst_type(vm_state, required_ty));
        if self.empty_slice_storage(vm_state, &value)
            && required_ty.is_some_and(|ty| matches!(value.ty.kind(), TyKind::Ref(_, target, _) if matches!(target.kind_ref(), TyKind::Slice(elem) if *elem == ty)))
            && (vm_state.path_implies(&count.eq(vm_state.int(0)))
                || *zst)
        {
            return CheckResult::ProvedByRule;
        }
        let Some(alloc_id) = allocation else {
            if value.facts.dangling {
                return CheckResult::Failed;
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
            return CheckResult::Unknown(UnknownReason::Unimplemented);
        };

        let storage_live = vm_state.alive(alloc_id);
        if !Allocated::check_storage(
            storage_live,
            || vm_state.is_maybe_uninit_ptr(&value, alloc_id),
            || has_parameter_origin(vm_state, &value),
        ) {
            return CheckResult::Failed;
        }

        if count.as_u64() == Some(0) || *zst || self.is_concrete_zst(vm_state, value.ty) {
            return CheckResult::ProvedByRule;
        }

        if let Some(required_ty) = required_ty.map(|ty| {
            if matches!(ty.kind(), TyKind::Alias(..)) {
                mir_utils::pointee_ty(value.ty).unwrap_or(ty)
            } else {
                ty
            }
        }) && count.simplify().as_u64() == Some(1)
            && vm_state.has_bounded_object_span(alloc_id, &value, required_ty)
        {
            return CheckResult::ProvedByRule;
        }

        if let (Some(req_ty), Some(slice_ty)) = (required_ty, mir_utils::pointee_ty(value.ty))
            && matches!(slice_ty.kind_ref(), TyKind::Slice(elem) if *elem == req_ty)
            && let Some(len) = vm_state.len_from_value(&value)
            && vm_state.has_bounded_object_span(alloc_id, &value, slice_ty)
            && vm_state.path_implies(&count.le(&len))
        {
            return CheckResult::ProvedByRule;
        }

        // `Allocated(container.iter(), T, n)` for_each: every element pointer
        // backs `>= n` `T` elements, so a pointer loaded from the container
        // (whose provenance names the container allocation) satisfies
        // `Allocated(cur, T, n)`.
        if let Some((t, n)) = &vm_state.content(alloc_id).element_facts.allocated {
            if Some(*t) == required_ty {
                let count_ok = matches!((n.simplify().as_u64(), count.simplify().as_u64()),
                    (Some(available), Some(requested)) if available >= requested);
                if count_ok {
                    return CheckResult::ProvedByRule;
                }
            }
        }

        let alloc = vm_state.alloc(alloc_id);
        let single_element = count.simplify().as_u64() == Some(1);
        if let (Some(alloc_elem_ty), Some(req_ty)) = (alloc.element_ty.as_ty(), required_ty) {
            // `MaybeUninit<T>` is `#[repr(transparent)]` over a union, so it has
            // exactly the size/alignment of `T`.  An allocation of
            // `MaybeUninit<T>` is therefore a valid allocation of `T` (and vice
            // versa).  This lets `assume_init_ref`/`assume_init_mut`
            // (`&[MaybeUninit<T>]` → `&[T]`) and `assume_init_drop` discharge
            // `Allocated(p, T, 1)` against the `MaybeUninit<T>` allocation whose
            // symbolic size would otherwise be a distinct constant.
            if single_element
                && (maybe_uninit_inner(alloc_elem_ty) == Some(req_ty)
                    || maybe_uninit_inner(req_ty) == Some(alloc_elem_ty))
                && vm_state.has_bounded_object_span(alloc_id, &value, alloc_elem_ty)
            {
                return CheckResult::ProvedByRule;
            }
            if single_element
                && manual_drop
                && super::util::smart_pointer_pointee(req_ty) == Some(alloc_elem_ty)
            {
                let Some(size) = vm_state.size(alloc_id) else {
                    return CheckResult::Unknown(UnknownReason::Unimplemented);
                };
                let payload = vm_state.access_bytes(&value, Some(alloc_elem_ty), vm_state.int(1));
                let covered = Allocated::check_subrange(
                    vm_state,
                    vm_state.base(alloc_id),
                    size,
                    &value.z3_term,
                    &payload,
                );
                let solver = Solver::new();
                vm_state.assert_all(&solver);
                return crate::proof::query::check_negated(&solver, &covered.not());
            }
        }

        // A live `&mut MaybeUninit<T>` (or `&MaybeUninit<T>`) reference points at
        // a `MaybeUninit<T>` whose size/alignment equal `T`'s (`#[repr(transparent)]`
        // over a union), so `Allocated(p, T, 1)` holds regardless of the provenance
        // the VM recorded for an iterator-deref pointer (`array_try_from_fn_ext`).
        if single_element && let Some(req_ty) = required_ty {
            let val_pointee = mir_utils::pointee_ty(value.ty);
            if val_pointee.is_some_and(|ty| {
                (maybe_uninit_inner(ty) == Some(req_ty) || maybe_uninit_inner(req_ty) == Some(ty))
                    && vm_state.has_bounded_object_span(alloc_id, &value, ty)
            }) {
                return CheckResult::ProvedByRule;
            }
        }

        let access = vm_state.access_bytes(&value, required_ty, count);

        if let Some(size) = Self::field_size(vm_state, &value) {
            let solver = Solver::new();
            vm_state.assert_all(&solver);
            let zero = vm_state.int(0);
            let covered = Allocated::check_subrange(vm_state, &zero, &size, &zero, &access);
            return crate::proof::query::check_negated(&solver, &covered.not());
        }

        if let (Some(off), Some(size_val), Some(access_val)) = (
            value
                .provenance
                .as_ref()
                .and_then(|p| p.offset.simplify().as_u64()),
            vm_state.size(alloc_id).and_then(Int::as_u64),
            access.as_u64(),
        ) {
            if !Allocated::check_offset_range(size_val, off, access_val) {
                return CheckResult::Failed;
            }
            return CheckResult::ProvedByRule;
        }

        // Allocation sizes are nonnegative in the VM. An exact match covers the whole allocation.
        if vm_state.addr(&value) == vm_state.base(alloc_id)
            && vm_state.size(alloc_id).is_some_and(|size| {
                size == &access || size.eq(&access).simplify().as_bool() == Some(true)
            })
        {
            return CheckResult::ProvedByRule;
        }

        // Unknown extent cannot establish coverage of the requested range.
        // Falling through with the sentinel as a numeric bound is also unsound.
        // The MaybeUninit and parameter exceptions above establish lifetime
        // separately. All cases still require the same spatial proof.
        let Some(size) = vm_state.size(alloc_id) else {
            return if vm_state.has_bounded_range(alloc_id, &value.z3_term, &access) {
                CheckResult::ProvedBySmt
            } else {
                CheckResult::Unknown(UnknownReason::Unimplemented)
            };
        };

        let covered = Allocated::check_subrange(
            vm_state,
            vm_state.base(alloc_id),
            size,
            vm_state.addr(&value),
            &access,
        );
        let negated = covered.not();
        Self::check_byte_range(vm_state, alloc_id, &access, &negated, || {
            let solver = Solver::new();
            vm_state.assert_all(&solver);
            solver
        })
    }

    /// An observed uninitialized access is a failure even when other inline
    /// branches have not been explored.
    pub(super) fn uninit_access<'tcx>(
        &self,
        vm_state: &VmExecutor<'tcx>,
        query: &QueryContext<'tcx>,
        property: &Property<'tcx>,
        value: Option<&VmValue<'tcx>>,
        access: Option<&MemoryAccess<'tcx>>,
    ) -> bool {
        if value.and_then(VmValue::provenance_alloc_id).is_none() {
            let arg = match property.args().first().and_then(|arg| arg.expr()) {
                Some(ContractExpr::Place(place)) => match place.base {
                    PlaceBase::Arg(index) => Some(index),
                    _ => None,
                },
                Some(ContractExpr::Const(index)) => usize::try_from(*index).ok(),
                _ => None,
            };
            if arg
                .and_then(|index| query.args.get(index))
                .and_then(|arg| arg.place())
                .and_then(|place| vm_state.local_alloc_id(place.local))
                .is_some_and(|id| vm_state.content(id).facts.may_be_uninit())
            {
                return true;
            }
        }
        let (Some(value), Some(access)) = (value, access) else {
            return false;
        };
        access.count.as_ref().is_some_and(|count| {
            vm_state.access_may_be_uninit(
                value,
                &vm_state.access_bytes(value, access.ty, count.clone()),
            )
        })
    }

    pub(super) fn check_init<'tcx>(
        &self,
        vm_state: &VmExecutor<'tcx>,
        query: &QueryContext<'tcx>,
        property: &Property<'tcx>,
    ) -> CheckResult {
        let access = self.memory_access(vm_state, query, property);
        let value = self.target_value(vm_state, query, property);
        if self.uninit_access(vm_state, query, property, value.as_ref(), access.as_ref()) {
            return CheckResult::Failed;
        }
        let Some(MemoryAccess {
            ty: contract_ty,
            count,
        }) = access
        else {
            return CheckResult::Unknown(UnknownReason::Unimplemented);
        };
        if let (Some(value), Some(count)) = (&value, &count) {
            // A return must not give the caller the same value twice.
            if query.callee.is_none()
                && query.args.is_empty()
                && let Some(ty) = contract_ty
            {
                match vm_state.shares_a_value(value, ty, count) {
                    Some(false) => {}
                    Some(true) => return CheckResult::Failed,
                    None => return CheckResult::Unknown(UnknownReason::UnsupportedProperty),
                }
            }
        }
        if self.is_zst_type(vm_state, contract_ty) {
            return CheckResult::ProvedByRule;
        }
        let (Some(value), Some(count)) = (value, count) else {
            return CheckResult::Unknown(UnknownReason::Unimplemented);
        };
        let empty = count.eq(vm_state.int(0)).simplify();
        if empty.as_bool() == Some(true) || self.is_concrete_zst(vm_state, value.ty) {
            return CheckResult::ProvedByRule;
        }

        // Only prove a symbolic count is zero when the storage facts
        // alone do not establish initialization for the requested range.
        let result = self.check_init_storage(vm_state, query, property, value, contract_ty, count);
        if !result.is_proved() && empty.as_bool().is_none() && vm_state.path_implies(&empty) {
            return CheckResult::ProvedBySmt;
        }
        result
    }

    fn check_init_storage<'tcx>(
        &self,
        vm_state: &VmExecutor<'tcx>,
        query: &QueryContext<'tcx>,
        property: &Property<'tcx>,
        value: VmValue<'tcx>,
        contract_ty: Option<Ty<'tcx>>,
        count: Int,
    ) -> CheckResult {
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

        let access = vm_state.access_bytes(&value, contract_ty, count.clone());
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
            && let Some(target) = property.target_place()
            && target.projections.is_empty()
            && let PlaceBase::Arg(index) = target.base
            && let Some(Operand::Copy(place) | Operand::Move(place)) = query.args.get(index)
        {
            if place.projection.is_empty()
                && let Some(payload) = vm_state.initialized_payload_ty(place.local)
                && requested_ty == Some(payload)
                && count.as_u64() == Some(1)
            {
                return CheckResult::ProvedByRule;
            }
            let all_bytes_written = || {
                let Some(id) = vm_state.local_alloc_id(place.local) else {
                    return false;
                };
                let TyKind::Adt(_, args) = value.ty.kind() else {
                    return false;
                };
                let Some(ty) = args.first().and_then(|arg| arg.as_type()) else {
                    return false;
                };
                if requested_ty != Some(ty) {
                    return false;
                }
                vm_state.known_size_of_ty(ty).is_some_and(|size| {
                    (1..=crate::limit::MAX_INIT_BYTES).contains(&size)
                        && (0..size as usize).all(|offset| vm_state.is_byte_init(id, offset))
                })
            };
            let unwritten_origin = || {
                self.trace_alloc_ids(vm_state, place.local)
                    .iter()
                    .any(|id| {
                        let facts = &vm_state.content(*id).facts;
                        facts.inner_uninit && facts.written_pointee_ty.is_none()
                    })
            };
            if let Some(result) = Init::check_maybe_uninit(all_bytes_written, unwritten_origin) {
                return CheckResult::from_evidence(result);
            }
        }
        if let Some(id) = vm_state.allocation(&value) {
            rap_debug!(
                "check_init: alloc={} init_set={} access={:?}",
                id.0,
                vm_state.content(id).facts.init,
                access.as_u64()
            );
            if !Init::check_storage(vm_state.alive(id), || {
                vm_state.is_maybe_uninit_ptr(&value, id)
            }) {
                return CheckResult::Failed;
            }
            if let Some(prov) = &value.provenance {
                if let Some(ty) = requested_ty {
                    if vm_state.initialized_prefix_covers(prov, ty, &count) {
                        return CheckResult::ProvedByRule;
                    }
                    // Other type views of a byte prefix still require Typed.
                    if prov.offset.simplify().as_u64() == Some(0)
                        && let Some((ty, len)) = &vm_state.content(id).copied_prefix
                        && *ty == vm_state.tcx.types.u8
                        && vm_state
                            .path_implies(&Init::check_copied_bytes(vm_state, &count, &access, len))
                    {
                        return CheckResult::ProvedByRule;
                    }
                }
            }
            // A direct MIR field borrow reads a field of the initialized object.
            if let Some((parent_ty, prefix)) = &vm_state.content(id).copied_prefix
                && let Some((field_ty, parent)) =
                    super::typed::projected_field_source(vm_state, query, property, *parent_ty)
                && parent
                    .provenance
                    .as_ref()
                    .is_some_and(|p| p.alloc_id == id && p.offset.simplify().as_u64() == Some(0))
                && requested_ty == Some(field_ty)
                && vm_state.path_implies(&count.le(1))
                && vm_state.path_implies(&prefix.ge(1))
                && !vm_state.init_requires_field_evidence(id, requested_ty)
            {
                return CheckResult::ProvedByRule;
            }
            let backing_maybe_uninit = vm_state
                .alloc(id)
                .element_ty
                .as_ty()
                .is_some_and(Self::ty_is_maybe_uninit);
            if backing_maybe_uninit
                && let Some(prov) = &value.provenance
                && Init::check_written_object(
                    prov.offset.simplify().as_u64(),
                    vm_state.content(id).facts.written_pointee_ty,
                    requested_ty.or_else(|| mir_utils::pointee_ty(value.ty)),
                )
                && vm_state.path_implies(&count.le(&vm_state.int(1)))
            {
                return CheckResult::ProvedByRule;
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
            if Init::check_whole(
                vm_state.content(id).facts.init,
                backing_maybe_uninit,
                requires_field_evidence,
            ) {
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
                let checked_prefix = size.min(crate::limit::MAX_INIT_BYTES);
                if checked_prefix > 0
                    && (0..checked_prefix as usize).all(|off| vm_state.is_byte_init(id, off))
                    && vm_state.path_implies(&Init::check_prefix(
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
}
