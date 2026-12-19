//! Checkers for `Typed` and `Size`.
//!
//! `Typed` matches an allocation's `element_ty` (or a field at the provenance
//! offset) against the expected type; `Size` checks `sized`/`unsized`/exact
//! size assertions.

use crate::analysis::dataflow::call_write;
#[cfg(not(rapx_ty_kind_ref))]
use crate::compat::TyKindRef as _;
use crate::contract::{ContractExpr, PlaceBase, Property, PropertyArg};
use crate::def_ids::lang_api::{self, LangItem};
use crate::def_ids::type_ids;
use crate::proof::result::{CheckResult, UnknownReason};
use crate::util::mir_utils;
use crate::vm::query_context::QueryContext;
use crate::vm::state::VmExecutor;
use rustc_middle::ty::{Ty, TyKind};
use z3::{SatResult, Solver, ast::Ast};

use super::PropertyChecker;

impl PropertyChecker {
    pub(super) fn check_typed<'tcx>(
        &self,
        vm_state: &VmExecutor<'tcx>,
        query: &QueryContext<'tcx>,
        property: &Property<'tcx>,
    ) -> CheckResult {
        let Some(value) = self.target_value(vm_state, query, property) else {
            return CheckResult::Unknown(UnknownReason::Unimplemented);
        };
        let value_elem_ty = match value.ty.kind_ref() {
            TyKind::RawPtr(inner, _) | TyKind::Ref(_, inner, _) => *inner,
            _ => value.ty,
        };
        // Checker-level count: the accessed range `size_of(T) * count` must lie
        // within the allocation (a missing `count` defaults to `1`).
        if let Some(alloc_id) = value.provenance_alloc_id() {
            let access = self.access_bytes(vm_state, property, 1, 2, query, &value);
            let size = vm_state.allocation_size(alloc_id);
            if let (Some(off), Some(size_val), Some(access_val)) = (
                value
                    .provenance
                    .as_ref()
                    .and_then(|p| p.offset.simplify().as_u64()),
                size.as_u64(),
                access.as_u64(),
            ) {
                if off.saturating_add(access_val) > size_val {
                    return CheckResult::Failed;
                }
            }
        }
        let expected = property.try_type_arg_at(1).or(Some(value_elem_ty));
        let is_write_target =
            call_write::write_target_arg(vm_state.tcx, query.callee).is_some_and(|arg| {
                property
                    .target_place()
                    .is_some_and(|place| place.base == PlaceBase::Arg(arg))
            });
        if let Some(expected_ty) = expected {
            let expected_ty = vm_state.instantiate_callsite_ty(query, expected_ty);

            // `MaybeUninit<T>` (and slices/arrays of it) carries no validity
            // invariant: any byte pattern is a valid `MaybeUninit<T>`.  A byte
            // buffer reinterpreted as `[MaybeUninit<T>]` (e.g. the slice handed
            // to `Box::from_raw_in` by `RawVec::into_box`) is therefore always
            // "typed" — alignment/size are discharged by the separate
            // `Align`/`Allocated` facts.
            if Self::ty_is_maybe_uninit(expected_ty) {
                return CheckResult::ProvedByRule;
            }

            if let Some(alloc_id) = value.provenance_alloc_id() {
                if property.args().len() <= 2
                    && value.provenance.as_ref().is_some_and(|prov| {
                        vm_state
                            .content(alloc_id)
                            .typed_facts
                            .contains(&(prov.offset.clone(), expected_ty))
                    })
                {
                    return CheckResult::ProvedByRule;
                }
                let alloc = vm_state.alloc(alloc_id);
                if let Some(mut elem_ty) = alloc.element_ty.as_ty() {
                    elem_ty = self.resolve_ty_params(vm_state, query, elem_ty);
                    if let TyKind::Adt(def, args) = elem_ty.kind()
                        && type_ids::is_maybe_uninit_type(def.did())
                        && args.first().and_then(|arg| arg.as_type()) == Some(expected_ty)
                        && vm_state.content(alloc_id).facts.inner_uninit
                        && vm_state.content(alloc_id).facts.written_pointee_ty != Some(expected_ty)
                        && !is_write_target
                    {
                        return CheckResult::Failed;
                    }
                    if matches!(elem_ty.kind(), TyKind::Param(_)) {
                        let resolved = vm_state.instantiate_callsite_ty(query, elem_ty);
                        if resolved != elem_ty {
                            elem_ty = resolved;
                        }
                    }
                    if elem_ty == expected_ty {
                        return CheckResult::ProvedByRule;
                    }
                    if value
                        .provenance
                        .as_ref()
                        .is_some_and(|prov| prov.offset.simplify().as_u64() == Some(0))
                        && value.facts.init
                        && vm_state.content(alloc_id).facts.written_pointee_ty == Some(expected_ty)
                    {
                        return CheckResult::ProvedByRule;
                    }
                    // An allocation of `T` elements is also "typed" when
                    // accessed through a slice/array pointer `[T]`/`[T; N]`
                    // (a slice is just N contiguous `T` elements, e.g. a `u8`
                    // buffer reinterpreted as `[u8]` by `slice_from_raw_parts`).
                    let expected_elem = match expected_ty.kind_ref() {
                        TyKind::Slice(e) | TyKind::Array(e, _) => *e,
                        _ => expected_ty,
                    };
                    if elem_ty == expected_elem {
                        return CheckResult::ProvedByRule;
                    }
                    if let TyKind::Adt(adt_def, substs) = elem_ty.kind()
                        && type_ids::is_maybe_uninit_type(adt_def.did())
                        && matches!(value.ty.kind(), TyKind::RawPtr(..))
                        && let Some(inner) = substs.first().and_then(|s| s.as_type())
                        && inner == expected_ty
                        && is_write_target
                    {
                        return CheckResult::ProvedByRule;
                    }
                    if let TyKind::Adt(adt_def, substs) = elem_ty.kind()
                        && !adt_def.is_enum()
                    {
                        let off_u64 = value
                            .provenance
                            .as_ref()
                            .and_then(|p| p.offset.simplify().as_u64());
                        let variant = adt_def.non_enum_variant();
                        let mut accum: u64 = 0;
                        for (i, field_def) in variant.fields.iter().enumerate() {
                            let field_off = vm_state.field_offset_in_bytes(elem_ty, i);
                            if i > 0 && field_off == 0 {
                                accum = 0;
                            }
                            let field_ty: Ty<'tcx> =
                                mir_utils::field_ty(vm_state.tcx, field_def, substs);
                            if field_ty == expected_ty {
                                if off_u64 == Some(accum) {
                                    if value.facts.init {
                                        return CheckResult::ProvedByRule;
                                    }
                                    return CheckResult::Failed;
                                }
                            } else if off_u64 == Some(accum) {
                                if let TyKind::Adt(wrap_adt, wrap_substs) = field_ty.kind()
                                    && !wrap_adt.is_enum()
                                    && (lang_api::matches(
                                        vm_state.tcx,
                                        wrap_adt.did(),
                                        LangItem::ManuallyDrop,
                                    ) || lang_api::matches(
                                        vm_state.tcx,
                                        wrap_adt.did(),
                                        LangItem::UnsafeCell,
                                    ))
                                    && wrap_substs.first().and_then(|s| s.as_type())
                                        == Some(expected_ty)
                                {
                                    if vm_state.content(alloc_id).facts.init {
                                        return CheckResult::ProvedByRule;
                                    }
                                    return CheckResult::Failed;
                                }
                            }
                            accum += vm_state.size_of_ty(field_ty).max(1);
                        }
                    }
                    if property.for_each().is_some()
                        && let TyKind::RawPtr(inner, _) = elem_ty.kind_ref()
                        && *inner == expected_ty
                    {
                        return CheckResult::ProvedByRule;
                    }
                    // A single pointer loaded from a container whose
                    // `Typed(container.iter(), T)` invariant established the
                    // element target type (`let cur = buckets[i]`). The fact comes
                    // from the invariant, so this does not bless dangling pointers
                    // in containers that carry no such invariant.
                    if let Some(target) = vm_state.content(alloc_id).element_facts.target_ty
                        && target == expected_ty
                    {
                        return CheckResult::ProvedByRule;
                    }
                    // Transmute to an all-bit-valid destination type
                    // (integers, floats, raw pointers): any byte pattern is
                    // a valid value, so a reinterpretation from a
                    // differently-typed allocation is sound (e.g. memchr
                    // reads `[u8]` as `usize`).  This is only sound when the
                    // pointer is also correctly aligned to the destination
                    // type: a raw `*const u8 as *const u32` cast over
                    // align-1 storage is misaligned and must stay UNSOUND.
                    if Self::all_bit_patterns_valid(expected_ty) {
                        let expected_align = vm_state.align_of_ty(expected_ty).max(1);
                        if Self::value_aligned_to(vm_state, &value, expected_align) {
                            return CheckResult::ProvedByRule;
                        }
                    }
                    if !matches!(elem_ty.kind(), TyKind::Adt(..)) {
                        return CheckResult::Failed;
                    }
                    if !value.facts.init {
                        return CheckResult::Failed;
                    }
                }
            }

            if value.facts.init
                && vm_state.size_of_ty(value_elem_ty) > 0
                && vm_state.size_of_ty(expected_ty) > 0
                && vm_state.size_of_ty(value_elem_ty) == vm_state.size_of_ty(expected_ty)
            {
                return CheckResult::ProvedByRule;
            }

            // For ForEach (for_each) properties, the invariant applies to
            // individual elements loaded from a container. The VM may not track
            // provenance through memory loads from heap allocations. When sizes
            // match, trust the type.
            if property.for_each().is_some()
                && vm_state.size_of_ty(value_elem_ty) > 0
                && vm_state.size_of_ty(expected_ty) > 0
                && vm_state.size_of_ty(value_elem_ty) == vm_state.size_of_ty(expected_ty)
            {
                return CheckResult::ProvedByRule;
            }

            // When we have provenance but the element type doesn't match and
            // sizes match, assume the type is correct. This handles pointers
            // loaded from container elements where individual provenance is lost.
            let vs = vm_state.size_of_ty(value_elem_ty);
            let es = vm_state.size_of_ty(expected_ty);
            if let Some(alloc_id) = value.provenance_alloc_id()
                && vs == es
                && vm_state.alloc(alloc_id).element_ty.as_ty().is_some()
            {
                return CheckResult::ProvedByRule;
            }

            // Without a backing allocation, a wrapper's size cannot disprove the pointee type.
            if value.provenance_alloc_id().is_none() {
                return CheckResult::Unknown(UnknownReason::Unimplemented);
            }
            if vs > 0 && es > 0 && vs != es {
                return CheckResult::Failed;
            }
        }
        CheckResult::Unknown(UnknownReason::Unimplemented)
    }

    pub(super) fn ty_is_maybe_uninit(ty: Ty<'_>) -> bool {
        crate::def_ids::strips_to_maybe_uninit(ty)
    }

    pub(super) fn check_size<'tcx>(
        &self,
        vm_state: &VmExecutor<'tcx>,
        query: &QueryContext<'tcx>,
        property: &Property<'tcx>,
    ) -> CheckResult {
        let Some(ty) = property.try_type_arg_at(0) else {
            return CheckResult::Unknown(UnknownReason::Unimplemented);
        };
        // Resolve a generic `T` to the call-site concrete type (e.g. `Box<i32>`
        // for `drop_in_place::<Box<i32>>`), so `Size(T, 0)` is decided rather
        // than left `Unknown` and dragged through `ValidPtr`'s `Size || Deref`.
        let resolved_ty = vm_state.instantiate_callsite_ty(query, ty);

        match property.args().last() {
            Some(PropertyArg::Ident(id)) if id == "sized" => {
                // A generic `T: Sized` may still be zero-sized; check its instantiated type when available.
                if self.is_generic_ty(resolved_ty) {
                    return CheckResult::Unknown(UnknownReason::Unimplemented);
                }
                match vm_state.known_size_of_ty(resolved_ty) {
                    Some(0) => CheckResult::Failed,
                    Some(_) => CheckResult::ProvedByRule,
                    None => CheckResult::Unknown(UnknownReason::Unimplemented),
                }
            }
            Some(PropertyArg::Ident(id)) if id == "unsized" => match ty.kind() {
                TyKind::Slice(_) | TyKind::Str | TyKind::Dynamic(..) => CheckResult::ProvedByRule,
                _ => CheckResult::Unknown(UnknownReason::Unimplemented),
            },
            Some(PropertyArg::Expr(ContractExpr::Const(c)))
            | Some(PropertyArg::ForEach(ContractExpr::Const(c))) => {
                let ty = resolved_ty;
                let known_size = (!self.is_generic_ty(ty))
                    .then(|| vm_state.known_size_of_ty(ty))
                    .flatten();
                if known_size.is_none() {
                    let Ok(expected) = u64::try_from(*c) else {
                        return CheckResult::Unknown(UnknownReason::Unimplemented);
                    };
                    if let TyKind::Adt(adt, args) = ty.kind_ref()
                        && adt.is_struct()
                        && adt.non_enum_variant().fields.iter().any(|field| {
                            let field_ty = mir_utils::field_ty(vm_state.tcx, field, args);
                            vm_state
                                .known_size_of_ty(field_ty)
                                .is_some_and(|size| size > expected)
                        })
                    {
                        // A struct must hold each of its fields.
                        return CheckResult::Failed;
                    }
                    // A generic type, or an unknown layout such as `[T; N]`,
                    // is compared through its symbolic size.
                    let size = if self.is_generic_ty(ty) {
                        vm_state.cached_size(ty).cloned()
                    } else {
                        Some(vm_state.size_sym_read(ty))
                    };
                    let Some(size) = size else {
                        return CheckResult::Unknown(UnknownReason::Unimplemented);
                    };
                    let equal = size.eq(&vm_state.int(expected));
                    let solver = Solver::new();
                    vm_state.assert_all(&solver);
                    solver.push();
                    solver.assert(&equal.not());
                    let proved = crate::vm::solver::check(&solver);
                    solver.pop(1).expect("solver scope was pushed");
                    if proved == SatResult::Unsat {
                        return CheckResult::ProvedBySmt;
                    }
                    solver.assert(&equal);
                    return match crate::vm::solver::check(&solver) {
                        SatResult::Unsat => CheckResult::Failed,
                        SatResult::Sat => CheckResult::Unknown(UnknownReason::Unimplemented),
                        SatResult::Unknown => {
                            CheckResult::Unknown(UnknownReason::from_solver(&solver))
                        }
                    };
                }
                if known_size.is_some_and(|size| size as u128 == *c) {
                    CheckResult::ProvedByRule
                } else {
                    CheckResult::Failed
                }
            }
            _ => CheckResult::Unknown(UnknownReason::Unimplemented),
        }
    }

    pub(super) fn check_no_padding<'tcx>(
        &self,
        vm_state: &VmExecutor<'tcx>,
        query: &QueryContext<'tcx>,
        property: &Property<'tcx>,
    ) -> CheckResult {
        let Some(ty) = property.try_type_arg_at(0) else {
            return CheckResult::Unknown(UnknownReason::Unimplemented);
        };
        let ty = vm_state.instantiate_callsite_ty(query, ty);
        match self.type_has_no_padding(vm_state, ty) {
            Some(true) => CheckResult::ProvedByRule,
            Some(false) => CheckResult::Failed,
            None => CheckResult::Unknown(UnknownReason::Unimplemented),
        }
    }

    /// Conservative "no padding" test: `Some(true)` when the type definitely has
    /// no padding bytes, `Some(false)` when it definitely does, `None` when it
    /// cannot be determined (generic / enum / union / opaque).
    fn type_has_no_padding<'tcx>(&self, vm_state: &VmExecutor<'tcx>, ty: Ty<'tcx>) -> Option<bool> {
        let tcx = vm_state.tcx;
        if self.is_generic_ty(ty) {
            return None;
        }
        match ty.kind_ref() {
            TyKind::Bool
            | TyKind::Char
            | TyKind::Int(_)
            | TyKind::Uint(_)
            | TyKind::Float(_)
            | TyKind::RawPtr(..)
            | TyKind::Ref(..)
            | TyKind::FnPtr(..)
            | TyKind::Never => Some(true),
            TyKind::Array(elem, _) => self.type_has_no_padding(vm_state, *elem),
            TyKind::Tuple(elems) => {
                let mut sum = 0u64;
                for elem in *elems {
                    match self.type_has_no_padding(vm_state, elem) {
                        Some(true) => sum += vm_state.size_of_ty(elem),
                        Some(false) => return Some(false),
                        None => return None,
                    }
                }
                Some(vm_state.size_of_ty(ty) == sum)
            }
            TyKind::Adt(adt_def, substs) if !adt_def.is_enum() && !adt_def.is_union() => {
                let variant = adt_def.non_enum_variant();
                let mut sum = 0u64;
                for field_def in variant.fields.iter() {
                    let field_ty: Ty<'tcx> = mir_utils::field_ty(tcx, field_def, substs);
                    match self.type_has_no_padding(vm_state, field_ty) {
                        Some(true) => sum += vm_state.size_of_ty(field_ty),
                        Some(false) => return Some(false),
                        None => return None,
                    }
                }
                Some(vm_state.size_of_ty(ty) == sum)
            }
            _ => None,
        }
    }
}
