//! Transmute / trait / size property checking for the symbolic VM.

#[cfg(not(rapx_ty_kind_ref))]
use crate::compat::TyKindRef as _;
use crate::contract::{Property, PropertyArg};
use rustc_middle::ty::{GenericArgKind, Ty, TyKind};

use crate::proof::result::{CheckResult, UnknownReason};
use crate::vm::query_context::QueryContext;
use crate::vm::state::VmExecutor;

use super::PropertyChecker;

impl PropertyChecker {
    pub(super) fn check_valid_transmute<'tcx>(
        &self,
        vm_state: &VmExecutor<'tcx>,
        query: &QueryContext<'tcx>,
        property: &Property<'tcx>,
    ) -> CheckResult {
        use safety_tags::{layout::Bits, spec::ValidTransmute};
        let (Some(src), Some(dst)) = (property.try_type_arg_at(0), property.try_type_arg_at(1))
        else {
            return CheckResult::Unknown(UnknownReason::Unimplemented);
        };
        let src = vm_state.instantiate_callsite_ty(query, src);
        let dst = vm_state.instantiate_callsite_ty(query, dst);
        let layout = |ty: Ty<'tcx>| {
            let bits = match ty.kind_ref() {
                TyKind::Int(_) | TyKind::Uint(_) | TyKind::Float(_) => Bits::Any,
                TyKind::Bool | TyKind::Char => Bits::Restricted,
                _ => Bits::Unknown,
            };
            (vm_state.known_size_of_ty(ty), bits)
        };
        CheckResult::from_evidence(ValidTransmute::check(src == dst, layout(src), layout(dst)))
    }

    pub(super) fn check_trait<'tcx>(
        &self,
        vm_state: &VmExecutor<'tcx>,
        query: &QueryContext<'tcx>,
        property: &Property<'tcx>,
    ) -> CheckResult {
        let ty = match property.args().first() {
            Some(PropertyArg::Ty(ty)) => *ty,
            _ => return CheckResult::Unknown(UnknownReason::Unimplemented),
        };
        let trait_name = match property.args().get(1) {
            Some(PropertyArg::Ident(name)) => name.as_str(),
            _ => return CheckResult::Unknown(UnknownReason::Unimplemented),
        };

        let tcx = vm_state.tcx;

        let env = crate::compat::typing_env_post_analysis(tcx, query.caller);
        CheckResult::from_evidence(safety_tags::spec::Trait::check(
            trait_name,
            || {
                tcx.type_is_copy_modulo_regions(env, ty) || {
                    let resolved = vm_state.instantiate_callsite_ty(query, ty);
                    resolved != ty && tcx.type_is_copy_modulo_regions(env, resolved)
                }
            },
            || ty.is_sized(tcx, env),
            || {
                tcx.clauses_of(query.caller).clauses.iter().any(|(predicate,_)| {
            matches!(predicate.kind().skip_binder(), rustc_middle::ty::ClauseKind::Trait(bound)
                if bound.self_ty()==ty && crate::util::name::short_fn_name(tcx,bound.def_id())==trait_name)
        })
            },
        ))
    }

    pub(super) fn check_subslice_transmute<'tcx>(
        &self,
        vm_state: &VmExecutor<'tcx>,
        query: &QueryContext<'tcx>,
        property: &Property<'tcx>,
    ) -> CheckResult {
        let src = property.try_type_arg_at(0);
        let dst = property.try_type_arg_at(1);
        let src = src.map(|ty| vm_state.instantiate_callsite_ty(query, ty));
        let dst = dst.map(|ty| vm_state.instantiate_callsite_ty(query, ty));
        // A `SubsliceTransmute([T], [U])` contract declared by the caller licenses
        // the receiver slice's data allocation to be re-interpreted as `U`.  The
        // license is anchored to that allocation (`subslice_transmute_to`), so find
        // it through the receiver's provenance.
        let licensed = query
            .args
            .first()
            .map(|op| vm_state.value_of_operand(op))
            .and_then(|receiver| receiver.provenance)
            .and_then(|prov| vm_state.content(prov.alloc_id).facts.subslice_transmute_to);
        let element = |ty: Ty<'tcx>| match ty.kind_ref() {
            TyKind::Slice(elem) => *elem,
            _ => ty,
        };
        CheckResult::from_evidence(safety_tags::spec::SubsliceTransmute::check(
            src.map(element),
            dst.map(element),
            licensed,
            |s, d| {
                Self::is_simd_vector(*d)
                    && matches!(d.kind(),TyKind::Adt(_,args) if args.iter().any(|a| matches!(a.kind(),GenericArgKind::Type(t) if t==*s)))
            },
            |d| Self::all_bit_patterns_valid(*d),
            |t| vm_state.known_size_of_ty(*t),
        ))
    }

    /// Return true if `ty` is a SIMD vector (a `#[repr(simd)]` ADT such as
    /// `core::simd::Simd<T, N>`).
    fn is_simd_vector(ty: Ty<'_>) -> bool {
        if let TyKind::Adt(adt_def, _) = ty.kind() {
            return adt_def.repr().simd();
        }
        false
    }

    /// Returns true for integer and float types that accept all possible bit patterns
    /// as valid values.  Types like bool, char, and enums have restricted validity.
    /// Tuples and arrays are all-bit-patterns-valid iff every component is, so a
    /// widening `SubsliceTransmute` such as `[u8] -> [(usize, usize)]` (used by
    /// `memrchr`) is recognised.
    pub(super) fn all_bit_patterns_valid(ty: Ty<'_>) -> bool {
        match ty.kind_ref() {
            rustc_middle::ty::TyKind::Uint(_) => true,
            rustc_middle::ty::TyKind::Int(_) => true,
            rustc_middle::ty::TyKind::Float(_) => true,
            rustc_middle::ty::TyKind::RawPtr(..) => true,
            rustc_middle::ty::TyKind::Tuple(elems) => {
                elems.iter().all(|e| Self::all_bit_patterns_valid(e))
            }
            rustc_middle::ty::TyKind::Array(elem, _) => Self::all_bit_patterns_valid(*elem),
            _ => false,
        }
    }
}
