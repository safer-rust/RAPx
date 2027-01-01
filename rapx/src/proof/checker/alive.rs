//! Prove current storage liveness and the required lifetime independently.

#[cfg(not(rapx_ty_kind_ref))]
use crate::compat::TyKindRef as _;
use crate::contract::{PlaceBase, Property, is_static_lifetime_ident, place::projected_ty};
use crate::proof::result::{CheckResult, UnknownReason};
use crate::vm::liveness::{
    fn_arg_ty, fn_return_region, fn_return_ty, region_outlives, region_outlives_implied,
};
use crate::vm::query_context::QueryContext;
use crate::vm::state::{AllocId, AllocKind, VmExecutor, VmValue};
use rustc_middle::{
    mir::Local,
    ty::{Region, TyKind},
};
use safety_tags::formula::MemoryLogic;
use safety_tags::spec::{Alive, AliveArgs, LifetimeArg};
use z3::Solver;

use super::PropertyChecker;

impl PropertyChecker {
    pub(super) fn check_alive<'tcx>(
        &self,
        vm_state: &VmExecutor<'tcx>,
        query: &QueryContext<'tcx>,
        property: &Property<'tcx>,
    ) -> CheckResult {
        let Some(args) = AliveArgs::from_property(property) else {
            return CheckResult::Unknown(UnknownReason::Unimplemented);
        };
        let (pointer, lifetime) = match args {
            AliveArgs::Storage(a) => (a.p, None),
            AliveArgs::Lifetime(a) => {
                if let Some(expr) = a.n
                    && let Some(n) = self.resolve_operand_term(vm_state, query, expr)
                    && vm_state.path_implies(&n.eq(vm_state.int(0)))
                {
                    return CheckResult::ProvedByRule;
                }
                (a.p, Some(a.lifetime))
            }
        };
        let Some(value) = pointer
            .expr()
            .and_then(|p| vm_state.callsite_contract_target_expr(&query.args, p))
        else {
            return CheckResult::Unknown(UnknownReason::Unimplemented);
        };
        // `Alive` on a struct does not implicitly target one of its pointer fields.
        if matches!(value.ty.kind(), TyKind::Adt(..)) {
            return CheckResult::Unknown(UnknownReason::UnsupportedProperty);
        }
        if lifetime.is_none() && self.empty_slice_storage(vm_state, &value) {
            return CheckResult::ProvedByRule;
        }
        let allocation = vm_state.allocation(&value);
        let live = Alive::check(
            value.facts.dangling,
            allocation.map(|id| vm_state.alive(id)),
        );
        let (Some(id), Some(true)) = (allocation, live) else {
            return CheckResult::from_evidence(live);
        };

        // Classify by the value's type: `resolve_origin` can classify a raw
        // pointer field as a reference when both share an allocation.
        let is_raw_ptr = matches!(value.ty.kind(), TyKind::RawPtr(..))
            || matches!(value.ty.kind(), TyKind::Pat(inner, _) if matches!(inner.kind(), TyKind::RawPtr(..)));
        let root_id = vm_state.root_alloc(id);
        let root = vm_state.alloc(root_id);
        let is_heap_ptr = is_raw_ptr && matches!(root.kind, AllocKind::Allocator { .. });
        let storage = if is_heap_ptr {
            self.check_heap_liveness(vm_state, &value, root_id)
        } else if is_raw_ptr && root.liveness.is_none() && root.is_raw_storage() {
            self.check_external_liveness(vm_state, &value, root_id)
        } else {
            CheckResult::ProvedByRule
        };

        let required_region = lifetime.and_then(|arg| match arg {
            LifetimeArg::Region(region) => Some(*region),
            LifetimeArg::Named(name) if is_static_lifetime_ident(name) => {
                Some(vm_state.tcx.lifetimes.re_static)
            }
            // A callee's unbound lifetime does not require a temporary
            // reborrow of a typed object to live for the caller's return.
            LifetimeArg::Named(_) if root.is_raw_storage() => {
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

        let check_lifetime = |required| {
            CheckResult::from_evidence(Alive::check_lifetime(
                || vm_state.source_region(id),
                required,
                outlives,
            ))
        };

        // A local owner rules out 'static even when the heap is live now.
        let lifetime = if is_heap_ptr && required_region == Some(vm_state.tcx.lifetimes.re_static) {
            CheckResult::from_evidence(Alive::check_heap_static_lifetime(has_local_owner(
                vm_state, root_id,
            )))
        } else {
            check_lifetime(required_region)
        };
        // An escaping reference must also satisfy the return type.
        let lifetime = if is_raw_ptr {
            lifetime
        } else {
            lifetime.and(check_lifetime(returned_region(vm_state, query, property)))
        };
        storage.and(lifetime)
    }

    fn check_heap_liveness<'tcx>(
        &self,
        vm_state: &VmExecutor<'tcx>,
        value: &VmValue<'tcx>,
        root_id: AllocId,
    ) -> CheckResult {
        let base = &vm_state.alloc(root_id).base;
        if value.facts.non_null
            && value
                .provenance
                .as_ref()
                .is_some_and(|p| p.offset.as_u64() == Some(0))
            && &value.z3_term == base
        {
            return CheckResult::ProvedByRule;
        }
        let solver = Solver::new();
        vm_state.assert_path_constraints(&solver);
        crate::proof::query::check_negated(&solver, &base.eq(&vm_state.int(0)))
    }

    fn check_external_liveness<'tcx>(
        &self,
        vm_state: &VmExecutor<'tcx>,
        value: &VmValue<'tcx>,
        root_id: AllocId,
    ) -> CheckResult {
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
        let matches_live_owner =
            vm_state.alloc(root_id).owning.is_some() && has_local_owner(vm_state, root_id);
        CheckResult::from_evidence(Alive::check_external_liveness(
            matches_live_reference,
            matches_live_owner,
            || vm_state.resolve_origin(value).is_some(),
        ))
    }
}

fn has_local_owner(vm_state: &VmExecutor<'_>, root_id: AllocId) -> bool {
    vm_state.local_allocations().any(|(local, header)| {
        !vm_state.alloc(header).dead
            && vm_state.container_data_alloc(header, vm_state.frame_body().local_decls[local].ty)
                == Some(root_id)
    })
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
