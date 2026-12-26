//! VM adapters for type-level `Send`/`Sync` property checks.

use crate::contract::Property;
use crate::proof::auto_trait::{
    atomic_update_check, contain_no_type_check, no_internal_mut_check, no_raw_ptr_check,
    ref_send_check, uni_internal_mut_check,
};
use crate::proof::result::{CheckResult, UnknownReason};
use crate::vm::query_context::QueryContext;
use crate::vm::state::VmExecutor;

use super::PropertyChecker;

impl PropertyChecker {
    /// `ContainNoType(T, bad1, bad2, ...)`: `T` must not structurally contain any of
    /// the named negative types.
    pub(super) fn check_contain_no_type<'tcx>(
        &self,
        vm_state: &VmExecutor<'tcx>,
        query: &QueryContext<'tcx>,
        property: &Property<'tcx>,
    ) -> CheckResult {
        let Some(args) = safety_tags::spec::ContainNoTypeArgs::from_property(property) else {
            return CheckResult::Unknown(UnknownReason::Unimplemented);
        };
        let negatives: Vec<_> = args.excluded.into_iter().map(str::to_owned).collect();
        contain_no_type_check(vm_state.tcx, args.t, &negatives, query.caller, false)
    }

    /// `NoRawPtr(T)`: `T` must have no raw pointers.
    pub(super) fn check_no_raw_ptr<'tcx>(
        &self,
        vm_state: &VmExecutor<'tcx>,
        query: &QueryContext<'tcx>,
        property: &Property<'tcx>,
    ) -> CheckResult {
        let Some(ty) = safety_tags::spec::NoRawPtrArgs::from_property(property).map(|args| args.t)
        else {
            return CheckResult::Unknown(UnknownReason::Unimplemented);
        };
        no_raw_ptr_check(vm_state.tcx, ty, query.caller, false)
    }

    /// `NoInternalMut(T)`: `T` must have no interior mutation through raw pointers.
    pub(super) fn check_no_internal_mut<'tcx>(
        &self,
        vm_state: &VmExecutor<'tcx>,
        _query: &QueryContext<'tcx>,
        property: &Property<'tcx>,
    ) -> CheckResult {
        let Some(ty) =
            safety_tags::spec::NoInternalMutArgs::from_property(property).map(|args| args.t)
        else {
            return CheckResult::Unknown(UnknownReason::Unimplemented);
        };
        no_internal_mut_check(vm_state.tcx, ty)
    }

    /// `UniInternalMut(T)`: `T`'s interior mutation must be unique (exclusive
    /// owner, no aliasing `Clone`).
    pub(super) fn check_uni_internal_mut<'tcx>(
        &self,
        vm_state: &VmExecutor<'tcx>,
        _query: &QueryContext<'tcx>,
        property: &Property<'tcx>,
    ) -> CheckResult {
        let Some(ty) =
            safety_tags::spec::UniInternalMutArgs::from_property(property).map(|args| args.t)
        else {
            return CheckResult::Unknown(UnknownReason::Unimplemented);
        };
        uni_internal_mut_check(vm_state.tcx, ty)
    }

    /// `AtomicUpdate(T)`: `T`'s raw-pointer updates are guarded by a
    /// synchronization primitive (`Mutex`/`RwLock`) or performed atomically
    /// (`Atomic*`).
    pub(super) fn check_atomic_update<'tcx>(
        &self,
        vm_state: &VmExecutor<'tcx>,
        query: &QueryContext<'tcx>,
        property: &Property<'tcx>,
    ) -> CheckResult {
        let Some(ty) =
            safety_tags::spec::AtomicUpdateArgs::from_property(property).map(|args| args.t)
        else {
            return CheckResult::Unknown(UnknownReason::Unimplemented);
        };
        atomic_update_check(vm_state.tcx, ty, query.caller, false)
    }

    /// `RefSend(T)`: every interior-mutability (`UnsafeCell`) / raw-pointer
    /// field of `T` must be guarded by a synchronization primitive.
    pub(super) fn check_ref_send<'tcx>(
        &self,
        vm_state: &VmExecutor<'tcx>,
        query: &QueryContext<'tcx>,
        property: &Property<'tcx>,
    ) -> CheckResult {
        let Some(ty) = safety_tags::spec::RefSendArgs::from_property(property).map(|args| args.t)
        else {
            return CheckResult::Unknown(UnknownReason::Unimplemented);
        };
        ref_send_check(vm_state.tcx, ty, query.caller, true)
    }
}
