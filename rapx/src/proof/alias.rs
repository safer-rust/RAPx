//! Alias checks combining VM provenance with MIR hazard analysis.
//!
//! Trace a pointer's allocation back to its source, then check whether a
//! reference view, ownership transfer, read, or copy violates Alias.

mod access;
mod encapsulation;
mod hazard;
mod ownership;
mod read_memory;
pub(crate) mod slice;

use crate::analysis::dataflow::pointer_effect::{AliasProducer, HazardKind};
use crate::analysis::dataflow::{
    alias_tree::AliasTree,
    escape, liveness,
    origin::{self, FieldOrigin},
    pointer_effect,
};
use crate::compat::GenericArgsRef;
#[cfg(not(rapx_ty_kind_ref))]
use crate::compat::TyKindRef as _;
use crate::contract::ContractExpr;
use crate::def_ids::{diagnostic_api, lang_api};
use crate::util::def_use::PlaceKey;
use crate::util::mir_utils;
use crate::vm::origin::VmOriginKind;
use crate::vm::query_context::QueryContext;
use crate::vm::state::{AllocKind, OffsetKind, VmExecutor, VmValue};
use rustc_hir::def_id::DefId;
use rustc_middle::mir::{Local, Mutability, Operand, ProjectionElem, Rvalue, StatementKind};
use rustc_middle::ty::{Ty, TyKind};
use safety_tags::spec::{Access, Alias, AliasResult, BorrowRelation, ReadEffect, TransferEffect};
use z3::ast::{Ast, Bool, Int};

/// Result of an Alias check using VM state.
pub(crate) enum VmAliasResult {
    Proved,
    Failed(String),
    Unknown,
}

fn origin_alias_hazard_accepted<'tcx>(
    vm_state: &VmExecutor<'tcx>,
    origin_val: &VmValue<'tcx>,
) -> bool {
    origin_val
        .provenance_alloc_id()
        .is_some_and(|alloc_id| vm_state.has_alias_hazard(alloc_id))
}

/// The pointer must still denote the raw input itself, not a field or subrange.
fn forwarded_raw_input<'tcx>(vm: &VmExecutor<'tcx>, pointer: &VmValue<'tcx>) -> bool {
    let Some(source) = vm.source_param(pointer) else {
        return false;
    };
    vm.frame_body().local_decls[source].ty.is_raw_ptr()
        && vm.local_value(source).is_some_and(|input| {
            input.provenance_alloc_id() == pointer.provenance_alloc_id()
                && input.z3_term == pointer.z3_term
        })
}

/// Compare the produced reference with each live view. A known conflict
/// takes precedence over an undecided pair.
fn flow_xor_violation<'tcx>(
    vm_state: &VmExecutor<'tcx>,
    query: &QueryContext<'tcx>,
    origin_val: &VmValue<'tcx>,
    origin_arg: &Operand<'tcx>,
    kind: HazardKind,
    forwarded: bool,
    view_size: Option<Int>,
) -> Option<VmAliasResult> {
    let access = match kind {
        HazardKind::UniqueView => Access::Exclusive,
        HazardKind::SharedView => Access::Shared,
    };
    let statement = query.callee.is_none().then_some(query.stmt_index);
    let origin_place = mir_utils::operand_mir_place(origin_arg)?;
    let origin_local = origin_place.local;
    let origin_alloc = origin_val.provenance_alloc_id()?;
    let origin_root = vm_state.root_alloc(origin_alloc);
    let live = liveness::live_locals_at(
        vm_state.tcx,
        query.caller,
        query.block,
        statement.unwrap_or(usize::MAX),
        false,
        false,
    );
    let body = vm_state.frame_body();
    let mut undecided = false;
    for (local, val) in &vm_state.all_local_values() {
        // Statement queries see the just-written reference in the VM.
        // It cannot be a pre-existing view conflicting with itself.
        if *local == origin_local || (query.callee.is_none() && query.destination == Some(*local)) {
            continue;
        }
        if !live.contains(local) {
            continue;
        }
        let Some(prov) = &val.provenance else {
            continue;
        };
        let TyKind::Ref(_, pointee, mutability) = body.local_decls[*local].ty.kind_ref() else {
            continue;
        };
        let existing = if *mutability == Mutability::Mut {
            Access::Exclusive
        } else {
            Access::Shared
        };
        // Skip layout and solver queries for pairs that cannot conflict.
        if origin_root != vm_state.root_alloc(prov.alloc_id)
            || (access == Access::Shared && existing == Access::Shared)
        {
            continue;
        }
        let sizes = view_size.as_ref().and_then(|child| {
            let parent = reference_byte_size(vm_state, body.local_decls[*local].ty, || {
                vm_state.len_from_value(val)
            })?;
            Some((child, parent))
        });
        let overlaps = sizes.as_ref().and_then(|(child, parent)| {
            byte_ranges_may_overlap(vm_state, &origin_val.z3_term, child, &val.z3_term, parent)
        });
        if overlaps == Some(false) {
            continue;
        }
        let pointee_freeze = existing == Access::Shared && overlaps == Some(true) && {
            let env = crate::compat::typing_env_post_analysis(vm_state.tcx, query.caller);
            pointee.is_freeze(vm_state.tcx, env)
        };
        let relation = if existing == Access::Shared {
            BorrowRelation::Unknown
        } else if forwarded || !vm_state.alloc_derives_from(origin_alloc, prov.alloc_id) {
            // An unchanged raw input predates every local borrow.
            BorrowRelation::Independent
        } else if let Some((child, parent)) = sizes
            && origin_place.as_local().is_some()
            && hazard::inactive_parent_reborrow(
                vm_state.tcx,
                query.caller,
                query.block,
                statement,
                *local,
                origin_local,
            )
            && {
                let offset = &origin_val.z3_term - &val.z3_term;
                vm_state.path_implies(&Bool::and(&[offset.ge(0), (offset + child).le(parent)]))
            }
        {
            BorrowRelation::ValidReborrow
        } else {
            BorrowRelation::Unknown
        };
        let conflict = Alias::check_borrow(access, existing, overlaps, pointee_freeze, relation);
        match conflict {
            AliasResult::NoConflict => continue,
            AliasResult::Unknown => undecided = true,
            AliasResult::Conflict => {
                let label = |access| match access {
                    Access::Shared => "&",
                    Access::Exclusive => "&mut",
                };
                return Some(VmAliasResult::Failed(format!(
                    "producing {} while a live {} overlaps the same data",
                    label(access),
                    label(existing)
                )));
            }
        }
    }
    undecided.then_some(VmAliasResult::Unknown)
}

/// The bytes a reference of type `ref_ty` covers: its pointee, or `len()`
/// elements of a slice. `None` when the length or the layout is unknown.
fn reference_byte_size<'tcx>(
    vm_state: &VmExecutor<'tcx>,
    ref_ty: Ty<'tcx>,
    len: impl FnOnce() -> Option<Int>,
) -> Option<Int> {
    let pointee = mir_utils::pointee_ty(ref_ty)?;
    match pointee.kind_ref() {
        TyKind::Slice(elem) => Some(Int::mul(&[&len()?, &vm_state.size_sym_read(*elem)])),
        TyKind::Str => len(),
        TyKind::Alias(..) => None,
        _ if mir_utils::ty_has_type_param(pointee)
            || vm_state.known_size_of_ty(pointee).is_some() =>
        {
            Some(vm_state.size_sym_read(pointee))
        }
        _ => None,
    }
}

/// The condition that two references share a byte; `None` when the size of one
/// is not known. References to elements of one allocation are compared by
/// element index, which stays linear for a generic element size.
pub(super) fn references_overlap<'tcx>(
    vm_state: &VmExecutor<'tcx>,
    (left, left_ty): (&VmValue<'tcx>, Ty<'tcx>),
    (right, right_ty): (&VmValue<'tcx>, Ty<'tcx>),
) -> Option<Bool> {
    if left.provenance_alloc_id() == right.provenance_alloc_id()
        && let (Some((left_start, left_len, left_stride)), Some((right_start, right_len, stride))) = (
            element_range(vm_state, left, left_ty),
            element_range(vm_state, right, right_ty),
        )
        && left_stride.simplify() == stride.simplify()
    {
        return Some(Bool::and(&[
            &stride.gt(&vm_state.int(0)),
            &ranges_overlap(vm_state, &left_start, &left_len, &right_start, &right_len),
        ]));
    }
    let left_size = reference_byte_size(vm_state, left_ty, || vm_state.len_from_value(left))?;
    let right_size = reference_byte_size(vm_state, right_ty, || vm_state.len_from_value(right))?;
    Some(ranges_overlap(
        vm_state,
        &left.z3_term,
        &left_size,
        &right.z3_term,
        &right_size,
    ))
}

/// The elements a reference covers, as its first index, length and stride in
/// its allocation, when its address was computed by element index.
fn element_range<'tcx>(
    vm_state: &VmExecutor<'tcx>,
    value: &VmValue<'tcx>,
    ref_ty: Ty<'tcx>,
) -> Option<(Int, Int, Int)> {
    let Some(OffsetKind::Element { index, stride }) = &value.provenance.as_ref()?.offset_kind
    else {
        return None;
    };
    let pointee = mir_utils::pointee_ty(ref_ty)?;
    let (elem_ty, len) = match pointee.kind_ref() {
        TyKind::Slice(elem) => (*elem, vm_state.len_from_value(value)?),
        TyKind::Str | TyKind::Alias(..) => return None,
        _ => (pointee, vm_state.int(1)),
    };
    (vm_state.size_sym_read(elem_ty).simplify() == stride.simplify())
        .then(|| (index.clone(), len, stride.clone()))
}

/// `[a, a + a_size)` and `[b, b + b_size)` have a common point.
fn ranges_overlap<'tcx>(
    vm_state: &VmExecutor<'tcx>,
    a: &Int,
    a_size: &Int,
    b: &Int,
    b_size: &Int,
) -> Bool {
    safety_tags::spec::NonOverlap::check_regions(vm_state, a, a_size, b, b_size).not()
}

/// Whether `[a, a + a_size)` and `[b, b + b_size)` may share a byte on this
/// path; `None` when the solver cannot tell.
fn byte_ranges_may_overlap<'tcx>(
    vm_state: &VmExecutor<'tcx>,
    a: &Int,
    a_size: &Int,
    b: &Int,
    b_size: &Int,
) -> Option<bool> {
    let solver = z3::Solver::new();
    vm_state.assert_overlap_query(&solver);
    solver.assert(&ranges_overlap(vm_state, a, a_size, b, b_size));
    match crate::solver::check(&solver) {
        z3::SatResult::Unsat => Some(false),
        z3::SatResult::Sat => Some(true),
        z3::SatResult::Unknown => None,
    }
}

/// Run the full alias hazard check for the VM backend.
///
/// This is the function the `PropertyChecker::check_alias` delegates to.
pub(crate) fn check_alias_vm<'tcx>(
    vm_state: &VmExecutor<'tcx>,
    query: &QueryContext<'tcx>,
    target: &ContractExpr<'tcx>,
) -> VmAliasResult {
    let producer = query
        .callee
        .and_then(|callee| pointer_effect::alias_producer(vm_state.tcx, callee));
    // Creating a mutable view requires write permission over its range,
    // even if the caller never writes through the resulting reference.
    let slice_len = query
        .callee
        .filter(|callee| diagnostic_api::is_slice_from_raw_parts_mut(vm_state.tcx, *callee))
        .and_then(|_| query.args.get(1))
        .map(|len| vm_state.value_of_operand(len).z3_term);
    // A projected contract names the pointee, while the receiver may only
    // borrow its wrapper. Check permissions and conflicts on the same value.
    let view_pointer = match producer {
        Some(AliasProducer::View(_, source)) => {
            let Some(arg) = query.args.get(source) else {
                return VmAliasResult::Unknown;
            };
            if matches!(target, ContractExpr::Place(place) if !place.projections.is_empty()) {
                vm_state.callsite_contract_target_expr(&query.args, target)
            } else {
                Some(vm_state.value_of_operand(arg))
            }
        }
        _ if query.is_mut_ref => vm_state.callsite_contract_target_expr(&query.args, target),
        _ => None,
    };
    let writable = if query.is_mut_ref
        || matches!(
            producer,
            Some(AliasProducer::View(HazardKind::UniqueView, _))
        ) {
        view_pointer
            .as_ref()
            .and_then(|ptr| vm_state.permits_write(ptr, slice_len.as_ref(), query.caller))
    } else {
        Some(true)
    };
    if writable == Some(false) {
        return VmAliasResult::Failed(
            "&mut through a shared reference writes immutable data".into(),
        );
    }
    match check_alias_exclusivity(vm_state, query, view_pointer, producer) {
        VmAliasResult::Proved if writable.is_none() => VmAliasResult::Unknown,
        result => result,
    }
}

fn check_alias_exclusivity<'tcx>(
    vm_state: &VmExecutor<'tcx>,
    query: &QueryContext<'tcx>,
    view_pointer: Option<VmValue<'tcx>>,
    producer: Option<AliasProducer>,
) -> VmAliasResult {
    if query.callee.is_none() {
        return check_deref_alias(vm_state, query);
    }
    let Some(producer) = producer else {
        return VmAliasResult::Unknown;
    };

    match producer {
        AliasProducer::View(kind, source_arg) => {
            let Some(pointer) = view_pointer else {
                return VmAliasResult::Unknown;
            };
            check_view_alias(vm_state, query, kind, source_arg, pointer)
        }
        AliasProducer::OwnershipTransfer(source_arg) => {
            check_ownership_transfer_alias(vm_state, query, source_arg)
        }
        AliasProducer::ReadMemory(source_arg) | AliasProducer::CopyMemory(source_arg) => {
            let Some(source) = query.args.get(source_arg) else {
                return VmAliasResult::Unknown;
            };
            let value = vm_state.value_of_operand(source);
            // The enclosing contract delegates this source hazard to its caller.
            if origin_alias_hazard_accepted(vm_state, &value) {
                return VmAliasResult::Proved;
            }
            let is_copy = match value.ty.kind_ref() {
                TyKind::RawPtr(pointee, _) => {
                    let env = crate::compat::typing_env_post_analysis(vm_state.tcx, query.caller);
                    vm_state.tcx.type_is_copy_modulo_regions(env, *pointee)
                }
                _ => false,
            };
            let effect = if !is_copy && matches!(producer, AliasProducer::ReadMemory(_)) {
                read_effect(vm_state, query, source, &value)
            } else {
                ReadEffect::Unknown
            };
            let result = if matches!(producer, AliasProducer::CopyMemory(_)) {
                Alias::check_copy(is_copy)
            } else {
                Alias::check_read(is_copy, effect)
            };
            match result {
                AliasResult::NoConflict => VmAliasResult::Proved,
                AliasResult::Unknown => VmAliasResult::Unknown,
                AliasResult::Conflict => VmAliasResult::Failed(match effect {
                    ReadEffect::BothDropped => "both copies from ptr::read release the same Box",
                    _ => "read API value escapes while the source pointer persists — structural alias hazard",
                }.into()),
            }
        }
    }
}

fn check_deref_alias<'tcx>(
    vm_state: &VmExecutor<'tcx>,
    query: &QueryContext<'tcx>,
) -> VmAliasResult {
    let Some(origin_arg) = query.args.first() else {
        return VmAliasResult::Unknown;
    };
    let tcx = vm_state.tcx;
    let caller = query.caller;
    let body = vm_state.frame_body();
    let kind = if query.is_mut_ref {
        HazardKind::UniqueView
    } else {
        HazardKind::SharedView
    };
    let tree = std::cell::LazyCell::new(|| AliasTree::build(tcx, caller));
    if let Some(site) = hazard::ViewSite::from_query(query, kind, None)
        && let Some(place) = mir_utils::operand_place(origin_arg)
        && let Some(reason) = hazard::local_hazard_violation(tcx, site, &[place], &tree)
    {
        return VmAliasResult::Failed(reason);
    }

    // Existing borrows can conflict even without a resolved root local.
    let origin_val = vm_state.value_of_operand(origin_arg);
    let delegated = origin_alias_hazard_accepted(vm_state, &origin_val);
    let forwarded = forwarded_raw_input(vm_state, &origin_val);
    if !delegated || forwarded {
        let view_size = query.destination.and_then(|dest| {
            reference_byte_size(vm_state, body.local_decls[dest].ty, || {
                vm_state.len_from_value(&origin_val)
            })
        });
        if let Some(result) = flow_xor_violation(
            vm_state,
            query,
            &origin_val,
            origin_arg,
            kind,
            forwarded,
            view_size,
        ) {
            return result;
        }
    }
    let paths = std::cell::LazyCell::new(|| {
        escape::destination_return_paths(tcx, caller, query.destination)
    });
    let resolved = std::cell::LazyCell::new(|| {
        let place = mir_utils::operand_mir_place(origin_arg)?;
        let (root, fields) = tree.resolve_local_to_root(place.local);
        Some(PlaceKey::from_origin(root, fields))
    });
    let escaped_parameter = || {
        if paths.is_empty() {
            return None;
        }
        let place = resolved.as_ref()?;
        let root = place.local()?;
        mir_utils::arg_of_local(root, body.arg_count)?;
        Some((root, place))
    };
    let field = std::cell::LazyCell::new(|| {
        let place = resolved.as_ref()?;
        if place.fields.is_empty() {
            return None;
        }
        origin::self_field_origin(tcx, caller, place)
    });
    if let Some(origin) = vm_state.resolve_origin(&origin_val) {
        if matches!(origin.kind, VmOriginKind::MutRef | VmOriginKind::SharedRef) {
            let shared = origin.kind == VmOriginKind::SharedRef;
            let invalid_write = || {
                VmAliasResult::Failed(
                    "&mut deref through a shared reference writes immutable data".into(),
                )
            };
            if shared && query.is_mut_ref {
                return invalid_write();
            }
            let Some((root, place)) = escaped_parameter() else {
                return VmAliasResult::Proved;
            };
            if place.fields.is_empty() {
                if let Some(reason) = escape_region_violation(tcx, caller, &paths, root.as_usize())
                {
                    return VmAliasResult::Failed(reason);
                }
            } else if query.is_mut_ref {
                // A raw field cannot grant mutable access through a shared receiver.
                if matches!(
                    body.local_decls[root].ty.kind(),
                    TyKind::Ref(_, _, Mutability::Not)
                ) {
                    return invalid_write();
                }
            } else if shared
                && !delegated
                && let Some(field) = field.as_ref()
            {
                return check_escaped_field(tcx, caller, field, kind);
            }
            return VmAliasResult::Proved;
        }
        // A raw parameter supplies no borrow guarantee for an escaping view.
        if origin.kind == VmOriginKind::RawPtr && origin.local.as_usize() <= body.arg_count {
            return if delegated || paths.is_empty() {
                VmAliasResult::Proved
            } else {
                VmAliasResult::Unknown
            };
        }
    }
    if let Some(id) = origin_val.provenance_alloc_id() {
        if vm_state.allocation_is_dead(id) {
            return VmAliasResult::Failed("borrow of dead storage".into());
        }
        // A live allocation can support a local borrow without granting a return lifetime.
        let storage = vm_state.alloc(vm_state.root_alloc(id));
        let local_storage = matches!(storage.kind, AllocKind::Allocator { .. })
            || storage.owning.as_ref() == Some(&origin_val.z3_term);
        if !storage.is_raw_storage() || (local_storage && paths.is_empty()) {
            return VmAliasResult::Proved;
        }
    } else if escaped_parameter().is_some()
        && let Some(field) = field.as_ref()
    {
        return check_escaped_field(tcx, caller, field, kind);
    }
    if !query.is_mut_ref
        && let Some(field) = field.as_ref()
        && is_self_field_shared_ref(tcx, caller, field) == Some(true)
    {
        return VmAliasResult::Proved;
    }
    VmAliasResult::Unknown
}

fn check_view_alias<'tcx>(
    vm_state: &VmExecutor<'tcx>,
    query: &QueryContext<'tcx>,
    kind: HazardKind,
    source_arg: usize,
    origin_val: VmValue<'tcx>,
) -> VmAliasResult {
    let Some(origin_arg) = query.args.get(source_arg) else {
        return VmAliasResult::Unknown;
    };
    let tcx = vm_state.tcx;
    let caller = query.caller;
    let call_block = query.block;
    let destination = query.destination;

    // A slice view's length is the argument after its data pointer.
    let len_arg = if source_arg == 0 {
        query.args.get(1)
    } else {
        None
    };

    // Only a raw slice constructor guarantees that its second argument
    // gives the result length. Other APIs may use it for unrelated data.
    let view_size = destination.and_then(|dest| {
        reference_byte_size(vm_state, vm_state.frame_body().local_decls[dest].ty, || {
            if !slice::is_raw_slice_call(tcx, vm_state.frame_body(), call_block) {
                return None;
            }
            len_arg.map(|op| vm_state.value_of_operand(op).z3_term)
        })
    });
    let delegated = origin_alias_hazard_accepted(vm_state, &origin_val);
    let forwarded = forwarded_raw_input(vm_state, &origin_val);
    if (!delegated || forwarded)
        && let Some(result) = flow_xor_violation(
            vm_state,
            query,
            &origin_val,
            origin_arg,
            kind,
            forwarded,
            view_size,
        )
    {
        return result;
    }

    let Some(place) = mir_utils::operand_mir_place(origin_arg) else {
        return VmAliasResult::Unknown;
    };
    let tree = AliasTree::build(tcx, caller);
    let origin_place = PlaceKey::from_mir_place(place);
    let resolved_origin = origin::resolve_mir_place_tree(&tree, place);
    // Borrow provenance cannot rule out a later conflicting raw access.
    if let Some(site) = hazard::ViewSite::from_query(query, kind, len_arg) {
        let mut origins = vec![origin_place.clone()];
        if resolved_origin != origin_place {
            origins.push(resolved_origin.clone());
        }
        if let Some(reason) = hazard::local_hazard_violation(tcx, site, &origins, &tree) {
            return VmAliasResult::Failed(reason);
        }
    }

    let paths =
        std::cell::LazyCell::new(|| escape::destination_return_paths(tcx, caller, destination));
    if let Some(origin) = vm_state.resolve_origin(&origin_val) {
        match (kind, origin.kind) {
            (_, VmOriginKind::MutRef) | (HazardKind::SharedView, VmOriginKind::SharedRef) => {
                // Aliasing-safe, but if the view escapes to the return, its
                // claimed region must not outlive the region of the parameter
                // it comes from, also through a local re-borrow like `rest`.
                let source = vm_state.source_param(&origin_val).unwrap_or(origin.local);
                if let Some(reason) =
                    escape_region_violation(tcx, caller, &paths, source.as_usize())
                {
                    return VmAliasResult::Failed(reason);
                }
                return VmAliasResult::Proved;
            }
            (HazardKind::UniqueView, VmOriginKind::SharedRef) => {
                // `&T` → `&mut T` violates shared-XOR-mutable regardless of
                // field encapsulation: the caller can re-enter the method and
                // obtain a second `&mut` to the same data.
                return VmAliasResult::Failed(
                    "shared reference cannot produce a unique mutable view".into(),
                );
            }
            _ => {}
        }
    }

    if (delegated && forwarded) || paths.is_empty() {
        return VmAliasResult::Proved;
    }

    // A raw field can be encapsulated by a mutable receiver. The receiver
    // must actually be the source, and its borrow must cover the return.
    if let Some(local) = resolved_origin.local()
        && mir_utils::arg_of_local(local, vm_state.frame_body().arg_count).is_some()
        && let TyKind::Ref(_, _, mutability) =
            vm_state.frame_body().local_decls[local].ty.kind_ref()
        && (resolved_origin.fields.is_empty() || *mutability == Mutability::Mut)
        && (kind == HazardKind::SharedView || *mutability == Mutability::Mut)
    {
        if let Some(reason) = escape_region_violation(tcx, caller, &paths, local.as_usize()) {
            return VmAliasResult::Failed(reason);
        }
        return VmAliasResult::Proved;
    }
    let field_origin =
        resolve_escaped_field_origin(tcx, caller, &resolved_origin, &origin_place, query);
    if let Some(sfo) = field_origin {
        return check_escaped_field(tcx, caller, &sfo, kind);
    }
    let any_field = origin::any_struct_field_origin(tcx, caller, &resolved_origin)
        .or_else(|| origin::any_struct_field_origin(tcx, caller, &origin_place));
    if let Some(sfo) = any_field {
        return check_escaped_field(tcx, caller, &sfo, kind);
    }
    if let Some(reason) = hazard::private_fn_callsite_delegation(tcx, caller, &origin_place, kind) {
        return VmAliasResult::Failed(reason);
    }
    // A unique view that escapes with a raw-pointer origin not backed by a
    // private struct field is a hazard.
    if kind == HazardKind::UniqueView {
        return VmAliasResult::Failed(format!(
            "returned unique view escapes while the original pointer is not owned by a private self field [origin={:?}]",
            origin_place
        ));
    }

    VmAliasResult::Unknown
}

/// Check the source lifetime against every return field carrying the view.
fn escape_region_violation(
    tcx: rustc_middle::ty::TyCtxt<'_>,
    caller: DefId,
    paths: &[escape::VariantFieldPath],
    local: usize,
) -> Option<String> {
    if paths.is_empty() {
        return None;
    }
    // MIR `local_decls` erases lifetime regions (`ReErased`), so take the
    // precise (late-bound-liberated) regions from the function signature.
    let src_region = crate::vm::liveness::fn_arg_ty(tcx, caller, local.checked_sub(1)?).and_then(
        |ty| match ty.kind_ref() {
            rustc_middle::ty::TyKind::Ref(region, _, _) => Some(*region),
            _ => None,
        },
    )?;
    // Compare with the region of the returned reference the view flows into,
    // which may be stored in a tuple, an array or an ADT.
    for path in paths {
        let Some(ret_region) = crate::vm::liveness::fn_return_region_at(tcx, caller, path) else {
            continue;
        };
        if crate::vm::liveness::region_outlives(tcx, caller, src_region, ret_region) {
            continue;
        }
        return Some(format!(
            "returned region `{ret_region:?}` outlives the source reference's region `{src_region:?}`"
        ));
    }
    None
}

fn self_field_origin(
    tcx: rustc_middle::ty::TyCtxt<'_>,
    struct_def_id: DefId,
    field_index: usize,
) -> Option<FieldOrigin> {
    let field = tcx.adt_def(struct_def_id).all_fields().nth(field_index)?;
    Some(FieldOrigin {
        struct_def_id,
        field_index,
        field_name: field.name.to_string(),
    })
}

/// Find a self field origin through the query argument or a copied local.
fn find_struct_field_origin_for_param<'tcx>(
    tcx: rustc_middle::ty::TyCtxt<'tcx>,
    caller: DefId,
    query: &QueryContext<'tcx>,
) -> Option<FieldOrigin> {
    let body = tcx.optimized_mir(caller);
    let (adt_def, _) = self_adt(tcx, caller)?;

    let arg0 = query.args.first()?;
    let arg_place = match arg0 {
        Operand::Copy(p) | Operand::Move(p) => p,
        _ => return None,
    };

    if !arg_place.projection.is_empty() && arg_place.local == Local::from_usize(1) {
        let field_index = arg_place.projection.iter().find_map(|p| match p {
            ProjectionElem::Field(idx, _) => Some(idx.as_usize()),
            _ => None,
        });
        if let Some(field_index) = field_index {
            return self_field_origin(tcx, adt_def, field_index);
        }
    }

    let arg_local = arg_place.local;
    if arg_place.projection.is_empty() && arg_local != Local::from_usize(1) {
        for block in body.basic_blocks.iter() {
            for stmt in &block.statements {
                let StatementKind::Assign(assign) = &stmt.kind else {
                    continue;
                };
                let (target, rvalue) = assign.as_ref();
                if target.local != arg_local {
                    continue;
                }
                let source = match rvalue {
                    Rvalue::Use(Operand::Copy(p) | Operand::Move(p), ..) => p,
                    Rvalue::CopyForDeref(p) => p,
                    _ => continue,
                };
                if source.local != Local::from_usize(1) {
                    continue;
                }
                let field_index = source.projection.iter().find_map(|p| match p {
                    ProjectionElem::Field(idx, _) => Some(idx.as_usize()),
                    _ => None,
                });
                let Some(field_index) = field_index else {
                    continue;
                };
                return self_field_origin(tcx, adt_def, field_index);
            }
        }
    }

    None
}

/// Check whether a self field's type is a shared reference (`&T` or `&[T]`).
/// Used by raw-ptr-deref alias checks to prove shared views are safe when the
/// underlying field is a shared reference.
fn is_self_field_shared_ref(
    tcx: rustc_middle::ty::TyCtxt<'_>,
    caller: DefId,
    origin: &FieldOrigin,
) -> Option<bool> {
    let (adt_def, args) = self_adt(tcx, caller)?;
    if adt_def != origin.struct_def_id {
        return Some(false);
    }
    let adt = tcx.adt_def(adt_def);
    let field = adt.all_fields().nth(origin.field_index)?;
    let field_ty = mir_utils::field_ty(tcx, field, args);
    Some(matches!(
        field_ty.kind(),
        rustc_middle::ty::TyKind::Ref(_, _, rustc_middle::ty::Mutability::Not)
    ))
}

/// Shared escape + field-encapsulation check: a view that escapes and traces to
/// a struct field is safe only if the field is private and not written/exposed
/// by safe code. A unique (`&mut`) view escaping through a private raw field is
/// still unsound — the caller can re-enter and obtain a second `&mut`.
fn check_escaped_field(
    tcx: rustc_middle::ty::TyCtxt<'_>,
    caller: DefId,
    sfo: &FieldOrigin,
    kind: HazardKind,
) -> VmAliasResult {
    if let Some(reason) = encapsulation::escaped_self_field_violation(tcx, caller, sfo) {
        return VmAliasResult::Failed(reason);
    }
    if kind == HazardKind::UniqueView {
        return VmAliasResult::Failed("unique view escapes through a private raw field".into());
    }
    VmAliasResult::Proved
}

/// Resolve the struct field an escaping view came from: try the derivation tree
/// first (via the resolved and raw origins), then fall back to self-type
/// heuristics when tree resolution fails to reach a field.
fn resolve_escaped_field_origin<'tcx>(
    tcx: rustc_middle::ty::TyCtxt<'tcx>,
    caller: DefId,
    resolved_origin: &PlaceKey,
    origin_place: &PlaceKey,
    query: &QueryContext<'tcx>,
) -> Option<FieldOrigin> {
    origin::self_field_origin(tcx, caller, resolved_origin)
        .or_else(|| origin::self_field_origin(tcx, caller, origin_place))
        .or_else(|| find_struct_field_origin_for_param(tcx, caller, query))
}

/// Extract the `&self`/`&mut self` receiver's ADT (peeling one reference layer),
/// or `None` for non-ADT receivers.  Shared by the struct-field origin heuristics.
fn self_adt<'tcx>(
    tcx: rustc_middle::ty::TyCtxt<'tcx>,
    caller: DefId,
) -> Option<(DefId, GenericArgsRef<'tcx>)> {
    let body = tcx.optimized_mir(caller);
    if body.arg_count == 0 {
        return None;
    }
    let self_ty = body.local_decls[Local::from_usize(1)].ty;
    let inner = match self_ty.kind_ref() {
        rustc_middle::ty::TyKind::Ref(_, inner, _) => *inner,
        _ => return None,
    };
    origin::adt_from_ty(inner)
}

fn check_ownership_transfer_alias<'tcx>(
    vm_state: &VmExecutor<'tcx>,
    query: &QueryContext<'tcx>,
    source_arg: usize,
) -> VmAliasResult {
    let origin = query
        .args
        .get(source_arg)
        .and_then(mir_utils::operand_place);
    let observation = origin.as_ref().and_then(|place| {
        ownership::ownership_transfer_observation(
            vm_state.tcx,
            query.caller,
            query.block,
            query.destination,
            place,
        )
    });
    let (effect, reason) = match observation {
        Some((effect, reason)) => (effect, reason),
        None if origin.is_some() => (TransferEffect::Isolated, String::new()),
        None => (TransferEffect::Unknown, String::new()),
    };
    match Alias::check_ownership_transfer(effect) {
        AliasResult::NoConflict => VmAliasResult::Proved,
        AliasResult::Unknown => VmAliasResult::Unknown,
        AliasResult::Conflict => VmAliasResult::Failed(reason),
    }
}

/// Collect evidence about the read result and the original storage.
fn read_effect<'tcx>(
    vm_state: &VmExecutor<'tcx>,
    query: &QueryContext<'tcx>,
    origin_arg: &Operand<'tcx>,
    origin_val: &VmValue<'tcx>,
) -> ReadEffect {
    let tcx = vm_state.tcx;
    if query
        .callee
        .is_some_and(|callee| diagnostic_api::is_ptr_read(tcx, callee))
        && let Some(id) = origin_val.provenance_alloc_id()
        && let root = vm_state.root_alloc(id)
        && vm_state
            .alloc(root)
            .element_ty
            .as_ty()
            .and_then(|ty| ty.ty_adt_def())
            .is_some_and(|adt| lang_api::matches(tcx, adt.did(), lang_api::LangItem::ManuallyDrop))
    {
        if let Some((local, _)) = vm_state.local_allocations().find(|&(_, id)| id == root) {
            if let Some(provenance) = &origin_val.provenance
                && vm_state.storage_location(id, &provenance.offset).1.as_u64() == Some(0)
                && read_memory::both_copies_are_dropped(tcx, query, local)
            {
                return ReadEffect::BothDropped;
            }
            if let Some(&source) = mir_utils::operand_mir_place(origin_arg)
                && read_memory::source_is_abandoned(tcx, query, local, source)
            {
                return ReadEffect::SourceAbandoned;
            }
        }
        return ReadEffect::Unknown;
    }

    if escape::destination_flows_to_return(tcx, query.caller, query.destination) {
        ReadEffect::Returned
    } else {
        ReadEffect::Local
    }
}
