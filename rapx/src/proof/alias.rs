//! Alias checks combining VM provenance with MIR hazard analysis.
//!
//! Trace a pointer's allocation back to its source, then check whether a
//! reference view, ownership transfer, read, or copy violates Alias.

mod access;
mod encapsulation;
mod hazard;
mod ownership;
mod read_memory;
mod slice;
pub(crate) use access::AccessOverlap;
pub(crate) use hazard::{AliasTrace, ViewSite};
pub(crate) use slice::ViewUse;

use crate::analysis::dataflow::pointer_effect::{AliasProducer, HazardKind};
use crate::analysis::dataflow::{
    alias_tree::AliasTree, escape, liveness, origin, pointer_copy, pointer_effect,
};
#[cfg(not(rapx_ty_kind_ref))]
use crate::compat::TyKindRef as _;
use crate::contract::ContractExpr;
use crate::def_ids::diagnostic_api;
use crate::proof::result::{CheckResult, UnknownReason};
use crate::util::def_use::PlaceKey;
use crate::util::mir_utils;
use crate::vm::origin::VmOriginKind;
use crate::vm::query_context::QueryContext;
use crate::vm::state::{AllocKind, OffsetKind, VmExecutor, VmValue};
use rustc_hir::def_id::DefId;
use rustc_middle::mir::{Local, Mutability, Operand};
use rustc_middle::ty::{Ty, TyKind};
use safety_tags::spec::{Access, AccessEvent, Alias, Alive, LiveAlias};
use z3::ast::{Ast, Bool, Int};

fn view_access(kind: HazardKind) -> Access {
    match kind {
        HazardKind::UniqueView => Access::Exclusive,
        HazardKind::SharedView => Access::Shared,
    }
}

const UNKNOWN: CheckResult = CheckResult::Unknown(UnknownReason::Unimplemented);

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

/// Locals present on this VM path at the checkpoint. A statement
/// query already contains its result, which must not alias itself.
fn live_bindings<'a, 'tcx>(
    vm: &'a VmExecutor<'tcx>,
    query: &QueryContext<'tcx>,
    ownership_transfer: bool,
) -> impl Iterator<Item = Local> + 'a {
    let statement = query.callee.is_none();
    let destination = query.destination;
    let live = liveness::live_locals_at(
        vm.tcx,
        query.caller,
        query.block,
        if statement {
            query.stmt_index
        } else {
            usize::MAX
        },
        // Ownership also excludes live inputs and tracks their moves.
        ownership_transfer,
        ownership_transfer,
    );
    vm.local_allocations().filter_map(move |(local, id)| {
        ((!statement || destination != Some(local))
            && live.contains(&local)
            && !vm.allocation_is_dead(id))
        .then_some(local)
    })
}

/// Collect the references present at the checkpoint without solving
/// their compatibility separately from later accesses.
fn collect_borrows<'tcx>(
    trace: &mut AliasTrace,
    vm_state: &VmExecutor<'tcx>,
    query: &QueryContext<'tcx>,
    origin_val: &VmValue<'tcx>,
    origin_place: &rustc_middle::mir::Place<'tcx>,
    forwarded: bool,
    view_size: Option<Int>,
    suffixes: &[Vec<rustc_middle::mir::BasicBlock>],
) {
    let statement = query.callee.is_none().then_some(query.stmt_index);
    let origin_local = origin_place.local;
    let origin_alloc = origin_val.provenance_alloc_id();
    let body = vm_state.frame_body();
    for local in live_bindings(vm_state, query, false) {
        if local == origin_local {
            continue;
        }
        let TyKind::Ref(_, pointee, mutability) = body.local_decls[local].ty.kind_ref() else {
            continue;
        };
        // Provenance is needed only for an actual pair. A raw field may
        // have no allocation ID and still have no competing local borrow.
        let Some(val) = vm_state.local_value(local) else {
            continue;
        };
        let allocations = origin_alloc.zip(val.provenance_alloc_id());
        if allocations.is_some_and(|(a, b)| vm_state.root_alloc(a) != vm_state.root_alloc(b)) {
            continue;
        }
        let sizes = allocations.and(view_size.as_ref()).and_then(|child| {
            let parent = reference_byte_size(vm_state, body.local_decls[local].ty, || {
                vm_state.len_from_value(val)
            })?;
            Some((child, parent))
        });
        let memory_overlap = sizes.as_ref().map(|(child, parent)| {
            ranges_overlap(vm_state, &origin_val.z3_term, child, &val.z3_term, parent)
        });
        let access = if *mutability == Mutability::Not {
            // An exclusive view may need evidence about interior mutability.
            if matches!(
                trace.events.first(),
                Some(AccessEvent::Borrow(Access::Exclusive))
            ) {
                let env = crate::compat::typing_env_post_analysis(vm_state.tcx, query.caller);
                if !pointee.is_freeze(vm_state.tcx, env) {
                    trace.incomplete |= memory_overlap.unwrap_or_else(|| Bool::from_bool(true));
                    continue;
                }
            }
            Access::Shared
        } else if !forwarded && allocations.is_some_and(|(a, b)| vm_state.alloc_derives_from(a, b))
        {
            let inactive = origin_place.as_local().is_some()
                && hazard::inactive_parent_reborrow(
                    vm_state.tcx,
                    query.caller,
                    suffixes,
                    statement,
                    local,
                    origin_local,
                );
            // A contained reborrow from an inactive parent is permitted.
            // Only potentially overlapping, unproven cases remain unresolved.
            let mut unresolved = memory_overlap.unwrap_or_else(|| Bool::from_bool(true));
            if let (true, Some((child, parent))) = (inactive, sizes) {
                let offset = &origin_val.z3_term - &val.z3_term;
                unresolved &= Bool::and(&[offset.ge(0), (offset + child).le(parent)]).not();
            }
            trace.incomplete |= unresolved;
            continue;
        } else {
            Access::Exclusive
        };
        trace.state.other_aliases.push(LiveAlias {
            access,
            guard: Bool::from_bool(true),
            memory_overlap,
        });
    }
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

/// Run the full alias hazard check for the VM backend.
///
/// This is the function the `PropertyChecker::check_alias` delegates to.
pub(crate) fn check_alias_vm<'tcx>(
    vm_state: &VmExecutor<'tcx>,
    query: &QueryContext<'tcx>,
    target: &ContractExpr<'tcx>,
    suffixes: &[Vec<rustc_middle::mir::BasicBlock>],
) -> CheckResult {
    let producer = match query.callee {
        Some(callee) => {
            let Some(producer) = pointer_effect::alias_producer(vm_state.tcx, callee) else {
                return UNKNOWN;
            };
            producer
        }
        None if query.is_mut_ref => AliasProducer::View(HazardKind::UniqueView, 0),
        None => AliasProducer::View(HazardKind::SharedView, 0),
    };
    match producer {
        AliasProducer::View(kind, source) => {
            let Some(arg) = query.args.get(source) else {
                return UNKNOWN;
            };
            // A projected contract names the pointee, not its wrapper.
            let target_value = || vm_state.callsite_contract_target_expr(&query.args, target);
            let pointer = if query.callee.is_some()
                && matches!(target, ContractExpr::Place(place) if !place.projections.is_empty())
            {
                let Some(pointer) = target_value() else {
                    return UNKNOWN;
                };
                pointer
            } else {
                vm_state.value_of_operand(arg)
            };
            // A unique borrow needs write permission even without a later write.
            let writable = if kind == HazardKind::UniqueView {
                let len = query
                    .callee
                    .filter(|id| diagnostic_api::is_slice_from_raw_parts_mut(vm_state.tcx, *id))
                    .and_then(|_| query.args.get(1))
                    .map(|op| vm_state.value_of_operand(op).z3_term);
                let permits =
                    |ptr: &VmValue<'tcx>| vm_state.permits_write(ptr, len.as_ref(), query.caller);
                if query.callee.is_none() {
                    target_value().as_ref().and_then(permits)
                } else {
                    permits(&pointer)
                }
            } else {
                Some(true)
            };
            if writable == Some(false) {
                crate::rap_debug!("Alias: unique view lacks write permission");
            }
            check_view_alias(vm_state, query, kind, source, arg, pointer, suffixes)
                .and(CheckResult::from_evidence(writable))
        }
        AliasProducer::OwnershipTransfer(source_arg) => {
            let Some(source) = query.args.get(source_arg) else {
                return UNKNOWN;
            };
            let Some(place) = mir_utils::operand_mir_place(source) else {
                return UNKNOWN;
            };
            let pointer = vm_state.value_of_operand(source);
            ownership::explore(vm_state, query, place, &pointer, suffixes).check(vm_state)
        }
        AliasProducer::ReadMemory(source_arg) | AliasProducer::CopyMemory(source_arg) => {
            let Some(source) = query.args.get(source_arg) else {
                return UNKNOWN;
            };
            let value = vm_state.value_of_operand(source);
            // The enclosing contract delegates this source hazard to its caller.
            if origin_alias_hazard_accepted(vm_state, &value) {
                return CheckResult::ProvedByRule;
            }
            let is_copy = match value.ty.kind_ref() {
                TyKind::RawPtr(pointee, _) => {
                    let env = crate::compat::typing_env_post_analysis(vm_state.tcx, query.caller);
                    vm_state.tcx.type_is_copy_modulo_regions(env, *pointee)
                }
                _ => false,
            };
            let copy = matches!(producer, AliasProducer::CopyMemory(_));
            let count = if copy {
                query
                    .callee
                    .and_then(|id| pointer_copy::direct_copy_flow(vm_state.tcx, id))
                    .and_then(|_| query.args.get(2))
                    .and_then(|arg| vm_state.value_of_operand(arg).z3_term.as_u64())
            } else {
                Some(1)
            };
            let mut paths = vec![(Bool::from_bool(true), Vec::new())];
            if !is_copy && count == Some(1) {
                read_memory::explore(vm_state, query, source, &value, copy, suffixes, &mut paths);
            }
            // Never combine drops from different continuations.
            let checks = paths.into_iter().map(|(guard, events)| {
                let start = AccessEvent::Duplicate { is_copy, count };
                let trace = std::iter::once(start).chain(events);
                (guard, Alias::check(Default::default(), trace))
            });
            hazard::solve(vm_state, checks, Bool::from_bool(false))
        }
    }
}

fn check_view_alias<'tcx>(
    vm_state: &VmExecutor<'tcx>,
    query: &QueryContext<'tcx>,
    kind: HazardKind,
    source_arg: usize,
    origin_arg: &Operand<'tcx>,
    origin_val: VmValue<'tcx>,
    suffixes: &[Vec<rustc_middle::mir::BasicBlock>],
) -> CheckResult {
    let tcx = vm_state.tcx;
    let caller = query.caller;
    let deref = query.callee.is_none();
    let len_arg = query.args.get(1).filter(|_| !deref && source_arg == 0);
    let site = ViewSite::from_query(tcx, query, kind, len_arg);
    let view_size = site.as_ref().and_then(|site| {
        reference_byte_size(
            vm_state,
            vm_state.frame_body().local_decls[site.view].ty,
            || {
                if deref {
                    vm_state.len_from_value(&origin_val)
                } else {
                    site.slice
                        .map(|(_, len)| vm_state.value_of_operand(len).z3_term)
                }
            },
        )
    });
    let delegated = origin_alias_hazard_accepted(vm_state, &origin_val);
    let forwarded = forwarded_raw_input(vm_state, &origin_val);
    let tree = AliasTree::build(tcx, caller);
    let Some(place) = mir_utils::operand_mir_place(origin_arg) else {
        return UNKNOWN;
    };
    let origin_place = PlaceKey::from_mir_place(place);
    let resolved_origin = if deref {
        let (root, fields) = tree.resolve_local_to_root(place.local);
        PlaceKey::from_origin(root, fields)
    } else {
        origin::resolve_mir_place_tree(&tree, place)
    };
    let mut trace = if let Some(site) = site {
        let mut origins = vec![origin_place.clone()];
        if !deref && resolved_origin != origin_place {
            origins.push(resolved_origin.clone());
        }
        hazard::explore(
            vm_state,
            site,
            &origins,
            &tree,
            view_size.as_ref(),
            suffixes,
        )
    } else {
        AliasTrace::new(view_access(kind))
    };
    if !delegated || forwarded {
        collect_borrows(
            &mut trace,
            vm_state,
            query,
            &origin_val,
            place,
            forwarded,
            view_size,
            suffixes,
        );
    }
    let obligations = collect_origin(
        vm_state,
        query,
        &origin_val,
        kind,
        delegated && (deref || forwarded),
        &origin_place,
        &resolved_origin,
        &mut trace,
    );
    let alias = trace.check(vm_state);
    match obligations {
        Some(other) => alias.and(other),
        None => alias,
    }
}

/// Add source and escape facts to this view's trace. Storage, lifetime
/// and other callers' checks have separate evidence and path constraints.
fn collect_origin<'tcx>(
    vm: &VmExecutor<'tcx>,
    query: &QueryContext<'tcx>,
    value: &VmValue<'tcx>,
    kind: HazardKind,
    delegated: bool,
    place: &PlaceKey,
    resolved: &PlaceKey,
    trace: &mut AliasTrace,
) -> Option<CheckResult> {
    let tcx = vm.tcx;
    let caller = query.caller;
    let body = vm.frame_body();
    let deref = query.callee.is_none();
    let paths = std::cell::LazyCell::new(|| {
        escape::destination_return_paths(tcx, caller, query.destination)
    });
    let parameter = resolved
        .local()
        .filter(|&l| mir_utils::arg_of_local(l, body.arg_count).is_some());
    let source = |local: Local| match body.local_decls[local].ty.kind_ref() {
        TyKind::Ref(_, _, Mutability::Mut) => Some(Access::Exclusive),
        TyKind::Ref(..) => Some(Access::Shared),
        _ => None,
    };
    let field = || origin::self_field_origin(tcx, caller, resolved);
    if let Some(origin) = vm.resolve_origin(value) {
        if matches!(origin.kind, VmOriginKind::SharedRef | VmOriginKind::MutRef) {
            let shared = origin.kind == VmOriginKind::SharedRef;
            trace.state.pointer_access = Some(if shared {
                Access::Shared
            } else {
                Access::Exclusive
            });
            if paths.is_empty() {
                return None;
            }
            if !deref {
                return Some(return_lifetime(
                    tcx,
                    caller,
                    &paths,
                    vm.source_param(value).unwrap_or(origin.local),
                ));
            }
            if let Some(root) = parameter {
                if resolved.fields.is_empty() {
                    return Some(return_lifetime(tcx, caller, &paths, root));
                }
                if !shared && source(root) == Some(Access::Shared) {
                    trace.state.pointer_access = Some(Access::Shared);
                }
                if shared
                    && !delegated
                    && let Some(origin) = field()
                {
                    encapsulation::explore(tcx, caller, &origin, trace);
                }
            }
            return None;
        }
        if deref && origin.kind == VmOriginKind::RawPtr && origin.local.as_usize() <= body.arg_count
        {
            trace.incomplete |= Bool::from_bool(!delegated && !paths.is_empty());
            return None;
        }
    }
    if deref {
        if let Some(id) = value.provenance_alloc_id() {
            let storage = vm.alloc(vm.root_alloc(id));
            let local_storage = matches!(storage.kind, AllocKind::Allocator { .. })
                || storage.owning.as_ref() == Some(&value.z3_term);
            let live = !storage.is_raw_storage() || (local_storage && paths.is_empty());
            let alive = Alive::check(vm.allocation_is_dead(id), live.then_some(true));
            if alive == Some(false) {
                crate::rap_debug!("Alias: borrow of dead storage");
            }
            return Some(CheckResult::from_evidence(alive));
        }
        if parameter.is_some()
            && !paths.is_empty()
            && !resolved.fields.is_empty()
            && let Some(origin) = field()
        {
            encapsulation::explore(tcx, caller, &origin, trace);
        } else {
            trace.incomplete = Bool::from_bool(true);
        }
        return None;
    }
    if delegated || paths.is_empty() {
        return None;
    }
    if let Some(root) = parameter
        && let Some(access) = source(root)
        && (resolved.fields.is_empty() || access == Access::Exclusive)
    {
        trace.state.pointer_access = Some(access);
        return Some(return_lifetime(tcx, caller, &paths, root));
    }
    if let Some(origin) = origin::any_struct_field_origin(tcx, caller, resolved)
        .or_else(|| origin::any_struct_field_origin(tcx, caller, place))
    {
        encapsulation::explore(tcx, caller, &origin, trace);
    } else if let Some(result) = hazard::private_fn_callsite_delegation(vm, caller, place, kind) {
        return Some(result);
    } else {
        trace.incomplete = Bool::from_bool(true);
    }
    None
}

/// MIR locals erase regions. Recover the source lifetime from the signature
/// and check each returned reference, including fields of aggregate results.
fn return_lifetime(
    tcx: rustc_middle::ty::TyCtxt<'_>,
    caller: DefId,
    paths: &[escape::VariantFieldPath],
    local: Local,
) -> CheckResult {
    use crate::vm::liveness::{fn_arg_ty, fn_return_region_at, region_outlives};
    let source = std::cell::LazyCell::new(|| {
        let ty = fn_arg_ty(tcx, caller, local.as_usize().checked_sub(1)?)?;
        if let TyKind::Ref(region, ..) = ty.kind_ref() {
            Some(*region)
        } else {
            None
        }
    });
    paths
        .iter()
        .fold(CheckResult::ProvedByRule, |result, path| {
            let required = fn_return_region_at(tcx, caller, path);
            let evidence = Alive::check_lifetime(
                || *source,
                required,
                |src, ret| region_outlives(tcx, caller, src, ret),
            );
            if evidence == Some(false) {
                crate::rap_debug!(
                    "returned region {required:?} outlives source region {:?}",
                    *source
                );
            }
            result.and(CheckResult::from_evidence(evidence))
        })
}
