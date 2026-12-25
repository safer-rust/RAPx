//! Alias checks combining VM provenance with MIR hazard analysis.
//!
//! Trace a pointer's allocation back to its source, then check whether a
//! reference view, ownership transfer, read, or copy violates Alias.

mod read_memory;

use crate::analysis::alias::FieldOrigin;
use crate::analysis::alias::hazard::{self as alias_hazard, AliasProducer, HazardKind};
use crate::analysis::dataflow::pointer_flow;
use crate::compat::GenericArgsRef;
#[cfg(not(rapx_ty_kind_ref))]
use crate::compat::TyKindRef as _;
use crate::contract::Property;
use crate::def_ids::{diagnostic_api, lang_api, type_ids};
use crate::util::def_use::PlaceKey;
use crate::util::mir_utils;
use crate::vm::query_context::QueryContext;
use crate::vm::state::{OffsetKind, VmExecutor, VmValue};
use rustc_hir::def_id::DefId;
use rustc_middle::mir::{Local, Mutability, Operand, ProjectionElem, Rvalue, StatementKind};
use rustc_middle::ty::{Ty, TyKind};
use safety_tags::spec::{Access, Alias, AliasResult, ReferenceView};
use z3::ast::{Ast, Bool, Int};

/// Information about a value's ultimate origin.
#[derive(Clone, Debug)]
pub(crate) struct VmOrigin {
    /// The local (parameter or stack variable) that is the root source.
    pub local: Local,
    /// The type of the origin local (Ref/MutRef/RawPtr/Adt/...).
    pub kind: VmOriginKind,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum VmOriginKind {
    MutRef,
    SharedRef,
    /// A raw pointer (`*const T` / `*mut T`). The const/mut distinction is
    /// compile-time-only (the casts are safe in both directions), so both are
    /// treated as one origin kind for alias analysis.
    RawPtr,
    Owned(DefId),
    Unknown,
}

impl VmOrigin {
    /// Whether this origin is a `&mut T` reference — safe to create a unique view from.
    pub(crate) fn is_mut_ref(&self) -> bool {
        matches!(self.kind, VmOriginKind::MutRef)
    }

    /// Whether this origin is a `&T` reference — safe to create a shared view from.
    pub(crate) fn is_shared_ref(&self) -> bool {
        matches!(self.kind, VmOriginKind::SharedRef)
    }

    /// Whether this origin is an owned type (Box, Vec) transferred to this function.
    pub(crate) fn is_owned(&self) -> bool {
        matches!(self.kind, VmOriginKind::Owned(_))
    }
}

impl<'tcx> VmExecutor<'tcx> {
    /// Trace the origin of a pointer value through VM provenance.
    ///
    /// Given a VmValue (extracted from a query argument), follows
    /// its provenance back to determine where the allocation came from.
    pub(crate) fn resolve_origin(&self, value: &VmValue<'tcx>) -> Option<VmOrigin> {
        let Some(prov) = &value.provenance else {
            return None;
        };

        let alloc_id = prov.alloc_id;
        let mut best: Option<VmOrigin> = None;
        for (local, val) in self.all_local_values() {
            let Some(val_prov) = &val.provenance else {
                continue;
            };
            if val_prov.alloc_id != alloc_id {
                continue;
            }

            let kind = self.classify_local(&local);
            let candidate = VmOrigin { local, kind };
            let is_param = local.as_usize() >= 1 && local.as_usize() <= self.frame_body().arg_count;
            let is_owned = candidate.is_owned();
            match &best {
                None => best = Some(candidate),
                Some(existing) => {
                    let ex_is_param = existing.local.as_usize() >= 1
                        && existing.local.as_usize() <= self.frame_body().arg_count;
                    let ex_is_owned = existing.is_owned();
                    let rank = |p: bool, o: bool| {
                        if p {
                            0
                        } else if o {
                            1
                        } else {
                            2
                        }
                    };
                    let cand_rank = rank(is_param, is_owned);
                    let ex_rank = rank(ex_is_param, ex_is_owned);
                    if cand_rank < ex_rank
                        || (cand_rank == ex_rank && local.as_usize() < existing.local.as_usize())
                    {
                        best = Some(candidate);
                    }
                }
            }
        }

        best
    }

    /// The parameter whose allocation `value` points into, directly or through
    /// views split from it (`split_at`, `from_raw_parts` keep a `parent` edge).
    /// A view of a local re-borrow such as `rest` lives no longer than it.
    pub(crate) fn source_param(&self, value: &VmValue<'tcx>) -> Option<Local> {
        let alloc_id = value.provenance_alloc_id()?;
        (1..=self.frame_body().arg_count)
            .map(Local::from_usize)
            .find(|&local| {
                self.local_value(local)
                    .and_then(VmValue::provenance_alloc_id)
                    .is_some_and(|param| self.alloc_derives_from(alloc_id, param))
            })
    }

    /// Classify a local by its type.
    fn classify_local(&self, local: &Local) -> VmOriginKind {
        let ty = self.frame_body().local_decls[*local].ty;
        match ty.kind() {
            rustc_middle::ty::TyKind::Ref(_, _, rustc_middle::ty::Mutability::Mut) => {
                VmOriginKind::MutRef
            }
            rustc_middle::ty::TyKind::Ref(_, _, rustc_middle::ty::Mutability::Not) => {
                VmOriginKind::SharedRef
            }
            rustc_middle::ty::TyKind::RawPtr(..) => VmOriginKind::RawPtr,
            rustc_middle::ty::TyKind::Adt(adt_def, _) => VmOriginKind::Owned(adt_def.did()),
            _ => VmOriginKind::Unknown,
        }
    }
}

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
    source_arg: usize,
    access: Access,
    view_size: Option<Int>,
) -> Option<VmAliasResult> {
    let origin_arg = query.args.get(source_arg)?;
    let statement = query.callee.is_none().then_some(query.stmt_index);
    let origin_place = alias_hazard::operand_mir_place(origin_arg)?;
    let origin_local = origin_place.local;
    let origin_alloc = origin_val.provenance_alloc_id()?;
    let new = ReferenceView {
        root: vm_state.root_alloc(origin_alloc),
        access,
    };
    let forwarded = forwarded_raw_input(vm_state, origin_val);
    let live = alias_hazard::live_locals_at(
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
        let existing = ReferenceView {
            root: vm_state.root_alloc(prov.alloc_id),
            access: if *mutability == Mutability::Mut {
                Access::Exclusive
            } else {
                Access::Shared
            },
        };
        let live_size = std::cell::LazyCell::new(|| {
            reference_byte_size(vm_state, body.local_decls[*local].ty, || {
                vm_state.len_from_value(val)
            })
        });
        let conflict = Alias::conflict(
            new,
            existing,
            || {
                view_size
                    .as_ref()
                    .zip(live_size.as_ref())
                    .and_then(|(size, live_size)| {
                        byte_ranges_may_overlap(
                            vm_state,
                            &origin_val.z3_term,
                            size,
                            &val.z3_term,
                            live_size,
                        )
                    })
            },
            || {
                // A shared reference never grants exclusive access by itself.
                // UnsafeCell may permit writes, but does not prove exclusivity.
                if existing.access == Access::Shared {
                    let env = crate::compat::typing_env_post_analysis(vm_state.tcx, query.caller);
                    return if pointee.is_freeze(vm_state.tcx, env) {
                        AliasResult::Conflict
                    } else {
                        AliasResult::Unknown
                    };
                }
                // A raw input predates every local borrow. Allocation ancestry
                // alone cannot distinguish siblings from a reborrow.
                if forwarded || !vm_state.alloc_derives_from(origin_alloc, prov.alloc_id) {
                    return AliasResult::Conflict;
                }
                if origin_place.as_local().is_none()
                    || !alias_hazard::inactive_parent_reborrow(
                        vm_state.tcx,
                        query.caller,
                        query.block,
                        statement,
                        *local,
                        origin_local,
                    )
                {
                    return AliasResult::Unknown;
                }
                // A reborrow can only cover bytes granted by its parent.
                let Some((child, parent)) = view_size.as_ref().zip(live_size.as_ref()) else {
                    return AliasResult::Unknown;
                };
                let offset = &origin_val.z3_term - &val.z3_term;
                if vm_state.path_implies(&Bool::and(&[offset.ge(0), (offset + child).le(parent)])) {
                    AliasResult::NoConflict
                } else {
                    AliasResult::Unknown
                }
            },
        );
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
                    label(existing.access)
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
        TyKind::Slice(elem) => Some(Int::mul(&[&len()?, &vm_state.contract_size_of(*elem)])),
        TyKind::Str => len(),
        TyKind::Alias(..) => None,
        _ if mir_utils::ty_has_type_param(pointee)
            || vm_state.known_size_of_ty(pointee).is_some() =>
        {
            Some(vm_state.contract_size_of(pointee))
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
    (vm_state.contract_size_of(elem_ty).simplify() == stride.simplify())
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
    safety_tags::spec::NonOverlap::regions(vm_state, a, a_size, b, b_size).not()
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

fn escaped_parameter_origin<'tcx>(
    vm_state: &VmExecutor<'tcx>,
    query: &QueryContext<'tcx>,
    origin_arg: &Operand<'tcx>,
) -> Option<(usize, Vec<usize>)> {
    if !alias_hazard::destination_flows_to_return(vm_state.tcx, query.caller, query.destination) {
        return None;
    }
    let origin = mir_utils::operand_mir_place(origin_arg)?;
    let (root, fields) = crate::analysis::alias::tree::AliasTree::build(vm_state.tcx, query.caller)
        .resolve_local_to_root(origin.local);
    (root >= 1 && root <= vm_state.frame_body().arg_count).then_some((root, fields))
}

/// Run the full alias hazard check for the VM backend.
///
/// This is the function the `PropertyChecker::check_alias` delegates to.
pub(crate) fn check_alias_vm<'tcx>(
    vm_state: &VmExecutor<'tcx>,
    query: &QueryContext<'tcx>,
    property: &Property<'tcx>,
) -> VmAliasResult {
    let nonnull_ref = query
        .callee
        .and_then(|callee| pointer_flow::nonnull_ref_return(vm_state.tcx, callee));
    // A `&mut` needs a pointer that may write. The type of the parameter it
    // points into does not tell: `s.as_ptr().cast_mut()` is read-only even when
    // `s` is a `&mut`. Calls such as `from_raw_parts_mut` check `WriteAccess`.
    let slice_len = query
        .callee
        .filter(|callee| diagnostic_api::is_slice_from_raw_parts_mut(vm_state.tcx, *callee))
        .and_then(|_| query.args.get(1))
        .map(|len| vm_state.value_of_operand(len).z3_term);
    let write_access =
        if query.is_mut_ref || nonnull_ref == Some(Mutability::Mut) || slice_len.is_some() {
            vm_state
                .callsite_contract_target_value(&query.args, property)
                .map_or(Some(true), |pointer| {
                    vm_state.permits_write(&pointer, slice_len.as_ref(), query.caller)
                })
        } else {
            Some(true)
        };
    if write_access == Some(false) {
        return VmAliasResult::Failed(
            "&mut through a shared reference writes immutable data".into(),
        );
    }
    match check_alias_exclusivity(vm_state, query, property, nonnull_ref) {
        VmAliasResult::Proved if write_access.is_none() => VmAliasResult::Unknown,
        result => result,
    }
}

fn check_alias_exclusivity<'tcx>(
    vm_state: &VmExecutor<'tcx>,
    query: &QueryContext<'tcx>,
    property: &Property<'tcx>,
    nonnull_ref: Option<Mutability>,
) -> VmAliasResult {
    let callee = match query.callee {
        Some(c) => c,
        None => {
            let Some(origin_arg) = query.args.first() else {
                return VmAliasResult::Unknown;
            };
            let origin_val = vm_state.value_of_operand(origin_arg);
            // Step 4 (forward check): while the produced view is live, a later
            // raw access through the same origin violates shared-XOR-mutable.
            if let Some(origin_place) = alias_hazard::operand_place(origin_arg) {
                let kind = if query.is_mut_ref {
                    HazardKind::UniqueView
                } else {
                    HazardKind::SharedView
                };
                if let Some(reason) = alias_hazard::local_hazard_violation(
                    vm_state.tcx,
                    query.caller,
                    query.block,
                    query.destination,
                    &[origin_place],
                    kind,
                    None,
                ) {
                    return VmAliasResult::Failed(reason);
                }
            }
            if let Some(origin) = vm_state.resolve_origin(&origin_val) {
                // Shared and exclusive borrows both need a byte range.
                let view_size = query.destination.and_then(|dest| {
                    reference_byte_size(
                        vm_state,
                        vm_state.frame_body().local_decls[dest].ty,
                        || vm_state.len_from_value(&origin_val),
                    )
                });
                if (!origin_alias_hazard_accepted(vm_state, &origin_val)
                    || forwarded_raw_input(vm_state, &origin_val))
                    && let Some(result) = flow_xor_violation(
                        vm_state,
                        query,
                        &origin_val,
                        0,
                        if query.is_mut_ref {
                            Access::Exclusive
                        } else {
                            Access::Shared
                        },
                        view_size,
                    )
                {
                    return result;
                }
                if origin.is_mut_ref() {
                    // A mut view produced through a raw field of a reference
                    // parameter (`(*self).next`). When it escapes, trace to the
                    // root parameter and reject a shared-reference origin.
                    if let Some((root, fields)) =
                        escaped_parameter_origin(vm_state, query, origin_arg)
                    {
                        if !fields.is_empty() {
                            let root_ty =
                                vm_state.frame_body().local_decls[Local::from_usize(root)].ty;
                            if let rustc_middle::ty::TyKind::Ref(
                                _,
                                _,
                                rustc_middle::ty::Mutability::Not,
                            ) = root_ty.kind()
                                && query.is_mut_ref
                            {
                                return VmAliasResult::Failed(
                                    "&mut deref through a shared reference writes immutable data"
                                        .into(),
                                );
                            }
                        } else if let Some(reason) = escape_region_violation(
                            vm_state.tcx,
                            query.caller,
                            query.destination,
                            root,
                        ) {
                            // A direct reference parameter whose view escapes to
                            // the return must not claim a region that outlives its
                            // own, as in the shared-reference case below.
                            return VmAliasResult::Failed(reason);
                        }
                    }
                    return VmAliasResult::Proved;
                }
                if origin.is_shared_ref() {
                    if query.is_mut_ref {
                        return VmAliasResult::Failed(
                            "&mut deref through a shared reference writes immutable data".into(),
                        );
                    }
                    // A shared view (`&*self.next`) produced through a raw field
                    // of a reference parameter. When the view escapes (flows to
                    // the return place), deep-resolve to that field and apply the
                    // same encapsulation check used by the view-producer path: a
                    // public or safe-code-exposed raw field cannot uphold the
                    // returned `&T`.
                    if let Some((root, fields)) =
                        escaped_parameter_origin(vm_state, query, origin_arg)
                    {
                        if !fields.is_empty() {
                            let resolved = PlaceKey::from_origin(root, fields);
                            if let Some(sfo) = alias_hazard::self_field_origin(
                                vm_state.tcx,
                                query.caller,
                                &resolved,
                            ) {
                                // A caller that already declares an `Alias`
                                // precondition (e.g. `Ptr2Ref`) relies on its
                                // caller rather than field encapsulation, so the
                                // encapsulation check must not fire there.
                                if !origin_alias_hazard_accepted(vm_state, &origin_val) {
                                    return check_escaped_field(
                                        vm_state.tcx,
                                        query.caller,
                                        &sfo,
                                        HazardKind::SharedView,
                                    );
                                }
                            }
                        } else {
                            // A direct shared-reference parameter whose view
                            // escapes to the return must not claim a region that
                            // outlives its own (e.g. returning a `&'b str` as
                            // `&'a str` when `'a: 'b`).
                            if let Some(reason) = escape_region_violation(
                                vm_state.tcx,
                                query.caller,
                                query.destination,
                                root,
                            ) {
                                return VmAliasResult::Failed(reason);
                            }
                        }
                    }
                    return VmAliasResult::Proved;
                }
                if origin.is_owned() {
                    return VmAliasResult::Proved;
                }
                // An *independent* raw-pointer *parameter* (`*const T` / `*mut T`)
                // carries no borrow information. An `Alias`/`Ptr2Ref` precondition
                // discharges the hazard (the caller guarantees no aliasing), and a
                // local (non-escaping) view is safe; an escaping view without such
                // a precondition is an undeclared aliasing hazard — not a hard
                // violation, because the caller is an `unsafe fn` whose contract
                // (`Alias`/`Ptr2Ref` requires) carries the obligation. A
                // raw-pointer *field copy* (`_tmp = self.head`) is a temp local
                // above `arg_count`, derived from a borrow field — it falls
                // through to the field-type-aware check below.
                if matches!(origin.kind, VmOriginKind::RawPtr)
                    && origin.local.as_usize() <= vm_state.frame_body().arg_count
                {
                    if origin_alias_hazard_accepted(vm_state, &origin_val) {
                        return VmAliasResult::Proved;
                    }
                    let escapes = alias_hazard::destination_flows_to_return(
                        vm_state.tcx,
                        query.caller,
                        query.destination,
                    );
                    if !escapes {
                        return VmAliasResult::Proved;
                    }
                    return VmAliasResult::Unknown;
                }
            }
            // A raw-pointer deref in a method whose `self` is a *by-value*
            // `NonNull<T>` is safe: consuming the `NonNull` transfers exclusive
            // ownership of its pointer (e.g. `NonNull::as_uninit_mut(self)`).
            // A *by-reference* `&NonNull<T>` / `&mut NonNull<T>` self is equally
            // safe (`NonNull::as_ref`/`as_mut`): the reference carries the borrow
            // (shared or exclusive) over the `NonNull`, whose pointer is the only
            // source of the deref.
            if vm_state.frame_body().arg_count >= 1 {
                let self_ty = vm_state.frame_body().local_decls[Local::from_usize(1)].ty;
                let nonnull_adt = match self_ty.kind_ref() {
                    rustc_middle::ty::TyKind::Adt(adt_def, _) => Some(*adt_def),
                    rustc_middle::ty::TyKind::Ref(_, pointee, _) => match pointee.kind_ref() {
                        rustc_middle::ty::TyKind::Adt(adt_def, _) => Some(*adt_def),
                        _ => None,
                    },
                    _ => None,
                };
                if nonnull_adt.is_some_and(|adt| type_ids::is_std_nonnull(adt.did())) {
                    return VmAliasResult::Proved;
                }
            }
            if let Some(prov) = &origin_val.provenance {
                let is_raw_storage = vm_state.alloc(prov.alloc_id).is_raw_storage();
                if !is_raw_storage {
                    return VmAliasResult::Proved;
                }
                // Raw storage needs additional evidence for reference aliasing.
                let has_shared_ref = vm_state.frame_body().local_decls.iter().any(|d| {
                    matches!(
                        d.ty.kind(),
                        rustc_middle::ty::TyKind::Ref(_, _, rustc_middle::ty::Mutability::Not)
                    )
                });
                if has_shared_ref {
                    return VmAliasResult::Proved;
                }
            }
            if origin_val.provenance.is_none() {
                // Field escape hazards remain checkable without a resolved allocation.
                if let Some((root, fields)) = escaped_parameter_origin(vm_state, query, origin_arg)
                    && !fields.is_empty()
                    && let Some(field) = alias_hazard::self_field_origin(
                        vm_state.tcx,
                        query.caller,
                        &PlaceKey::from_origin(root, fields),
                    )
                {
                    let kind = if query.is_mut_ref {
                        HazardKind::UniqueView
                    } else {
                        HazardKind::SharedView
                    };
                    return check_escaped_field(vm_state.tcx, query.caller, &field, kind);
                }
                for decl in &vm_state.frame_body().local_decls {
                    if matches!(decl.ty.kind(), rustc_middle::ty::TyKind::Ref(..)) {
                        return VmAliasResult::Proved;
                    }
                }
            }
            // Field-type-aware check: if the raw-ptr-deref operand traces to a
            // struct field and that field is a shared reference, the view is safe.
            let tcx = vm_state.tcx;
            let caller = query.caller;
            let arg_place =
                alias_hazard::operand_mir_place(origin_arg).map(PlaceKey::from_mir_place);
            if let Some(mir_place) = arg_place {
                let tree = crate::analysis::alias::tree::AliasTree::build(tcx, caller);
                let local = mir_place.local().unwrap_or(Local::from_usize(1));
                let (root, fields) = tree.resolve_local_to_root(local);
                if !fields.is_empty() {
                    // A raw-pointer field of a *by-value* `self` is exclusively
                    // owned by this call only when the `self` was *moved* (not
                    // copied), so re-borrowing it (`&mut *self.v`) cannot alias
                    // any live reference. A `Copy` by-value `self` is copied —
                    // the caller's copy still aliases the raw target — so it
                    // must not be treated as exclusive. A `&`/`&mut self` is
                    // handled by the shared/mut-ref origin paths above.
                    let root_ty = vm_state.frame_body().local_decls[Local::from_usize(root)].ty;
                    if !matches!(root_ty.kind(), rustc_middle::ty::TyKind::Ref(..)) {
                        let typing_env = crate::compat::typing_env_post_analysis(tcx, caller);
                        if !tcx.type_is_copy_modulo_regions(typing_env, root_ty) {
                            return VmAliasResult::Proved;
                        }
                    }
                    let resolved = PlaceKey::from_origin(root, fields);
                    let sfo = alias_hazard::self_field_origin(tcx, caller, &resolved);
                    if let Some(sfo) = sfo
                        && let Some(is_shared) = is_self_field_shared_ref(tcx, caller, &sfo)
                        && is_shared
                    {
                        return VmAliasResult::Proved;
                    }
                }
            }
            return VmAliasResult::Unknown;
        }
    };

    // NonNull::as_ref / as_mut alias fast-path: other checks handle pointer
    // validity and alignment; this branch checks whether the reference escapes.
    // An escaping `&mut` (as_mut) is a confirmed shared-XOR-mut violation — the
    // exclusive view is derived from a raw pointer with no borrow information,
    // so it cannot be exclusive while the enclosing `&mut self` is still live.
    // For a shared view, require evidence about the pointee of the wrapper.
    if let Some(mutability) = nonnull_ref {
        let ret_ty = vm_state.frame_body().local_decls[rustc_middle::mir::RETURN_PLACE].ty;
        if mir_utils::type_contains_reference(ret_ty) {
            if mutability == Mutability::Mut {
                return VmAliasResult::Failed(
                    "escaping `&mut` derived from a raw pointer without borrow information".into(),
                );
            }
            return check_nonnull_shared_return(vm_state, query, property)
                .unwrap_or(VmAliasResult::Unknown);
        }
        return VmAliasResult::Proved;
    }

    let Some(producer) = alias_hazard::alias_producer(vm_state.tcx, callee) else {
        return VmAliasResult::Unknown;
    };

    match producer {
        AliasProducer::View(kind, source_arg) => {
            check_view_alias(vm_state, query, kind, source_arg)
        }
        AliasProducer::OwnershipTransfer(source_arg) => {
            check_ownership_transfer_alias(vm_state, query, source_arg)
        }
        AliasProducer::ReadMemory(source_arg) => {
            check_read_memory_alias(vm_state, query, source_arg)
        }
        AliasProducer::CopyMemory(source_arg) => {
            check_copy_memory_alias(vm_state, query, source_arg)
        }
    }
}

/// Prove a shared NonNull round trip only for the original, unshifted
/// reference. The receiver points at the wrapper, while the contract's
/// projected target points at the data borrowed from the caller.
fn check_nonnull_shared_return<'tcx>(
    vm_state: &VmExecutor<'tcx>,
    query: &QueryContext<'tcx>,
    property: &Property<'tcx>,
) -> Option<VmAliasResult> {
    let pointer = vm_state.callsite_contract_target_value(&query.args, property)?;
    let source = vm_state.source_param(&pointer)?;
    let input = vm_state.local_value(source)?;
    let provenance = pointer.provenance.as_ref()?;
    let id = provenance.alloc_id;
    let body = vm_state.frame_body();
    if vm_state.classify_local(&source) != VmOriginKind::SharedRef
        || body.local_decls[source].ty != body.local_decls[query.destination?].ty
        || input.provenance_alloc_id()? != id
        || input.provenance.as_ref()?.offset != provenance.offset
        || input.z3_term != pointer.z3_term
        || vm_state.allocation_is_dead(id)
    {
        return None;
    }
    let tcx = vm_state.tcx;
    let path = alias_hazard::destination_return_path(tcx, query.caller, query.destination)?;
    let required = crate::vm::liveness::fn_return_region_at(tcx, query.caller, &path)?;
    let source_region = vm_state.alloc(id).liveness?;
    if !crate::vm::liveness::region_outlives(tcx, query.caller, source_region, required) {
        return Some(VmAliasResult::Failed(format!(
            "returned region `{required:?}` outlives the source reference's region `{source_region:?}`"
        )));
    }
    Some(
        flow_xor_violation(
            vm_state,
            query,
            &pointer,
            0,
            Access::Shared,
            reference_byte_size(vm_state, body.local_decls[source].ty, || {
                vm_state.len_from_value(input)
            }),
        )
        .unwrap_or(VmAliasResult::Proved),
    )
}

fn check_view_alias<'tcx>(
    vm_state: &VmExecutor<'tcx>,
    query: &QueryContext<'tcx>,
    kind: HazardKind,
    source_arg: usize,
) -> VmAliasResult {
    let Some(origin_arg) = query.args.get(source_arg) else {
        return VmAliasResult::Unknown;
    };
    let origin_val = vm_state.value_of_operand(origin_arg);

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
            if !alias_hazard::is_raw_slice_call(tcx, vm_state.frame_body(), call_block) {
                return None;
            }
            len_arg.map(|op| vm_state.value_of_operand(op).z3_term)
        })
    });
    let delegated = origin_alias_hazard_accepted(vm_state, &origin_val);
    let forwarded = delegated && forwarded_raw_input(vm_state, &origin_val);
    if (!delegated || forwarded)
        && let Some(result) = flow_xor_violation(
            vm_state,
            query,
            &origin_val,
            source_arg,
            match kind {
                HazardKind::UniqueView => Access::Exclusive,
                HazardKind::SharedView => Access::Shared,
            },
            view_size,
        )
    {
        return result;
    }

    let origin_place = alias_hazard::operand_place(origin_arg).unwrap_or_else(|| {
        PlaceKey::from_origin(
            mir_utils::extract_local(origin_arg)
                .map(|l| l.as_usize())
                .unwrap_or(1),
            vec![],
        )
    });

    // Trace through local origins to resolve intermediate copies/casts.
    // e.g. `_tmp = self.ptr` → trace to `_1.0`
    let resolved_origin = resolve_origin_place_mir(tcx, caller, &origin_place);
    let mut origins = vec![origin_place.clone()];
    if resolved_origin != origin_place {
        origins.push(resolved_origin.clone());
    }

    // Also try to extract field projections from the query arg's MIR place.
    // If the arg directly references a struct field (e.g., `(*_1).0`), capture it.
    let mir_place_from_arg = alias_hazard::operand_mir_place(origin_arg);
    if let Some(place) = mir_place_from_arg
        && !place.projection.is_empty()
        && place.local == Local::from_usize(1)
    {
        let field_key = PlaceKey::from_mir_place(place);
        if !field_key.fields.is_empty() && !origins.contains(&field_key) {
            origins.push(field_key);
        }
    }

    if let Some(origin) = vm_state.resolve_origin(&origin_val) {
        match (kind, origin.kind) {
            (HazardKind::UniqueView, VmOriginKind::MutRef)
            | (HazardKind::SharedView, VmOriginKind::SharedRef) => {
                // Aliasing-safe, but if the view escapes to the return, its
                // claimed region must not outlive the region of the parameter
                // it comes from, also through a local re-borrow like `rest`.
                let source = vm_state.source_param(&origin_val).unwrap_or(origin.local);
                if let Some(reason) =
                    view_escape_region_violation(tcx, caller, destination, source.as_usize())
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
        if origin.is_owned() {
            let check = alias_hazard::alias_proved_for_param_local(
                tcx,
                caller,
                origin.local.as_usize(),
                kind,
            );
            // Skip the early Safe return for Vec/CString (reallocatable) types,
            // so MIR-level hazard scanning can detect reallocation hazards.
            let is_reallocatable = match &origin.kind {
                VmOriginKind::Owned(def_id) => {
                    type_ids::is_std_vec(*def_id) || type_ids::is_std_cstring(*def_id)
                }
                _ => false,
            };
            if matches!(check, alias_hazard::HazardCheck::Safe(_)) && !is_reallocatable {
                return VmAliasResult::Proved;
            }
        }
    }

    let view_len_place = len_arg.and_then(alias_hazard::operand_place);

    if let Some(reason) = alias_hazard::local_hazard_violation(
        tcx,
        caller,
        call_block,
        destination,
        &origins,
        kind,
        view_len_place,
    ) {
        return VmAliasResult::Failed(reason);
    }

    let origin_pk = alias_hazard::resolve_param_origin(tcx, caller, &origin_place);
    if let Some(local_index) = origin_pk {
        if let alias_hazard::HazardCheck::Safe(_) =
            alias_hazard::alias_proved_for_param_local(tcx, caller, local_index, kind)
        {
            return VmAliasResult::Proved;
        }
    }

    let dest_escapes = alias_hazard::destination_flows_to_return(tcx, caller, destination);
    if dest_escapes {
        let field_origin =
            resolve_escaped_field_origin(tcx, caller, &resolved_origin, &origin_place, query);
        if let Some(sfo) = field_origin {
            return check_escaped_field(tcx, caller, &sfo, kind);
        }
        let any_field = alias_hazard::any_struct_field_origin(tcx, caller, &resolved_origin)
            .or_else(|| alias_hazard::any_struct_field_origin(tcx, caller, &origin_place));
        if let Some(sfo) = any_field {
            return check_escaped_field(tcx, caller, &sfo, kind);
        }
        if let Some(reason) =
            alias_hazard::private_fn_callsite_delegation(tcx, caller, &origin_place, kind)
        {
            return VmAliasResult::Failed(reason);
        }
        if kind == HazardKind::SharedView {
            let param_origin = alias_hazard::resolve_param_origin(tcx, caller, &origin_place);
            if let Some(local) = param_origin
                && alias_hazard::is_origin_a_reference(
                    tcx,
                    caller,
                    &PlaceKey::from_origin(local, vec![]),
                )
            {
                // The returned reference must not claim a region that outlives
                // the source reference's region: a shared view re-borrowed from
                // `&'b str` cannot be returned as `&'a str` when `'a: 'b` (the
                // source is only valid for the shorter `'b`).
                if let Some(reason) = escape_region_violation(tcx, caller, destination, local) {
                    return VmAliasResult::Failed(reason);
                }
                return VmAliasResult::Proved;
            }
        }
    }

    if !dest_escapes {
        return VmAliasResult::Proved;
    }

    // Local conflicts were checked above. Only the external exclusivity
    // obligation can be delegated to the caller.
    if forwarded {
        return VmAliasResult::Proved;
    }

    // A unique view that escapes with a raw-pointer origin not backed by a
    // private struct field is a hazard.
    if kind == HazardKind::UniqueView {
        let body = tcx.optimized_mir(caller);
        if body.arg_count >= 1 {
            let self_ty = body.local_decls[Local::from_usize(1)].ty;
            // A `NonNull<T>` consumed by value (e.g. `NonNull::as_uninit_mut(self)`)
            // transfers exclusive ownership of its pointer, so producing a unique
            // view is safe even though the receiver is not a `&mut self`.
            if let rustc_middle::ty::TyKind::Adt(adt_def, _) = self_ty.kind()
                && type_ids::is_std_nonnull(adt_def.did())
            {
                return VmAliasResult::Proved;
            }
        }
        return VmAliasResult::Failed(format!(
            "returned unique view escapes while the original pointer is not owned by a private self field [origin={:?}]",
            origin_place
        ));
    }

    VmAliasResult::Proved
}

/// A view re-borrowed from the reference parameter `local` and returned must
/// not claim a region that outlives the parameter's own region. Returns a
/// violation reason when `local`'s region does not outlive the return region.
fn view_escape_region_violation(
    tcx: rustc_middle::ty::TyCtxt<'_>,
    caller: DefId,
    destination: Option<Local>,
    local: usize,
) -> Option<String> {
    if !alias_hazard::destination_flows_to_return(tcx, caller, destination) {
        return None;
    }
    escape_region_violation(tcx, caller, destination, local)
}

/// Check whether the shared view's claimed return region outlives the source
/// reference `local`'s region. Returns a violation reason when it does.
fn escape_region_violation(
    tcx: rustc_middle::ty::TyCtxt<'_>,
    caller: DefId,
    destination: Option<Local>,
    local: usize,
) -> Option<String> {
    // MIR `local_decls` erases lifetime regions (`ReErased`), so take the
    // precise (late-bound-liberated) regions from the function signature.
    let src_region =
        crate::vm::liveness::fn_arg_ty(tcx, caller, local - 1).and_then(|ty| {
            match ty.kind_ref() {
                rustc_middle::ty::TyKind::Ref(region, _, _) => Some(*region),
                _ => None,
            }
        })?;
    // Compare with the region of the returned reference the view flows into,
    // which may be stored in a tuple, an array or an ADT.
    let path = alias_hazard::destination_return_path(tcx, caller, destination).unwrap_or_default();
    let ret_region = crate::vm::liveness::fn_return_region_at(tcx, caller, &path)?;
    if !crate::vm::liveness::region_outlives(tcx, caller, src_region, ret_region) {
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
    if let Some(reason) = alias_hazard::escaped_self_field_violation(tcx, caller, sfo) {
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
    alias_hazard::self_field_origin(tcx, caller, resolved_origin)
        .or_else(|| alias_hazard::self_field_origin(tcx, caller, origin_place))
        .or_else(|| find_struct_field_origin_for_param(tcx, caller, query))
}

/// Trace a local through copies and casts (e.g. `_tmp = self.ptr` → `_1.0`).
fn resolve_origin_place_mir(
    tcx: rustc_middle::ty::TyCtxt<'_>,
    caller: DefId,
    place: &PlaceKey,
) -> PlaceKey {
    let Some(local) = place.local() else {
        return place.clone();
    };
    let tree = crate::analysis::alias::tree::AliasTree::build(tcx, caller);
    let (root_local, mut root_fields) = tree.resolve_local_to_root(local);

    if root_local == local.as_usize() && root_fields.is_empty() && !place.fields.is_empty() {
        root_fields = place.fields.clone();
    }

    // Combine: root's fields + any additional projections from the resolved chain
    // (e.g. if place = _tmp, root = _1 with fields [0], keep fields [0])
    if root_fields.is_empty() && !place.fields.is_empty() {
        return place.clone();
    }

    PlaceKey::from_origin(root_local, root_fields)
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
    crate::analysis::alias::adt_from_ty(inner)
}

fn check_ownership_transfer_alias<'tcx>(
    vm_state: &VmExecutor<'tcx>,
    query: &QueryContext<'tcx>,
    source_arg: usize,
) -> VmAliasResult {
    let Some(origin_arg) = query.args.get(source_arg) else {
        return VmAliasResult::Unknown;
    };

    let tcx = vm_state.tcx;
    let caller = query.caller;
    let call_block = query.block;
    let destination = query.destination;

    let origin_place = alias_hazard::operand_place(origin_arg);
    let Some(origin_place) = origin_place else {
        return VmAliasResult::Unknown;
    };

    if let Some(reason) = alias_hazard::ownership_transfer_violation(
        tcx,
        caller,
        call_block,
        destination,
        &origin_place,
    ) {
        return VmAliasResult::Failed(reason);
    }

    VmAliasResult::Proved
}

fn check_read_memory_alias<'tcx>(
    vm_state: &VmExecutor<'tcx>,
    query: &QueryContext<'tcx>,
    source_arg: usize,
) -> VmAliasResult {
    let Some(origin_arg) = query.args.get(source_arg) else {
        return VmAliasResult::Unknown;
    };

    let origin_val = vm_state.value_of_operand(origin_arg);

    // If the enclosing function accepted the structural-alias hazard for *this*
    // origin's allocation (via `Alias(self)` in its contract), the read is
    // the accepted hazard rather than a violation.
    if let Some(alloc_id) = origin_val.provenance_alloc_id()
        && vm_state.has_alias_hazard(alloc_id)
    {
        return VmAliasResult::Proved;
    }

    if let rustc_middle::ty::TyKind::RawPtr(pointee, _) = origin_val.ty.kind_ref() {
        let tcx = vm_state.tcx;
        let typing_env = crate::compat::typing_env_post_analysis(tcx, query.caller);
        if tcx.type_is_copy_modulo_regions(typing_env, *pointee) {
            return VmAliasResult::Proved;
        }
    }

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
                return VmAliasResult::Failed(
                    "both copies from ptr::read release the same Box".into(),
                );
            }
            if let Some(&source) = mir_utils::operand_mir_place(origin_arg)
                && read_memory::source_is_abandoned(tcx, query, local, source)
            {
                return VmAliasResult::Proved;
            }
        }
        return VmAliasResult::Unknown;
    }

    if !alias_hazard::destination_flows_to_return(tcx, query.caller, query.destination) {
        return VmAliasResult::Proved;
    }

    VmAliasResult::Failed(
        "read API value escapes while the source pointer persists — structural alias hazard".into(),
    )
}

fn check_copy_memory_alias<'tcx>(
    vm_state: &VmExecutor<'tcx>,
    query: &QueryContext<'tcx>,
    source_arg: usize,
) -> VmAliasResult {
    let Some(origin_arg) = query.args.get(source_arg) else {
        return VmAliasResult::Unknown;
    };
    let origin_val = vm_state.value_of_operand(origin_arg);
    if let Some(alloc_id) = origin_val.provenance_alloc_id()
        && vm_state.has_alias_hazard(alloc_id)
    {
        return VmAliasResult::Proved;
    }
    if let rustc_middle::ty::TyKind::RawPtr(pointee, _) = origin_val.ty.kind_ref() {
        let typing_env = crate::compat::typing_env_post_analysis(vm_state.tcx, query.caller);
        if vm_state
            .tcx
            .type_is_copy_modulo_regions(typing_env, *pointee)
        {
            return VmAliasResult::Proved;
        }
    }
    VmAliasResult::Unknown
}
