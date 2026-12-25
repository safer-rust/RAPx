//! MIR-level alias hazard analysis independent of VM state and Z3 terms.

mod slice_places;
use slice_places::{Origin, SlicePlaces};

use crate::analysis::dataflow::call_summary::VerifierCallSemantics;
use crate::analysis::dataflow::call_summary::pointer_semantics;
use crate::analysis::dataflow::mir_effects::{
    call_avoids_referent_access, call_uses_only_argument_storage,
};
use crate::analysis::dataflow::pointer_flow::{self, trace_source_arg};
use crate::analysis::dataflow::{call_read, call_write, pointer_copy};
use crate::compat::MirTerminatorExt as _;
#[cfg(not(rapx_ty_kind_ref))]
use crate::compat::TyKindRef as _;
use crate::contract::type_invariants::get_type_invariants_from_json;
use crate::contract::{ContractKind, MirBase as _, PropertyKind, attr::instantiated_invariants};
use crate::def_ids::{diagnostic_api, lang_api, other_api, type_ids};
use crate::util::mir_utils;
use safety_tags::spec::TransferEffect;
use std::collections::{HashMap, HashSet};

use rustc_abi::{FIRST_VARIANT, FieldIdx, VariantIdx};
use rustc_hir::{Safety, def::DefKind, def_id::DefId};
use rustc_middle::{
    mir::{
        AggregateKind, BasicBlock, Body, Local, LocalDecls, Operand, Place, ProjectionElem, Rvalue,
        StatementKind, TerminatorKind,
    },
    ty::{self, AssocKind, TyCtxt, TyKind},
};

use crate::analysis::alias::{FieldOrigin, resolve_any_field_origin, resolve_self_field_origin};
use crate::util::fn_info::is_externally_reachable;
use crate::{
    util::def_use::{PlaceBaseKey, PlaceKey},
    util::mir_scan::get_fn_safety,
};

// Re-export the mir_utils helpers still consumed by `vm/alias.rs`.
pub(crate) use crate::util::mir_utils::{operand_mir_place, operand_place};
// Remaining mir_utils helpers used only within this module.
use crate::util::mir_utils::{blocks_reachable_after_call, rvalue_any_place_matching};

// ── Shared types ─────────────────────────────────────────────────

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum HazardKind {
    SharedView,
    UniqueView,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum AliasProducer {
    View(HazardKind, usize),
    OwnershipTransfer(usize),
    ReadMemory(usize),
    CopyMemory(usize),
}

#[derive(Clone, Debug)]
struct LocalCallsite<'tcx> {
    pub caller: DefId,
    pub block: BasicBlock,
    pub args: Vec<Operand<'tcx>>,
    pub destination: Option<Local>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) enum HazardCheck {
    Safe(String),
    Violation(String),
    Inconclusive,
}

// ── API classification ───────────────────────────────────────────

pub(crate) fn alias_producer(tcx: TyCtxt<'_>, callee: DefId) -> Option<AliasProducer> {
    if let Some(source_arg) = ownership_transfer_source_arg(tcx, callee) {
        return Some(AliasProducer::OwnershipTransfer(source_arg));
    }
    if let Some(flow) = pointer_copy::copy_flow(tcx, callee) {
        return Some(AliasProducer::CopyMemory(flow.source_arg));
    }
    if let Some(source_arg) = call_read::read_source_arg(tcx, callee) {
        return Some(AliasProducer::ReadMemory(source_arg));
    }
    raw_pointer_view_from_mir(tcx, callee)
        .map(|(kind, source_arg)| AliasProducer::View(kind, source_arg))
}

pub(crate) fn reconstructed_owner(tcx: TyCtxt<'_>, callee: DefId) -> Option<(usize, DefId)> {
    if !matches!(tcx.def_kind(callee), DefKind::Fn | DefKind::AssocFn) {
        return None;
    }
    let sig = tcx.fn_sig(callee).skip_binder();
    let output = sig.output().skip_binder();
    let ty::Adt(adt, _) = output.kind() else {
        return None;
    };
    if !sig
        .inputs()
        .skip_binder()
        .iter()
        .any(|ty| matches!(ty.kind(), ty::RawPtr(..)))
    {
        return None;
    }
    let AliasProducer::OwnershipTransfer(source) = alias_producer(tcx, callee)? else {
        return None;
    };
    Some((source, adt.did()))
}

/// Recognize a returned reference formed by dereferencing a raw pointer
/// derived from one of the callee's raw-pointer parameters.
fn raw_pointer_view_from_mir(tcx: TyCtxt<'_>, callee: DefId) -> Option<(HazardKind, usize)> {
    if !tcx.is_mir_available(callee) {
        return None;
    }
    let body = tcx.optimized_mir(callee);
    let kind = match body.local_decls[rustc_middle::mir::RETURN_PLACE].ty.kind() {
        ty::Ref(_, _, ty::Mutability::Not) => HazardKind::SharedView,
        ty::Ref(_, _, ty::Mutability::Mut) => HazardKind::UniqueView,
        _ => return None,
    };
    let source_arg = trace_returned_ref(
        tcx,
        body,
        rustc_middle::mir::RETURN_PLACE,
        &mut HashSet::new(),
        5,
    )?;
    let inputs = tcx.fn_sig(callee).skip_binder().inputs().skip_binder();
    if !matches!(inputs.get(source_arg)?.kind(), ty::RawPtr(..)) {
        return None;
    }
    Some((kind, source_arg))
}

pub(crate) fn pointer_result_source_arg(tcx: TyCtxt<'_>, callee: DefId) -> Option<usize> {
    if !tcx.is_mir_available(callee) {
        return None;
    }
    let body = tcx.optimized_mir(callee);
    let result = rustc_middle::mir::RETURN_PLACE;
    match body.local_decls[result].ty.kind() {
        ty::Ref(..) => trace_returned_ref(tcx, body, result, &mut HashSet::new(), 5),
        ty::RawPtr(..) => trace_source_arg(tcx, body, result, &mut HashSet::new(), 5),
        _ => None,
    }
}

fn ownership_transfer_source_arg(tcx: TyCtxt<'_>, callee: DefId) -> Option<usize> {
    let output = tcx.fn_sig(callee).skip_binder().output().skip_binder();
    let ty::Adt(adt, _) = output.kind() else {
        return None;
    };
    let mut invariants =
        get_type_invariants_from_json(tcx, output, crate::contract::PlaceBase::Return);
    invariants.extend(instantiated_invariants(tcx, callee, output));
    let mut paths: Vec<_> = invariants
        .iter()
        .filter(|invariant| invariant.kind() == Some(PropertyKind::Owning))
        .filter_map(|invariant| invariant.target_place()?.plain_field_path())
        .collect();
    if type_ids::is_std_rc(adt.did()) || type_ids::is_std_arc(adt.did()) {
        paths.push(vec![0]);
    }
    if paths.is_empty() {
        return None;
    }
    if !tcx.is_mir_available(callee) {
        return opaque_ownership_source_arg(tcx, callee);
    }
    let inputs = tcx.fn_sig(callee).skip_binder().inputs().skip_binder();
    let mut source = None;
    for path in &paths {
        let candidate = trace_owned_field(
            tcx,
            tcx.optimized_mir(callee),
            rustc_middle::mir::RETURN_PLACE,
            path,
            &mut HashSet::new(),
            5,
        )?;
        if !matches!(inputs.get(candidate)?.kind(), ty::RawPtr(..)) {
            return None;
        }
        if source.is_some_and(|old| old != candidate) {
            return None;
        }
        source = Some(candidate);
    }
    source
}

fn opaque_ownership_source_arg(tcx: TyCtxt<'_>, callee: DefId) -> Option<usize> {
    let inputs = tcx.fn_sig(callee).skip_binder().inputs().skip_binder();
    let mut raw_args = inputs
        .iter()
        .enumerate()
        .filter_map(|(index, ty)| matches!(ty.kind(), ty::RawPtr(..)).then_some(index));
    let source_arg = raw_args.next()?;
    if raw_args.next().is_some() {
        return None;
    }
    let contracts = crate::contract::registry::query_json_contracts(tcx, callee);
    let on_source = |kind| {
        contracts.iter().find(|property| {
            property.kind() == Some(kind)
                && property.target_place().is_some_and(|place| {
                    place.projections.is_empty()
                        && place.base.to_local().as_usize() == source_arg + 1
                })
        })
    };
    let alias = on_source(PropertyKind::Alias)?;
    on_source(PropertyKind::Owning)?;
    (alias.contract_kind() == ContractKind::Hazard).then_some(source_arg)
}

fn trace_owned_field<'tcx>(
    tcx: TyCtxt<'tcx>,
    body: &Body<'tcx>,
    local: Local,
    path: &[usize],
    seen: &mut HashSet<(Local, Vec<usize>)>,
    depth: usize,
) -> Option<usize> {
    if !seen.insert((local, path.to_vec())) {
        return None;
    }
    if path.is_empty() && matches!(body.local_decls[local].ty.kind(), ty::RawPtr(..)) {
        return trace_source_arg(tcx, body, local, &mut HashSet::new(), depth);
    }
    let mut source = None;
    for data in body.basic_blocks.iter() {
        for stmt in &data.statements {
            let StatementKind::Assign(assign) = &stmt.kind else {
                continue;
            };
            let (dest, value) = &**assign;
            if dest.local != local || !dest.projection.is_empty() {
                continue;
            }
            let candidate = match value {
                Rvalue::Aggregate(_, operands) if !path.is_empty() => {
                    let source_local = operands.iter().nth(path[0]).and_then(operand_local)?;
                    trace_owned_field(
                        tcx,
                        body,
                        source_local,
                        &path[1..],
                        &mut seen.clone(),
                        depth,
                    )
                }
                Rvalue::Aggregate(_, operands) => {
                    let mut source = None;
                    for operand in operands {
                        let Some(candidate) = operand_local(operand).and_then(|source_local| {
                            trace_owned_field(
                                tcx,
                                body,
                                source_local,
                                path,
                                &mut seen.clone(),
                                depth,
                            )
                        }) else {
                            continue;
                        };
                        if source.is_some_and(|old| old != candidate) {
                            return None;
                        }
                        source = Some(candidate);
                    }
                    source
                }
                Rvalue::Use(operand, _) => operand_local(operand).and_then(|source_local| {
                    trace_owned_field(tcx, body, source_local, path, &mut seen.clone(), depth)
                }),
                Rvalue::Cast(_, operand, _) if path.is_empty() => {
                    let source_local = operand_local(operand)?;
                    trace_source_arg(tcx, body, source_local, &mut HashSet::new(), depth)
                }
                _ => None,
            }?;
            if source.is_some_and(|old| old != candidate) {
                return None;
            }
            source = Some(candidate);
        }
        if let TerminatorKind::Call {
            func,
            args,
            destination,
            ..
        } = &data.rapx_terminator().kind
            && destination.local == local
            && destination.projection.is_empty()
        {
            if depth == 0 {
                return None;
            }
            let callee = mir_utils::dep_callee_def_id(func)?;
            if !tcx.is_mir_available(callee) {
                return None;
            }
            let callee_body = tcx.optimized_mir(callee);
            let arg_index = trace_owned_field(
                tcx,
                callee_body,
                rustc_middle::mir::RETURN_PLACE,
                path,
                &mut HashSet::new(),
                depth - 1,
            )?;
            let source_local = args
                .get(arg_index)
                .and_then(|arg| operand_local(&arg.node))?;
            let candidate = trace_source_arg(tcx, body, source_local, &mut HashSet::new(), depth)?;
            if source.is_some_and(|old| old != candidate) {
                return None;
            }
            source = Some(candidate);
        }
    }
    source
}

fn trace_returned_ref<'tcx>(
    tcx: TyCtxt<'tcx>,
    body: &Body<'tcx>,
    local: Local,
    seen: &mut HashSet<Local>,
    depth: usize,
) -> Option<usize> {
    if !seen.insert(local) {
        return None;
    }
    let index = local.as_usize();
    if index > 0
        && index <= body.arg_count
        && matches!(body.local_decls[local].ty.kind(), ty::Ref(..))
    {
        return Some(index - 1);
    }
    let mut source = None;
    for data in body.basic_blocks.iter() {
        for stmt in &data.statements {
            let StatementKind::Assign(assign) = &stmt.kind else {
                continue;
            };
            let (dest, value) = &**assign;
            if dest.local != local || !dest.projection.is_empty() {
                continue;
            }
            let candidate = match value {
                Rvalue::Ref(_, _, place)
                    if place.projection.first() == Some(&ProjectionElem::Deref) =>
                {
                    trace_source_arg(tcx, body, place.local, &mut HashSet::new(), 4).or_else(|| {
                        matches!(body.local_decls[place.local].ty.kind(), ty::Ref(..))
                            .then(|| {
                                trace_returned_ref(tcx, body, place.local, &mut seen.clone(), depth)
                            })
                            .flatten()
                    })
                }
                Rvalue::Use(operand, _) => operand_local(operand).and_then(|local| {
                    trace_returned_ref(tcx, body, local, &mut seen.clone(), depth)
                }),
                _ => None,
            }?;
            if source.is_some_and(|old| old != candidate) {
                return None;
            }
            source = Some(candidate);
        }
        if depth > 0
            && let TerminatorKind::Call {
                func,
                args,
                destination,
                ..
            } = &data.rapx_terminator().kind
            && destination.local == local
            && destination.projection.is_empty()
        {
            let callee = mir_utils::dep_callee_def_id(func)?;
            if !tcx.is_mir_available(callee) {
                return None;
            }
            let callee_body = tcx.optimized_mir(callee);
            let arg_index = trace_returned_ref(
                tcx,
                callee_body,
                rustc_middle::mir::RETURN_PLACE,
                &mut HashSet::new(),
                depth - 1,
            )?;
            let arg_local = args
                .get(arg_index)
                .and_then(|arg| operand_local(&arg.node))?;
            let candidate = match body.local_decls[arg_local].ty.kind() {
                ty::Ref(..) => {
                    trace_returned_ref(tcx, body, arg_local, &mut seen.clone(), depth - 1)
                }
                ty::RawPtr(..) => {
                    trace_source_arg(tcx, body, arg_local, &mut HashSet::new(), depth - 1)
                }
                _ => None,
            }?;
            if source.is_some_and(|old| old != candidate) {
                return None;
            }
            source = Some(candidate);
        }
    }
    source
}

fn operand_local(operand: &Operand<'_>) -> Option<Local> {
    match operand {
        Operand::Copy(place) | Operand::Move(place) if place.projection.is_empty() => {
            Some(place.local)
        }
        _ => None,
    }
}

// ── Origin-based parameter safety ────────────────────────────────

pub(crate) fn alias_proved_for_param_local(
    tcx: TyCtxt<'_>,
    caller: DefId,
    local_index: usize,
    kind: HazardKind,
) -> HazardCheck {
    let body = tcx.optimized_mir(caller);
    let ty = body.local_decls[Local::from_usize(local_index)].ty;
    match ty.kind() {
        ty::Ref(_, _, ty::Mutability::Mut) => HazardCheck::Safe(
            "returned view reinterprets a &mut param; no hidden raw-pointer conflict".into(),
        ),
        ty::Ref(_, _, ty::Mutability::Not) => {
            if kind == HazardKind::UniqueView {
                HazardCheck::Violation(
                    "shared reference origin cannot safely produce a unique mut view".into(),
                )
            } else {
                HazardCheck::Safe(
                    "returned shared view tied to shared reference; no shared alias conflict"
                        .into(),
                )
            }
        }
        _ if !matches!(ty.kind(), ty::RawPtr(..))
            && local_index >= 1
            && local_index <= body.arg_count =>
        {
            HazardCheck::Safe(
                "returned view derives from an owned parameter; no external alias risk".into(),
            )
        }
        _ => HazardCheck::Inconclusive,
    }
}

pub(crate) fn is_origin_a_reference(tcx: TyCtxt<'_>, caller: DefId, origin: &PlaceKey) -> bool {
    let body = tcx.optimized_mir(caller);
    let PlaceBaseKey::Local(mut local) = origin.base else {
        return false;
    };
    if let ty::Ref(..) = body.local_decls[Local::from_usize(local)].ty.kind() {
        return true;
    }
    let (resolved, _) = crate::analysis::alias::tree::AliasTree::build(tcx, caller)
        .resolve_local_to_root(Local::from_usize(local));
    if resolved >= 1 && resolved <= body.arg_count {
        local = resolved;
    }
    matches!(
        body.local_decls[Local::from_usize(local)].ty.kind(),
        ty::Ref(..)
    )
}

/// Resolve `origin` to a parameter MIR local, tracing through local-copy origins
/// when the base is not itself a parameter.
///
/// Returns a 1-based MIR local index (usable directly with `Local::from_usize`),
/// or `None` when the origin does not trace back to a parameter.
pub(crate) fn resolve_param_origin(
    tcx: TyCtxt<'_>,
    caller: DefId,
    origin: &PlaceKey,
) -> Option<usize> {
    let body = tcx.optimized_mir(caller);
    if let PlaceBaseKey::Local(local) = origin.base {
        if local >= 1 && local <= body.arg_count {
            return Some(local);
        }
        let (resolved, _fields) = crate::analysis::alias::tree::AliasTree::build(tcx, caller)
            .resolve_local_to_root(Local::from_usize(local));
        if resolved >= 1 && resolved <= body.arg_count {
            return Some(resolved);
        }
    }
    None
}

/// Return the 0-based argument index for `origin` when it is a direct, whole
/// raw-pointer parameter (no field projections, no local-copy tracing).
///
/// Unlike [`resolve_param_origin`], this returns a 0-based index into the call
/// argument list (used by `callsite_arg_origins`) and does not trace through the
/// alias tree.
fn param_index_of_origin(tcx: TyCtxt<'_>, caller: DefId, origin: &PlaceKey) -> Option<usize> {
    let PlaceBaseKey::Local(local) = origin.base else {
        return None;
    };
    if !origin.fields.is_empty() {
        return None;
    }
    let body = tcx.optimized_mir(caller);
    if local == 0 || local > body.arg_count {
        return None;
    }
    let ty = body.local_decls[Local::from_usize(local)].ty;
    matches!(ty.kind(), TyKind::RawPtr(..)).then_some(local - 1)
}

// ── Escape analysis ──────────────────────────────────────────────

pub(crate) fn destination_flows_to_return(
    tcx: TyCtxt<'_>,
    caller: DefId,
    destination: Option<Local>,
) -> bool {
    destination_return_path(tcx, caller, destination).is_some()
}

/// A field path through tuples, arrays and ADTs. The variant of a field is 0
/// unless its type is an enum, and element `i` of an array is field `i`.
pub(crate) type VariantFieldPath = Vec<(VariantIdx, FieldIdx)>;

/// Where `destination` is stored in the return place: `[]` when it is returned
/// as a whole, otherwise the fields that lead to it, such as element `i` of a
/// tuple or the payload of `Some`. `None` when it does not flow to the return
/// place.
pub(crate) fn destination_return_path(
    tcx: TyCtxt<'_>,
    caller: DefId,
    destination: Option<Local>,
) -> Option<VariantFieldPath> {
    let destination = destination?;
    if destination.as_usize() == 0 {
        return Some(Vec::new());
    }
    let body = tcx.optimized_mir(caller);
    // A temporary may have the return type but only control a branch.
    // Follow value flow to _0, including copies across out-of-order blocks.
    // Each entry is a local that holds the view and where it is stored in it.
    let mut views = vec![(destination, Vec::new())];
    let mut next = 0;
    while let Some((local, path)) = views.get(next).cloned() {
        next += 1;
        for block in body.basic_blocks.iter() {
            let term = &block.rapx_terminator().kind;
            let flows = block.statements.iter().filter_map(|statement| {
                let StatementKind::Assign(assign) = &statement.kind else {
                    return None;
                };
                let (target, rvalue) = assign.as_ref();
                let mut target_path = field_path(target);
                target_path.extend(view_path_in_rvalue(rvalue, local, &path)?);
                Some((target.local, target_path))
            });
            // Conservatively allow calls to forward views through pointers
            // and aggregates. A scalar observation cannot carry the borrow.
            let call = match term {
                TerminatorKind::Call {
                    destination: out, ..
                } if terminator_uses_any_local(term, |used| used == local)
                    && !out.ty(&body.local_decls, tcx).ty.is_primitive() =>
                {
                    Some((out.local, field_path(out)))
                }
                _ => None,
            };
            for view in flows.chain(call) {
                if view.0 == rustc_middle::mir::RETURN_PLACE {
                    return Some(view.1);
                }
                if !views.contains(&view) {
                    views.push(view);
                }
            }
        }
    }
    None
}

/// The fields a place selects, up to its first dereference.
fn field_path(place: &Place<'_>) -> VariantFieldPath {
    let mut path = Vec::new();
    let mut variant = FIRST_VARIANT;
    for projection in place.projection {
        match projection {
            ProjectionElem::Downcast(_, index) => variant = index,
            ProjectionElem::Field(field, _) => {
                path.push((std::mem::replace(&mut variant, FIRST_VARIANT), field));
            }
            ProjectionElem::Deref => break,
            _ => {}
        }
    }
    path
}

/// Where a view stored at `path` of `local` is stored in the value of `rvalue`.
/// `None` when `rvalue` does not carry the view.
fn view_path_in_rvalue(
    rvalue: &Rvalue<'_>,
    local: Local,
    path: &[(VariantIdx, FieldIdx)],
) -> Option<VariantFieldPath> {
    // The part of `path` left below the fields `place` selects. A path may end
    // early, at the result of a call.
    let below = |place: &Place<'_>| {
        let selected = field_path(place);
        let common = selected.len().min(path.len());
        (place.local == local && selected[..common] == path[..common])
            .then(|| path[common..].to_vec())
    };
    // Loading the pointee by value does not copy the reference that was
    // dereferenced.
    let loaded = |place: &Place<'_>| below(place).filter(|_| !place.is_indirect());
    match rvalue {
        // Borrowing through a projection keeps the view.
        Rvalue::Ref(_, _, place) | Rvalue::RawPtr(_, place) => below(place).map(|_| Vec::new()),
        Rvalue::Aggregate(kind, operands) => {
            operands.iter_enumerated().find_map(|(field, operand)| {
                let stored = loaded(operand_mir_place(operand)?)?;
                let mut path = match **kind {
                    // The data pointer and the pointer made from it.
                    AggregateKind::RawPtr(..) => Vec::new(),
                    AggregateKind::Adt(_, variant, _, _, union_field) => {
                        vec![(variant, union_field.unwrap_or(field))]
                    }
                    _ => vec![(FIRST_VARIANT, field)],
                };
                path.extend(stored);
                Some(path)
            })
        }
        // A cast yields a pointer, or other fields after a transmute.
        Rvalue::Cast(_, operand, _) => loaded(operand_mir_place(operand)?).map(|_| Vec::new()),
        Rvalue::Use(operand, ..) => loaded(operand_mir_place(operand)?),
        Rvalue::CopyForDeref(place) => loaded(place),
        _ => None,
    }
}

pub(crate) fn self_field_origin(
    tcx: TyCtxt<'_>,
    caller: DefId,
    place: &PlaceKey,
) -> Option<FieldOrigin> {
    let PlaceBaseKey::Local(local) = place.base else {
        return None;
    };
    resolve_self_field_origin(tcx, caller, local, &place.fields)
}

pub(crate) fn any_struct_field_origin(
    tcx: TyCtxt<'_>,
    caller: DefId,
    place: &PlaceKey,
) -> Option<FieldOrigin> {
    let PlaceBaseKey::Local(local) = place.base else {
        return None;
    };
    if place.fields.is_empty() {
        return None;
    }
    resolve_any_field_origin(tcx, caller, local, &place.fields)
}

/// The mutability (`Not` / `Mut`) of the borrow carried by `self_local`'s type
/// (a `&T` / `&mut T`), or `None` if it is not a reference. `self_local` is
/// `_1` for a method receiver, and any parameter for a free function.
fn self_borrow_mutability(
    tcx: TyCtxt<'_>,
    def_id: DefId,
    self_local: Local,
) -> Option<ty::Mutability> {
    let body = tcx.optimized_mir(def_id);
    match body.local_decls[self_local].ty.kind_ref() {
        TyKind::Ref(_, _, m) => Some(*m),
        _ => None,
    }
}

pub(crate) fn escaped_self_field_violation(
    tcx: TyCtxt<'_>,
    current: DefId,
    origin: &FieldOrigin,
) -> Option<String> {
    if public_raw_field(tcx, origin) {
        return Some(format!(
            "returned view escapes while raw field `{}` is public",
            origin.field_name
        ));
    }
    let current_self = self_borrow_mutability(tcx, current, Local::from_usize(1));
    for impl_def_id in impls_for_struct(tcx, origin.struct_def_id) {
        for item in tcx.associated_item_def_ids(impl_def_id) {
            if *item == current {
                continue;
            }
            if !matches!(tcx.def_kind(*item), DefKind::Fn | DefKind::AssocFn) {
                continue;
            }
            if get_fn_safety(tcx, *item) == Safety::Unsafe {
                continue;
            }
            let Some(assoc) = tcx.opt_associated_item(*item) else {
                continue;
            };
            if !matches!(assoc.kind, AssocKind::Fn { has_self: true, .. }) {
                continue;
            }
            if !tcx.is_mir_available(*item) {
                continue;
            }
            if let Some(reason) =
                check_fn_against_field(tcx, *item, origin, current_self, Local::from_usize(1))
            {
                return Some(reason);
            }
        }
    }
    // A raw field is also reachable from free functions in the same module
    // (Rust privacy is module-scoped), so a free fn that writes or exposes the
    // field breaks encapsulation exactly like a method would.
    for (fn_def_id, param_locals) in free_fns_for_struct(tcx, origin.struct_def_id) {
        if fn_def_id == current {
            continue;
        }
        if get_fn_safety(tcx, fn_def_id) == Safety::Unsafe {
            continue;
        }
        if !tcx.is_mir_available(fn_def_id) {
            continue;
        }
        for param_local in param_locals {
            if let Some(reason) =
                check_fn_against_field(tcx, fn_def_id, origin, current_self, param_local)
            {
                return Some(reason);
            }
        }
    }
    None
}

/// Check whether `item` (a struct method or a same-module free function) writes
/// or exposes the raw field `origin` through the borrow carried by `self_local`.
/// A shared current borrow (`&self`) is not invalidated by a mutable item borrow
/// (`&mut self`), and a mutable/mutable pair is likewise fine; any other
/// combination is a violation. Returns the violation description, or `None`.
fn check_fn_against_field(
    tcx: TyCtxt<'_>,
    item: DefId,
    origin: &FieldOrigin,
    current_self: Option<ty::Mutability>,
    self_local: Local,
) -> Option<String> {
    let item_self = self_borrow_mutability(tcx, item, self_local);
    if method_writes_self_field(tcx, item, self_local, origin.field_index) {
        if current_self.is_none() || item_self.is_none() {
            return None;
        }
        if let (Some(ty::Mutability::Not), Some(ty::Mutability::Mut)) = (current_self, item_self) {
            return None;
        }
        return Some(format!(
            "safe fn `{}` writes through raw field `{}`",
            tcx.def_path_str(item),
            origin.field_name
        ));
    }
    if method_exposes_self_field(tcx, item, self_local, origin.field_index) {
        if current_self.is_none() || item_self.is_none() {
            return None;
        }
        if let (Some(ty::Mutability::Not), Some(ty::Mutability::Mut)) = (current_self, item_self) {
            return None;
        }
        if let (Some(ty::Mutability::Mut), Some(ty::Mutability::Mut)) = (current_self, item_self) {
            return None;
        }
        return Some(format!(
            "safe fn `{}` exposes raw field `{}`",
            tcx.def_path_str(item),
            origin.field_name
        ));
    }
    None
}

fn public_raw_field(tcx: TyCtxt<'_>, origin: &FieldOrigin) -> bool {
    let adt = tcx.adt_def(origin.struct_def_id);
    let Some(field) = adt.all_fields().nth(origin.field_index) else {
        return false;
    };
    field.vis.is_public()
}

fn impls_for_struct(tcx: TyCtxt<'_>, struct_def_id: DefId) -> Vec<DefId> {
    let mut impls = tcx.inherent_impls(struct_def_id).to_vec();

    for item_id in tcx.hir_crate_items(()).free_items() {
        let item = tcx.hir_item(item_id);
        let rustc_hir::ItemKind::Impl(impl_details) = &item.kind else {
            continue;
        };
        let rustc_hir::TyKind::Path(rustc_hir::QPath::Resolved(_, path)) =
            &impl_details.self_ty.kind
        else {
            continue;
        };
        let rustc_hir::def::Res::Def(_, def_id) = path.res else {
            continue;
        };
        if def_id != struct_def_id {
            continue;
        }
        let impl_def_id = item_id.owner_id.to_def_id();
        if !impls.contains(&impl_def_id) {
            impls.push(impl_def_id);
        }
    }

    impls
}

/// Collect the free functions in the struct's own module that take a
/// `&Struct` / `&mut Struct` parameter. Rust privacy is module-scoped, so only
/// those can reach a private raw field. Each entry pairs the function with the
/// parameter locals that carry the struct reference.
fn free_fns_for_struct(tcx: TyCtxt<'_>, struct_def_id: DefId) -> Vec<(DefId, Vec<Local>)> {
    let Some(struct_local) = struct_def_id.as_local() else {
        return Vec::new();
    };
    let struct_module = tcx.parent_module_from_def_id(struct_local);
    let mut fns = Vec::new();
    for item_id in tcx.hir_crate_items(()).free_items() {
        let item = tcx.hir_item(item_id);
        let rustc_hir::ItemKind::Fn { .. } = &item.kind else {
            continue;
        };
        let fn_def_id = item_id.owner_id.to_def_id();
        let Some(fn_local) = fn_def_id.as_local() else {
            continue;
        };
        if tcx.parent_module_from_def_id(fn_local) != struct_module {
            continue;
        }
        let param_locals = struct_ref_param_locals(tcx, fn_def_id, struct_def_id);
        if !param_locals.is_empty() {
            fns.push((fn_def_id, param_locals));
        }
    }
    fns
}

/// Return the parameter locals of `def_id` whose type is a `&Struct` /
/// `&mut Struct` reference to `struct_def_id`.
fn struct_ref_param_locals(tcx: TyCtxt<'_>, def_id: DefId, struct_def_id: DefId) -> Vec<Local> {
    let body = tcx.optimized_mir(def_id);
    (1..=body.arg_count)
        .filter_map(|i| {
            let local = Local::from_usize(i);
            match body.local_decls[local].ty.kind() {
                TyKind::Ref(_, pointee, _) => match pointee.kind() {
                    TyKind::Adt(adt_def, _) => (adt_def.did() == struct_def_id).then_some(local),
                    _ => None,
                },
                _ => None,
            }
        })
        .collect()
}

/// Whether `method` writes through the raw field `field_index` of the struct
/// borrowed via `self_local` (`_1` for a method, any parameter for a free fn).
fn method_writes_self_field(
    tcx: TyCtxt<'_>,
    method: DefId,
    self_local: Local,
    field_index: usize,
) -> bool {
    let body = tcx.optimized_mir(method);
    let tree = crate::analysis::alias::tree::AliasTree::build(tcx, method);
    let origin = self_field_key(self_local, field_index);

    for block in body.basic_blocks.iter() {
        for statement in &block.statements {
            let StatementKind::Assign(assign) = &statement.kind else {
                continue;
            };
            let (target, _) = assign.as_ref();
            if place_is_raw_access_to_origin(target, &origin, &tree, &body.local_decls)
                || place_raw_accesses_self_field(tcx, method, target, self_local, field_index)
            {
                return true;
            }
        }

        let terminator = &block.rapx_terminator();
        if terminator_writes_origin(
            tcx,
            method,
            &terminator.kind,
            std::slice::from_ref(&origin),
            &tree,
            &HashSet::new(),
        ) {
            return true;
        }
    }

    false
}

/// Whether `place` is a raw-pointer deref whose operand traces back to the
/// field `field_index` of the struct borrowed via `self_local`.
fn place_raw_accesses_self_field(
    tcx: TyCtxt<'_>,
    method: DefId,
    place: &Place<'_>,
    self_local: Local,
    field_index: usize,
) -> bool {
    let body = tcx.optimized_mir(method);
    let has_raw_deref = place.projection.iter().any(|projection| {
        if let ProjectionElem::Deref = projection {
            matches!(
                body.local_decls[place.local].ty.kind(),
                TyKind::RawPtr(_, _)
            )
        } else {
            false
        }
    });
    if !has_raw_deref {
        return false;
    }
    local_traces_to_self_field(
        tcx,
        method,
        place.local,
        self_local,
        field_index,
        &mut HashSet::new(),
    )
}

/// Backward-traces `local` through MIR assignments to check whether its value
/// is derived from `(*self_local).field_index`.
fn local_traces_to_self_field(
    tcx: TyCtxt<'_>,
    method: DefId,
    local: Local,
    self_local: Local,
    field_index: usize,
    seen: &mut HashSet<Local>,
) -> bool {
    if !seen.insert(local) {
        return false;
    }
    let body = tcx.optimized_mir(method);
    for block in body.basic_blocks.iter() {
        for statement in &block.statements {
            let StatementKind::Assign(assign) = &statement.kind else {
                continue;
            };
            let (target, rvalue) = assign.as_ref();
            if target.local != local {
                continue;
            }
            let Some(source) = mir_utils::rvalue_source_place(rvalue) else {
                continue;
            };
            let source_key = PlaceKey::from_mir_place(source);
            if source_key.base == PlaceBaseKey::Local(self_local.as_usize())
                && source_key.fields.first() == Some(&field_index)
            {
                return true;
            }
            if source_key.fields.is_empty()
                && local_traces_to_self_field(
                    tcx,
                    method,
                    source.local,
                    self_local,
                    field_index,
                    seen,
                )
            {
                return true;
            }
        }
    }
    seen.remove(&local);
    false
}

/// Whether `method` returns a raw-pointer-bearing value derived from the field
/// `field_index` of the struct borrowed via `self_local`, i.e. it leaks the raw
/// field to the caller.
fn method_exposes_self_field(
    tcx: TyCtxt<'_>,
    method: DefId,
    self_local: Local,
    field_index: usize,
) -> bool {
    let body = tcx.optimized_mir(method);

    let self_ty = body.local_decls[self_local].ty;
    if !matches!(self_ty.kind(), TyKind::Ref(_, _, _)) {
        return false;
    }

    let ret_ty = body.local_decls[Local::from_usize(0)].ty;
    if !mir_utils::type_contains_raw_ptr(tcx, ret_ty) {
        return false;
    }

    let tree = crate::analysis::alias::tree::AliasTree::build(tcx, method);
    let origin = self_field_key(self_local, field_index);

    for block in body.basic_blocks.iter() {
        for statement in &block.statements {
            let StatementKind::Assign(assign) = &statement.kind else {
                continue;
            };
            let (target, rvalue) = assign.as_ref();
            if target.local.as_usize() == 0 && rvalue_mentions_origin(rvalue, &origin, &tree) {
                return true;
            }
        }
    }

    false
}

fn rvalue_mentions_origin(
    rvalue: &Rvalue<'_>,
    origin: &PlaceKey,
    tree: &crate::analysis::alias::tree::AliasTree,
) -> bool {
    rvalue_any_place_matching(rvalue, &mut |place| {
        let key = PlaceKey::from_mir_place(place);
        let resolved = if key.fields.is_empty() {
            let (root, fields) = tree.resolve_local_to_root(place.local);
            PlaceKey::from_origin(root, fields)
        } else {
            key
        };
        resolved.overlaps(origin)
    })
}

/// The `PlaceKey` for `(*self_local).field_index`.
fn self_field_key(self_local: Local, field_index: usize) -> PlaceKey {
    PlaceKey {
        base: PlaceBaseKey::Local(self_local.as_usize()),
        fields: vec![field_index],
    }
}

// ── Local hazard scanning ────────────────────────────────────────

pub(crate) fn local_hazard_violation(
    tcx: TyCtxt<'_>,
    caller: DefId,
    call_block: BasicBlock,
    destination: Option<Local>,
    origins: &[PlaceKey],
    kind: HazardKind,
    view_len_place: Option<PlaceKey>,
) -> Option<String> {
    local_hazard_violation_with(
        tcx,
        caller,
        call_block,
        destination,
        origins,
        kind,
        false,
        view_len_place,
    )
}

#[allow(clippy::too_many_arguments)]
fn local_hazard_violation_with<'tcx>(
    tcx: TyCtxt<'tcx>,
    caller: DefId,
    call_block: BasicBlock,
    destination: Option<Local>,
    origins: &[PlaceKey],
    kind: HazardKind,
    strict_call_escape: bool,
    view_len_place: Option<PlaceKey>,
) -> Option<String> {
    let body = tcx.optimized_mir(caller);
    let tree = crate::analysis::alias::tree::AliasTree::build(tcx, caller);
    let slice_range = slice_parts(tcx, body, call_block).and_then(|(pointer, length)| {
        SliceByteRange::from_parts(tcx, caller, body, pointer, length, &tree)
    });
    let mut origins = origins.to_vec();
    expand_origin_aliases(&tree, &mut origins);
    let mut hazard_locals: HashSet<Local> = destination.into_iter().collect();
    expand_hazard_alias_locals(body, body.basic_blocks.iter(), &mut hazard_locals);
    origins.retain(|origin| !origin.local().is_some_and(|l| hazard_locals.contains(&l)));
    let check_writes = destination.is_none() || !is_raw_slice_call(tcx, body, call_block);
    let raw_read_matches = |place: &Place<'tcx>| {
        slice_range
            .as_ref()
            .and_then(|range| range.overlaps_deref(tcx, caller, body, &tree, place, false))
            .unwrap_or_else(|| {
                place_is_raw_access_to_any_origin(place, &origins, &tree, &body.local_decls)
            })
    };
    let vec_owners = find_as_ptr_receivers(tcx, caller, &origins, &tree, true);
    let reachable = blocks_reachable_after_call(tcx, caller, call_block);
    let view_pointers = destination
        .filter(|_| {
            check_writes && kind == HazardKind::UniqueView && !reachable.contains(&call_block)
        })
        .map(|view| view_derived_locals(tcx, caller, body, view))
        .unwrap_or_default();

    for (block_index, block) in reverse_postorder_blocks(body) {
        if !reachable.contains(&block_index) {
            continue;
        }
        for (stmt_index, statement) in block.statements.iter().enumerate() {
            match &statement.kind {
                StatementKind::StorageDead(local) => {
                    hazard_locals.remove(local);
                }
                StatementKind::Assign(assign) => {
                    let (target, rvalue) = assign.as_ref();
                    extend_view_locals(body, target, rvalue, &mut hazard_locals);
                    if !hazard_locals.is_empty()
                        && !hazard_locals.contains(&target.local)
                        && check_writes
                        && place_is_raw_access_to_any_origin(
                            target,
                            &origins,
                            &tree,
                            &body.local_decls,
                        )
                        && hazard_used_after_statement(
                            tcx,
                            caller,
                            block_index,
                            stmt_index,
                            &hazard_locals,
                        )
                    {
                        return Some(format!(
                            "raw write through original pointer after {:?} view creation",
                            kind
                        ));
                    }
                    if !hazard_locals.is_empty()
                        && !hazard_locals.contains(&target.local)
                        && kind == HazardKind::UniqueView
                        && !mir_utils::rvalue_source_place(rvalue)
                            .is_some_and(|place| hazard_locals.contains(&place.local))
                        && !rvalue_reads_like_view(rvalue, tcx, caller, &origins, &tree)
                        && rvalue_any_place_matching(rvalue, &mut |place| raw_read_matches(place))
                        && hazard_used_after_statement(
                            tcx,
                            caller,
                            block_index,
                            stmt_index,
                            &hazard_locals,
                        )
                    {
                        return Some(format!(
                            "raw read through original pointer after {:?} view creation",
                            kind
                        ));
                    }
                }
                _ => {}
            }
        }

        if !hazard_locals.is_empty() {
            let terminator = &block.rapx_terminator();
            if check_writes
                && terminator_writes_origin(
                    tcx,
                    caller,
                    &terminator.kind,
                    &origins,
                    &tree,
                    &view_pointers,
                )
                && hazard_used_after_block(tcx, caller, block_index, &hazard_locals)
            {
                return Some(format!(
                    "raw write call through original pointer after {:?} view creation",
                    kind
                ));
            }
            if kind == HazardKind::UniqueView
                && !vec_owners.is_empty()
                && terminator_invalidates_vec_owner(
                    tcx,
                    caller,
                    &terminator.kind,
                    &vec_owners,
                    &tree,
                )
                && hazard_used_after_block(tcx, caller, block_index, &hazard_locals)
            {
                return Some(
                    "Vec may reallocate while a raw-derived mutable view is still live".to_string(),
                );
            }
            if strict_call_escape
                && block_index != call_block
                && !terminator_is_benign_origin_use(tcx, &terminator.kind)
                && origins
                    .iter()
                    .any(|origin| terminator_uses_origin(&terminator.kind, origin, &tree))
                && hazard_used_after_block(tcx, caller, block_index, &hazard_locals)
            {
                return Some(format!(
                    "raw pointer escapes to another call while the {:?} view is live",
                    kind
                ));
            }
            if view_len_place.is_some()
                && let TerminatorKind::Call {
                    func,
                    args,
                    destination: call_dest,
                    ..
                } = &terminator.kind
            {
                let callee = mir_utils::dep_callee_def_id(func);
                if let Some((_, source_arg)) =
                    callee.and_then(|id| raw_pointer_view_from_mir(tcx, id))
                    && let Some(ptr_place) = args
                        .get(source_arg)
                        .and_then(|arg| operand_place(&arg.node))
                {
                    let offset_eq = is_ptr_add_offset_eq(
                        tcx,
                        caller,
                        &ptr_place,
                        view_len_place.as_ref().unwrap(),
                    );
                    let from_add = is_ptr_from_ptr_add(tcx, caller, &ptr_place);
                    if offset_eq || from_add {
                        hazard_locals.insert(call_dest.local);
                        continue;
                    }
                }
            }
        }
    }

    None
}

pub(crate) fn is_raw_slice_call<'tcx>(
    tcx: TyCtxt<'tcx>,
    body: &Body<'tcx>,
    block: BasicBlock,
) -> bool {
    slice_parts(tcx, body, block).is_some()
}

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub(crate) enum SliceWriteOverlap {
    Unresolved,
    NonEmptySlice,
    Confirmed,
}

#[derive(Clone)]
pub(crate) enum SliceUse {
    Local(usize, usize),
    Call {
        position: usize,
        callee: DefId,
        view_args: Vec<usize>,
    },
}

/// Find later uses for each certainty of a conflicting write.
pub(crate) fn slice_write_candidates<'tcx>(
    tcx: TyCtxt<'tcx>,
    caller: DefId,
    body: &Body<'tcx>,
    path: &[(usize, BasicBlock)],
    call_index: usize,
    destination: Local,
) -> impl Iterator<Item = (SliceUse, SliceWriteOverlap)> {
    let mut candidates = Vec::new();
    let Some((pointer, length)) = slice_parts(tcx, body, path[call_index].1) else {
        return candidates.into_iter();
    };
    let blocks: Vec<_> = path.iter().map(|&(_, block)| block).collect();
    let bindings = mir_utils::LocalBindings::collect_on_path(body, &blocks);
    let tree =
        crate::analysis::alias::tree::AliasTree::build_on_path(tcx, caller, &blocks, &bindings);
    let range = SliceByteRange::from_parts(tcx, caller, body, pointer, length, &tree);
    let origin = operand_mir_place(pointer);
    let address = origin.and_then(|place| tree.resolve_pointer_address(place.as_ref()));
    let origin = origin.map(|place| resolve_mir_place_tree(&tree, place));
    let nonempty_can_overlap = range.is_none()
        && address.is_some()
        && mir_utils::pointee_ty(pointer.ty(body, tcx))
            .and_then(|ty| mir_utils::layout_of_ty(tcx, caller, ty))
            .is_some_and(|layout| layout.size.bytes() > 0)
        && bindings.is_stable(destination, &[]);
    use Origin::{MaybeSliceStart, MaybeView, Other, SliceStart, View};
    let mut places = SlicePlaces::new(&tree, &bindings, address.as_ref());
    // Record writes using the bindings at the write site, then wait for a later view use.
    let mut pending = [false; 3];
    let mut seen_local_use = [false; 3];
    let mut observe_use = |site: SliceUse, pending: [bool; 3], definite: bool| {
        for overlap in [
            SliceWriteOverlap::Unresolved,
            SliceWriteOverlap::NonEmptySlice,
            SliceWriteOverlap::Confirmed,
        ] {
            if pending[overlap as usize] {
                let overlap = if definite {
                    overlap
                } else {
                    SliceWriteOverlap::Unresolved
                };
                if matches!(site, SliceUse::Local(..)) {
                    if seen_local_use[overlap as usize] {
                        continue;
                    }
                    seen_local_use[overlap as usize] = true;
                }
                candidates.push((site.clone(), overlap));
            }
        }
    };
    let classify = |pointer: rustc_middle::mir::PlaceRef<'tcx>,
                    size: Option<i128>,
                    same_origin,
                    places: &SlicePlaces<'_>| {
        if size == Some(0) {
            return None;
        }
        let origin = places.pointer_origin(pointer);
        match origin {
            View => return None,
            MaybeView | MaybeSliceStart => {
                return Some(SliceWriteOverlap::Unresolved);
            }
            Other if tree.pointer_comes_from(pointer, destination) => return None,
            _ => {}
        }
        let same_start = origin == SliceStart || places.has_slice_start(pointer);
        let overlap = range.as_ref().and_then(|range| {
            if same_start {
                Some(size? > 0 && range.start < range.end)
            } else {
                range.overlaps(&tree, pointer, true, || size)
            }
        });
        match overlap {
            Some(true) => Some(SliceWriteOverlap::Confirmed),
            Some(false) => None,
            None if nonempty_can_overlap && same_start && size.is_some_and(|size| size > 0) => {
                Some(SliceWriteOverlap::NonEmptySlice)
            }
            None if same_start || same_origin => Some(SliceWriteOverlap::Unresolved),
            None => None,
        }
    };
    for (index, &(position, block)) in path.iter().enumerate() {
        let data = &body.basic_blocks[block];
        let after_creation = index > call_index;
        for (stmt_index, statement) in data.statements.iter().enumerate() {
            match &statement.kind {
                StatementKind::Assign(assign) => {
                    let (target, value) = assign.as_ref();
                    if pending.iter().any(|&overlap| overlap) {
                        let uses = |origin| {
                            places.access_origin(target.as_ref()) == origin
                                || rvalue_any_place_matching(value, &mut |place| {
                                    let access =
                                        if matches!(value, Rvalue::Ref(..) | Rvalue::RawPtr(..)) {
                                            places.address_use(place.as_ref())
                                        } else {
                                            places.access_origin(place.as_ref())
                                        };
                                    access == origin
                                })
                        };
                        if uses(View) {
                            observe_use(SliceUse::Local(position, stmt_index), pending, true);
                        } else if uses(MaybeView) {
                            observe_use(SliceUse::Local(position, stmt_index), pending, false);
                        }
                    }
                    if after_creation
                        && let Some((pointer, ProjectionElem::Deref)) =
                            target.as_ref().last_projection()
                    {
                        let size = mir_utils::layout_of_ty(tcx, caller, target.ty(body, tcx).ty)
                            .map(|layout| i128::from(layout.size.bytes()));
                        let same_origin = origin.as_ref().is_some_and(|origin| {
                            place_is_raw_access_to_origin(target, origin, &tree, &body.local_decls)
                        });
                        if let Some(overlap) = classify(pointer, size, same_origin, &places) {
                            pending[overlap as usize] = true;
                        }
                    } else if after_creation
                        && origin.as_ref().is_some_and(|origin| {
                            place_is_raw_access_to_origin(target, origin, &tree, &body.local_decls)
                        })
                        && places.access_origin(target.as_ref()) != View
                    {
                        pending[SliceWriteOverlap::Unresolved as usize] = true;
                    }

                    places.assign(tcx, body, target, value);
                }
                StatementKind::StorageLive(local) | StatementKind::StorageDead(local) => {
                    places.clear_local(*local);
                }
                _ => {}
            }
        }
        let terminator = &data.rapx_terminator().kind;
        if pending.iter().any(|&overlap| overlap) {
            let (origin, site) = slice_terminator_use(
                tcx,
                caller,
                body,
                terminator,
                &places,
                position,
                data.statements.len(),
            );
            match origin {
                View => observe_use(site, pending, true),
                MaybeView => observe_use(site, pending, false),
                _ => {}
            }
        }
        if after_creation
            && let Some(overlap) =
                call_write_conflict(tcx, caller, terminator, &tree, |place, size| {
                    let same_origin = origin.as_ref().is_some_and(|origin| {
                        resolve_mir_place_tree(&tree, place).overlaps(origin)
                    });
                    let pointer = place.as_ref();
                    let shares_root = range
                        .as_ref()
                        .is_some_and(|range| range.shares_root(&tree, pointer));
                    classify(pointer, size, same_origin || shares_root, &places)
                })
        {
            pending[overlap as usize] = true;
        }
        if matches!(terminator, TerminatorKind::Call { .. }) {
            let origin = if index == call_index {
                View
            } else {
                view_call_source(tcx, caller, body, terminator, |local| {
                    places.pointer_origin(Place::from(local).as_ref()).is_view()
                })
                .map_or(Other, |local| {
                    places.pointer_origin(Place::from(local).as_ref())
                })
            };
            places.apply_call(tcx, caller, body, terminator, origin, index);
        }
    }
    candidates.into_iter()
}

/// Classify a use of slice data separately from a use of the reference or its owner.
fn slice_terminator_use<'tcx>(
    tcx: TyCtxt<'tcx>,
    caller: DefId,
    body: &Body<'tcx>,
    terminator: &TerminatorKind<'tcx>,
    places: &SlicePlaces<'_>,
    position: usize,
    statement: usize,
) -> (Origin, SliceUse) {
    let site = SliceUse::Local(position, statement);
    let drop_use = |place: &Place<'tcx>, ty| {
        if places.view_use(place.as_ref()).is_view() && drop_may_access_data(tcx, caller, ty) {
            Origin::MaybeView
        } else {
            Origin::Other
        }
    };
    let origin = match terminator {
        TerminatorKind::Drop { place, .. } => drop_use(place, place.ty(body, tcx).ty),
        TerminatorKind::Call { func, args, .. } | TerminatorKind::TailCall { func, args, .. } => {
            let callee = mir_utils::dep_callee_def_id(func);
            if let Some(callee) = callee
                && let Some(place) = args.first().and_then(|arg| operand_mir_place(&arg.node))
            {
                let ty = place.ty(body, tcx).ty;
                if diagnostic_api::is_drop(tcx, callee) {
                    return (drop_use(place, ty), site);
                }
                if diagnostic_api::is_drop_in_place(tcx, callee)
                    && let Some(ty) = mir_utils::pointee_ty(ty)
                {
                    return (drop_use(place, ty), site);
                }
                if crate::def_ids::is_manually_drop_drop(tcx, Some(callee))
                    && let Some(wrapper) = mir_utils::pointee_ty(ty)
                    && let TyKind::Adt(_, args) = wrapper.kind_ref()
                {
                    return (drop_use(place, args.type_at(0)), site);
                }
            }
            // Box construction transfers the payload into a fresh allocation.
            // An explicit allocator argument can still have its own effects.
            let payload =
                usize::from(callee.is_some_and(|callee| other_api::is_box_new(tcx, callee)));
            let uses_view = args
                .iter()
                .skip(payload)
                .filter_map(|arg| operand_mir_place(&arg.node))
                .any(|place| places.view_use(place.as_ref()).is_view());
            if !uses_view || call_avoids_referent_access(tcx, caller, func, args) {
                return (Origin::Other, site);
            }
            let direct_read = callee.is_some_and(|callee| diagnostic_api::is_ptr_read(tcx, callee))
                && args
                    .first()
                    .and_then(|arg| operand_mir_place(&arg.node))
                    .is_some_and(|place| places.pointer_origin(place.as_ref()) == Origin::View);
            if direct_read {
                return (Origin::View, site);
            }
            if let Some(callee) = callee {
                let view_args: Vec<_> = args
                    .iter()
                    .enumerate()
                    .filter_map(|(index, arg)| {
                        let place = operand_mir_place(&arg.node)?;
                        (places.view_use(place.as_ref()) == Origin::View).then_some(index)
                    })
                    .collect();
                if !view_args.is_empty() {
                    return (
                        Origin::View,
                        SliceUse::Call {
                            position,
                            callee,
                            view_args,
                        },
                    );
                }
            }
            Origin::MaybeView
        }
        TerminatorKind::SwitchInt { discr, .. } | TerminatorKind::Assert { cond: discr, .. } => {
            operand_mir_place(discr)
                .map_or(Origin::Other, |place| places.access_origin(place.as_ref()))
        }
        _ => Origin::Other,
    };
    (origin, site)
}

fn drop_may_access_data<'tcx>(tcx: TyCtxt<'tcx>, caller: DefId, ty: ty::Ty<'tcx>) -> bool {
    fn inspect<'tcx>(
        tcx: TyCtxt<'tcx>,
        env: ty::TypingEnv<'tcx>,
        ty: ty::Ty<'tcx>,
        remaining: usize,
    ) -> bool {
        if !ty.needs_drop(tcx, env) {
            return false;
        }
        let Some(remaining) = remaining.checked_sub(1) else {
            return true;
        };
        let inspect = |ty| inspect(tcx, env, ty, remaining);
        match ty.kind_ref() {
            TyKind::Adt(adt, args) if type_ids::is_std_box(adt.did()) => {
                let global = args.type_at(1).ty_adt_def().is_some_and(|adt| {
                    lang_api::matches(tcx, adt.did(), lang_api::LangItem::GlobalAlloc)
                });
                !global || inspect(args.type_at(0))
            }
            TyKind::Adt(adt, args) if !adt.has_dtor(tcx) => adt
                .all_fields()
                .any(|field| inspect(mir_utils::field_ty(tcx, field, args))),
            TyKind::Array(element, _) | TyKind::Slice(element) => inspect(*element),
            TyKind::Tuple(fields) => fields.iter().any(inspect),
            // An unmodeled destructor can read through a reference carried by the value.
            _ => true,
        }
    }

    inspect(
        tcx,
        crate::compat::typing_env_post_analysis(tcx, caller),
        ty,
        crate::limit::MAX_FIELD_DEPTH,
    )
}

fn reverse_postorder_blocks<'a, 'tcx>(
    body: &'a rustc_middle::mir::Body<'tcx>,
) -> impl Iterator<Item = (BasicBlock, &'a rustc_middle::mir::BasicBlockData<'tcx>)> {
    rustc_middle::mir::traversal::reverse_postorder(body)
}

/// Compute the set of locals that are live (between `StorageLive` and
/// `StorageDead`) at the deref point `(call_block, stmt_index)`, scanning
/// the function in execution order up to that point. Used by the callsite
/// shared-XOR-mutable check to ignore temporaries that have already gone dead
/// (e.g. a method call's `&self` receiver).
pub(crate) fn live_locals_at(
    tcx: TyCtxt<'_>,
    caller: DefId,
    call_block: BasicBlock,
    stmt_index: usize,
    seed_params: bool,
    track_moves: bool,
) -> HashSet<Local> {
    let body = tcx.optimized_mir(caller);
    // Parameters (`_1..=arg_count`) are live on entry and have no explicit
    // `StorageLive`; seed them so a `&self`/`String`/`Box` parameter is treated
    // as live until its `StorageDead`.
    let mut live: HashSet<Local> = if seed_params {
        (1..=body.arg_count).map(Local::from_usize).collect()
    } else {
        HashSet::new()
    };
    for (block, data) in reverse_postorder_blocks(body) {
        let reached = block == call_block;
        for (i, statement) in data.statements.iter().enumerate() {
            if reached && i >= stmt_index {
                break;
            }
            match &statement.kind {
                StatementKind::StorageLive(local) => {
                    live.insert(*local);
                }
                StatementKind::StorageDead(local) => {
                    live.remove(local);
                }
                StatementKind::Assign(assign) if track_moves => {
                    // A move out of a local (`std::mem::forget(data)` inlined as
                    // `_x = move data`) consumes it even without a `StorageDead`.
                    let (_, rvalue) = &**assign;
                    if let rustc_middle::mir::Rvalue::Use(operand, ..) = rvalue
                        && let Operand::Move(place) = operand
                    {
                        live.remove(&place.local);
                    }
                }
                _ => {}
            }
        }
        if reached {
            break;
        }
        // A call that *moves* a local out (`Box::into_raw(value)`) consumes it,
        // even though its `StorageDead` may only appear at the end of the body.
        if track_moves && let TerminatorKind::Call { args, .. } = &data.rapx_terminator().kind {
            for arg in args {
                if let Operand::Move(place) = &arg.node {
                    live.remove(&place.local);
                }
            }
        }
    }
    live
}

fn expand_origin_aliases(
    tree: &crate::analysis::alias::tree::AliasTree,
    origins: &mut Vec<PlaceKey>,
) {
    let mut changed = true;
    while changed {
        changed = false;
        for node in &tree.nodes {
            let local_key = PlaceKey {
                base: PlaceBaseKey::Local(node.local.as_usize()),
                fields: Vec::new(),
            };
            let (root, fields) = tree.resolve_local_to_root(node.local);
            let alias = PlaceKey::from_origin(root, fields);
            let related = origins.iter().any(|origin| {
                local_key.overlaps(origin)
                    || origin.overlaps(&local_key)
                    || alias.overlaps(origin)
                    || origin.overlaps(&alias)
            });
            if !related {
                continue;
            }
            if !origins.contains(&local_key) {
                origins.push(local_key);
                changed = true;
            }
            if !origins.contains(&alias) {
                origins.push(alias);
                changed = true;
            }
        }
    }
}

fn expand_hazard_alias_locals<'a, 'tcx: 'a>(
    body: &Body<'tcx>,
    blocks: impl Iterator<Item = &'a rustc_middle::mir::BasicBlockData<'tcx>> + Clone,
    hazard_locals: &mut HashSet<Local>,
) {
    let mut changed = true;
    while changed {
        changed = false;
        for block in blocks.clone() {
            for statement in &block.statements {
                let StatementKind::Assign(assign) = &statement.kind else {
                    continue;
                };
                let (target, rvalue) = assign.as_ref();
                changed |= extend_view_locals(body, target, rvalue, hazard_locals);
            }
        }
    }
}

fn extend_view_locals<'tcx>(
    body: &Body<'tcx>,
    target: &Place<'tcx>,
    rvalue: &Rvalue<'tcx>,
    locals: &mut HashSet<Local>,
) -> bool {
    view_address_source(body, target, rvalue)
        .is_some_and(|source| locals.contains(&source) && locals.insert(target.local))
}

fn view_address_source<'tcx>(
    body: &Body<'tcx>,
    target: &Place<'tcx>,
    rvalue: &Rvalue<'tcx>,
) -> Option<Local> {
    let target = target.as_local()?;
    if !matches!(
        body.local_decls[target].ty.kind(),
        TyKind::Ref(..) | TyKind::RawPtr(..)
    ) {
        return None;
    }
    let source = match rvalue {
        Rvalue::BinaryOp(rustc_middle::mir::BinOp::Offset, args) => operand_mir_place(&args.0),
        _ => mir_utils::rvalue_source_place(rvalue),
    };
    let source = source?;
    let derives_address = match rvalue {
        Rvalue::Ref(..) | Rvalue::RawPtr(..) => {
            matches!(source.projection.as_slice(), [ProjectionElem::Deref, rest @ ..]
                if !rest.contains(&ProjectionElem::Deref))
        }
        _ => source.projection.is_empty(),
    };
    derives_address.then_some(source.local)
}

fn hazard_used_after_statement(
    tcx: TyCtxt<'_>,
    caller: DefId,
    block: BasicBlock,
    stmt_index: usize,
    hazard_locals: &HashSet<Local>,
) -> bool {
    let body = tcx.optimized_mir(caller);
    let data = &body.basic_blocks[block];
    for statement in data.statements.iter().skip(stmt_index + 1) {
        if statement_uses_any_local(statement, |local| hazard_locals.contains(&local)) {
            return true;
        }
    }
    let terminator = &data.rapx_terminator();
    if terminator_uses_any_local(&terminator.kind, |local| hazard_locals.contains(&local)) {
        return true;
    }
    hazard_used_after_block(tcx, caller, block, hazard_locals)
}

fn hazard_used_after_block(
    tcx: TyCtxt<'_>,
    caller: DefId,
    start: BasicBlock,
    hazard_locals: &HashSet<Local>,
) -> bool {
    let body = tcx.optimized_mir(caller);
    let mut seen = HashSet::new();
    let mut stack: Vec<_> = body.basic_blocks[start]
        .rapx_terminator()
        .successors()
        .collect();

    while let Some(block) = stack.pop() {
        if !seen.insert(block) {
            continue;
        }
        let data = &body.basic_blocks[block];
        for statement in &data.statements {
            if statement_uses_any_local(statement, |local| hazard_locals.contains(&local)) {
                return true;
            }
        }
        let terminator = &data.rapx_terminator();
        if terminator_uses_any_local(&terminator.kind, |local| hazard_locals.contains(&local)) {
            return true;
        }
        stack.extend(terminator.successors());
    }

    false
}

fn statement_uses_any_local(
    statement: &rustc_middle::mir::Statement<'_>,
    matches: impl Fn(Local) -> bool,
) -> bool {
    let StatementKind::Assign(assign) = &statement.kind else {
        return false;
    };
    let (target, rvalue) = assign.as_ref();
    (!target.projection.is_empty() && matches(target.local))
        || rvalue_any_place_matching(rvalue, &mut |place| matches(place.local))
}

fn terminator_uses_any_local(
    terminator: &TerminatorKind<'_>,
    matches: impl Fn(Local) -> bool,
) -> bool {
    terminator_uses_place(terminator, |place| matches(place.local))
}

fn terminator_uses_place<'tcx>(
    terminator: &TerminatorKind<'tcx>,
    matches: impl Fn(&Place<'tcx>) -> bool,
) -> bool {
    match terminator {
        TerminatorKind::Call { args, .. } => args.iter().any(|arg| match &arg.node {
            Operand::Copy(place) | Operand::Move(place) => matches(place),
            Operand::Constant(_) => false,
            Operand::RuntimeChecks(_) => false,
        }),
        TerminatorKind::SwitchInt { discr, .. } | TerminatorKind::Assert { cond: discr, .. } => {
            match discr {
                Operand::Copy(place) | Operand::Move(place) => matches(place),
                Operand::Constant(_) => false,
                Operand::RuntimeChecks(_) => false,
            }
        }
        TerminatorKind::Drop { place, .. } => matches(place),
        _ => false,
    }
}

/// Resolve a MIR place through the alias tree, including tracked aggregate fields.
fn resolve_mir_place_tree(
    tree: &crate::analysis::alias::tree::AliasTree,
    place: &Place<'_>,
) -> PlaceKey {
    if let Some((root, fields)) = tree.resolve_aggregate_field(place.as_ref()) {
        return PlaceKey::from_origin(root, fields);
    }
    let fields = PlaceKey::from_mir_place(place).fields;
    let (root, root_fields) = resolve_via_tree(tree, place.local, &fields);
    PlaceKey::from_origin(root, root_fields)
}

fn raw_deref_origin(
    place: &Place<'_>,
    tree: &crate::analysis::alias::tree::AliasTree,
    local_decls: &LocalDecls<'_>,
) -> Option<PlaceKey> {
    let (pointer, _) = place
        .iter_projections()
        .find(|(_, projection)| matches!(projection, ProjectionElem::Deref))?;
    if pointer.projection.is_empty() && local_decls[pointer.local].ty.is_raw_ptr() {
        return Some(if tree.tag_of(place.local).is_some() {
            let (root, fields) = tree.resolve_local_to_root(place.local);
            PlaceKey::from_origin(root, fields)
        } else {
            PlaceKey::from_mir_place(place)
        });
    }
    let (root, fields) = tree.resolve_aggregate_field(pointer)?;
    Some(PlaceKey::from_origin(root, fields))
}

fn place_is_raw_access_to_any_origin(
    place: &Place<'_>,
    origins: &[PlaceKey],
    tree: &crate::analysis::alias::tree::AliasTree,
    local_decls: &LocalDecls<'_>,
) -> bool {
    raw_deref_origin(place, tree, local_decls)
        .is_some_and(|pointer| origins.iter().any(|origin| pointer.overlaps(origin)))
}

fn place_is_raw_access_to_origin(
    place: &Place<'_>,
    origin: &PlaceKey,
    tree: &crate::analysis::alias::tree::AliasTree,
    local_decls: &LocalDecls<'_>,
) -> bool {
    place_is_raw_access_to_any_origin(place, std::slice::from_ref(origin), tree, local_decls)
}

fn rvalue_reads_like_view(
    rvalue: &Rvalue<'_>,
    tcx: TyCtxt<'_>,
    caller: DefId,
    origins: &[PlaceKey],
    tree: &crate::analysis::alias::tree::AliasTree,
) -> bool {
    let Some(place) = mir_utils::rvalue_source_place(rvalue) else {
        return false;
    };
    let body = tcx.optimized_mir(caller);
    raw_deref_origin(place, tree, &body.local_decls).is_some_and(|pointer| {
        origins.iter().any(|origin| pointer.overlaps(origin))
            && is_origin_a_reference(tcx, caller, &pointer)
    })
}

struct SliceByteRange {
    root: (Local, Vec<usize>),
    start: i128,
    end: i128,
}

fn slice_parts<'a, 'tcx>(
    tcx: TyCtxt<'tcx>,
    body: &'a Body<'tcx>,
    block: BasicBlock,
) -> Option<(&'a Operand<'tcx>, &'a Operand<'tcx>)> {
    let TerminatorKind::Call { func, args, .. } = &body.basic_blocks[block].rapx_terminator().kind
    else {
        return None;
    };
    let callee = mir_utils::dep_callee_def_id(func)?;
    if !crate::def_ids::diagnostic_api::is_slice_from_raw_parts_mut(tcx, callee)
        && !tcx.is_diagnostic_item(rustc_span::Symbol::intern("slice_from_raw_parts"), callee)
    {
        return None;
    }
    let [pointer, length] = args.as_ref() else {
        return None;
    };
    Some((&pointer.node, &length.node))
}

impl SliceByteRange {
    fn from_parts<'tcx>(
        tcx: TyCtxt<'tcx>,
        caller: DefId,
        body: &Body<'tcx>,
        pointer: &Operand<'tcx>,
        length: &Operand<'tcx>,
        tree: &crate::analysis::alias::tree::AliasTree,
    ) -> Option<Self> {
        let place = operand_mir_place(pointer)?;
        let (root, start) = tree.resolve_pointer_address(place.as_ref())?;
        let pointee = mir_utils::pointee_ty(place.ty(body, tcx).ty)?;
        let item_size = i128::from(mir_utils::layout_of_ty(tcx, caller, pointee)?.size.bytes());
        let bytes = item_size.checked_mul(tree.constant_value(length)?)?;
        Some(Self {
            root,
            start,
            end: start.checked_add(bytes)?,
        })
    }

    fn overlaps_deref<'tcx>(
        &self,
        tcx: TyCtxt<'tcx>,
        caller: DefId,
        body: &Body<'tcx>,
        tree: &crate::analysis::alias::tree::AliasTree,
        place: &Place<'tcx>,
        include_base: bool,
    ) -> Option<bool> {
        let (pointer, ProjectionElem::Deref) = place.as_ref().last_projection()? else {
            return None;
        };
        self.overlaps(tree, pointer, include_base, || {
            let ty = place.ty(body, tcx).ty;
            Some(i128::from(
                mir_utils::layout_of_ty(tcx, caller, ty)?.size.bytes(),
            ))
        })
    }

    fn shares_root(
        &self,
        tree: &crate::analysis::alias::tree::AliasTree,
        pointer: rustc_middle::mir::PlaceRef<'_>,
    ) -> bool {
        tree.resolve_pointer_address(pointer)
            .is_some_and(|(root, _)| root == self.root)
    }

    fn overlaps(
        &self,
        tree: &crate::analysis::alias::tree::AliasTree,
        pointer: rustc_middle::mir::PlaceRef<'_>,
        include_base: bool,
        size: impl FnOnce() -> Option<i128>,
    ) -> Option<bool> {
        let (root, start) = tree.resolve_pointer_address(pointer)?;
        if root != self.root || (!include_base && self.start == 0 && start == 0) {
            return None;
        }
        let end = start.checked_add(size()?)?;
        Some(self.start < self.end && start < end && start < self.end && self.start < end)
    }
}

fn terminator_writes_origin<'tcx>(
    tcx: TyCtxt<'tcx>,
    caller: DefId,
    terminator: &TerminatorKind<'tcx>,
    origins: &[PlaceKey],
    tree: &crate::analysis::alias::tree::AliasTree,
    view_pointers: &HashSet<Local>,
) -> bool {
    let matches_origin = |place: &Place<'tcx>| {
        origins
            .iter()
            .any(|origin| resolve_mir_place_tree(tree, place).overlaps(origin))
    };
    call_write_conflict(tcx, caller, terminator, tree, |place, _| {
        (!(place.projection.is_empty() && view_pointers.contains(&place.local))
            && matches_origin(place))
        .then_some(SliceWriteOverlap::Confirmed)
    })
    .is_some()
}

fn call_write_conflict<'tcx>(
    tcx: TyCtxt<'tcx>,
    caller: DefId,
    terminator: &TerminatorKind<'tcx>,
    tree: &crate::analysis::alias::tree::AliasTree,
    classify: impl Fn(&Place<'tcx>, Option<i128>) -> Option<SliceWriteOverlap>,
) -> Option<SliceWriteOverlap> {
    let TerminatorKind::Call { func, args, .. } = terminator else {
        return None;
    };
    let body = tcx.optimized_mir(caller);
    let classify_arg = |index: usize, size| {
        let place = operand_mir_place(&args.get(index)?.node)?;
        if !place.ty(body, tcx).ty.is_raw_ptr() {
            return None;
        }
        classify(place, size)
    };
    if !(0..args.len()).any(|index| classify_arg(index, None).is_some()) {
        return None;
    }
    let callee = mir_utils::dep_callee_def_id(func);
    let may_write = crate::def_ids::is_ptr_write(tcx, callee)
        || callee.is_some_and(|id| crate::def_ids::is_ptr_write_bytes(tcx, id))
        || callee
            .and_then(|id| pointer_copy::direct_copy_flow(tcx, id))
            .is_some()
        || call_write::callsite_write_args(&VerifierCallSemantics::Dependencies, tcx, caller, func)
            .is_some_and(|written| {
                written
                    .into_iter()
                    .any(|index| classify_arg(index, None).is_some())
            });
    if !may_write {
        return None;
    }
    let known_count = |operand: &Operand<'tcx>| u128::try_from(tree.constant_value(operand)?).ok();
    call_write::nonempty_call_writes(tcx, caller, body, func, args, known_count)
        .into_iter()
        .filter_map(|(index, size)| classify_arg(index, Some(size)))
        .max()
}

fn view_call_source<'tcx>(
    tcx: TyCtxt<'tcx>,
    caller: DefId,
    body: &Body<'tcx>,
    terminator: &TerminatorKind<'tcx>,
    is_view: impl Fn(Local) -> bool,
) -> Option<Local> {
    let TerminatorKind::Call { func, args, .. } = terminator else {
        return None;
    };
    let local_arg = |arg: &Operand<'tcx>| operand_mir_place(arg).and_then(|place| place.as_local());
    if !args
        .iter()
        .any(|arg| local_arg(&arg.node).is_some_and(&is_view))
    {
        return None;
    }
    let callee = mir_utils::dep_callee_def_id(func)?;
    let index = pointer_result_source_arg(tcx, callee)?;
    let source = local_arg(&args.get(index)?.node)?;
    (is_view(source)
        && args.iter().enumerate().all(|(arg_index, arg)| {
            let ty = arg.node.ty(body, tcx);
            arg_index == index || ty.is_integral() || ty.is_bool()
        })
        && call_uses_only_argument_storage(tcx, caller, func, args, true))
    .then_some(source)
}

/// A sufficient, conservative reborrow witness. The pointer must be
/// derived through stable MIR definitions and the parent must remain
/// unused on every continuation. Later use after the child dies would
/// also be legal but requires a more precise lifetime proof.
pub(crate) fn inactive_parent_reborrow<'tcx>(
    tcx: TyCtxt<'tcx>,
    caller: DefId,
    block: BasicBlock,
    statement: Option<usize>,
    parent: Local,
    pointer: Local,
) -> bool {
    let body = tcx.optimized_mir(caller);
    let parents = HashSet::from([parent]);
    let reused = match statement {
        Some(index) if index >= body.basic_blocks[block].statements.len() => return false,
        Some(index) => hazard_used_after_statement(tcx, caller, block, index, &parents),
        None => hazard_used_after_block(tcx, caller, block, &parents),
    };
    !reused && view_derived_locals(tcx, caller, body, parent).contains(&pointer)
}

/// Track addresses derived from this view through stable MIR locals.
fn view_derived_locals<'tcx>(
    tcx: TyCtxt<'tcx>,
    caller: DefId,
    body: &Body<'tcx>,
    view: Local,
) -> HashSet<Local> {
    let bindings = mir_utils::LocalBindings::collect(body);
    let stable = |local: Local| bindings.is_stable(local, &[]);
    if !stable(view) {
        return HashSet::new();
    }

    let mut derived: HashSet<_> = [view].into_iter().collect();
    loop {
        let before = derived.len();
        for data in body.basic_blocks.iter() {
            for statement in &data.statements {
                let StatementKind::Assign(assign) = &statement.kind else {
                    continue;
                };
                let Some(dest) = assign.0.as_local().filter(|&local| stable(local)) else {
                    continue;
                };
                let source = match &assign.1 {
                    Rvalue::Use(operand, ..)
                    | Rvalue::Cast(rustc_middle::mir::CastKind::PtrToPtr, operand, _) => {
                        operand_mir_place(operand).and_then(|place| place.as_local())
                    }
                    Rvalue::Ref(_, _, place) | Rvalue::RawPtr(_, place)
                        if matches!(&place.projection[..], [ProjectionElem::Deref, rest @ ..]
                            if !rest.contains(&ProjectionElem::Deref)) =>
                    {
                        Some(place.local)
                    }
                    Rvalue::BinaryOp(rustc_middle::mir::BinOp::Offset, operands) => {
                        operand_mir_place(&operands.0).and_then(|place| place.as_local())
                    }
                    _ => None,
                };
                if source.is_some_and(|source| derived.contains(&source)) {
                    derived.insert(dest);
                }
            }
            let terminator = &data.rapx_terminator().kind;
            if let TerminatorKind::Call { destination, .. } = terminator
                && let Some(dest) = destination.as_local().filter(|&local| stable(local))
                && view_call_source(tcx, caller, body, terminator, |local| {
                    derived.contains(&local)
                })
                .is_some()
            {
                derived.insert(dest);
            }
        }
        if derived.len() == before {
            return derived;
        }
    }
}

fn terminator_uses_origin<'tcx>(
    terminator: &TerminatorKind<'tcx>,
    origin: &PlaceKey,
    tree: &crate::analysis::alias::tree::AliasTree,
) -> bool {
    let TerminatorKind::Call { args, .. } = terminator else {
        return false;
    };
    args.iter().any(|arg| {
        let Some(place) = operand_mir_place(&arg.node) else {
            return false;
        };
        resolve_mir_place_tree(tree, place).overlaps(origin)
    })
}

fn terminator_is_benign_origin_use<'tcx>(
    tcx: TyCtxt<'tcx>,
    terminator: &TerminatorKind<'tcx>,
) -> bool {
    let TerminatorKind::Call { func, .. } = terminator else {
        return true;
    };
    pointer_semantics::is_benign_origin_use(tcx, mir_utils::dep_callee_def_id(func))
}

fn terminator_invalidates_vec_owner<'tcx>(
    tcx: TyCtxt<'tcx>,
    caller: DefId,
    terminator: &TerminatorKind<'tcx>,
    owners: &[PlaceKey],
    tree: &crate::analysis::alias::tree::AliasTree,
) -> bool {
    let TerminatorKind::Call { func, args, .. } = terminator else {
        return false;
    };
    let writes =
        call_write::callsite_write_args(&VerifierCallSemantics::Dependencies, tcx, caller, func);
    args.iter().enumerate().any(|(index, arg)| {
        if !writes.as_ref().is_none_or(|writes| writes.contains(&index)) {
            return false;
        }
        let Some(place) = operand_mir_place(&arg.node) else {
            return false;
        };
        let ty = place.ty(tcx.optimized_mir(caller), tcx).ty;
        let TyKind::Ref(_, inner, rustc_middle::mir::Mutability::Mut) = ty.kind() else {
            return false;
        };
        if !inner
            .ty_adt_def()
            .is_some_and(|adt| type_ids::is_std_vec(adt.did()))
        {
            return false;
        }
        let arg = resolve_mir_place_tree(tree, place);
        owners
            .iter()
            .any(|owner| arg.overlaps(owner) || owner.overlaps(&arg))
    })
}

fn find_as_ptr_receivers(
    tcx: TyCtxt<'_>,
    caller: DefId,
    origins: &[PlaceKey],
    tree: &crate::analysis::alias::tree::AliasTree,
    check_alias_dest: bool,
) -> Vec<PlaceKey> {
    let body = tcx.optimized_mir(caller);
    let mut result = Vec::new();
    for block in body.basic_blocks.iter() {
        let terminator = &block.rapx_terminator();
        let TerminatorKind::Call {
            func,
            args,
            destination,
            ..
        } = &terminator.kind
        else {
            continue;
        };
        if !pointer_flow::return_traces_first_arg(tcx, mir_utils::dep_callee_def_id(func)) {
            continue;
        }
        let destination_key = PlaceKey {
            base: PlaceBaseKey::Local(destination.local.as_usize()),
            fields: Vec::new(),
        };
        let dest_overlaps = || {
            origins
                .iter()
                .any(|origin| destination_key.overlaps(origin))
                || (check_alias_dest
                    && tree.tag_of(destination.local).is_some_and(|_| {
                        let (root, fields) = tree.resolve_local_to_root(destination.local);
                        let alias = PlaceKey::from_origin(root, fields);
                        origins.iter().any(|o| alias.overlaps(o))
                    }))
        };
        if !dest_overlaps() {
            continue;
        }
        let Some(receiver) = args.first() else {
            continue;
        };
        let Some(place) = operand_mir_place(&receiver.node) else {
            continue;
        };
        let resolved = resolve_mir_place_tree(tree, place);
        if !result.contains(&resolved) {
            result.push(resolved);
        }
    }
    result
}

fn is_ptr_add_offset_eq(
    tcx: TyCtxt<'_>,
    caller: DefId,
    ptr_place: &PlaceKey,
    view_len: &PlaceKey,
) -> bool {
    let body = tcx.optimized_mir(caller);
    let tree = crate::analysis::alias::tree::AliasTree::build(tcx, caller);
    let view_len_root = view_len.local().map(|l| tree.resolve_local_to_root(l));
    for (_bb, data) in body.basic_blocks.iter_enumerated() {
        if let TerminatorKind::Call {
            func,
            args,
            destination,
            ..
        } = &data.rapx_terminator().kind
        {
            let ptr_key = PlaceKey::from_mir_place(destination);
            if ptr_key != *ptr_place {
                continue;
            }
            if mir_utils::dep_callee_def_id(func).and_then(|callee| {
                crate::analysis::dataflow::pointer_offset::pointer_offset_direction(tcx, callee)
            }) == Some(
                crate::analysis::dataflow::pointer_offset::PointerOffsetDirection::Forward,
            ) && args.len() >= 2
                && let Some(offset_place) = operand_place(&args[1].node)
            {
                let offset_root = offset_place.local().map(|l| tree.resolve_local_to_root(l));
                return offset_root == view_len_root;
            }
        }
    }
    false
}

fn is_ptr_from_ptr_add(tcx: TyCtxt<'_>, caller: DefId, ptr_place: &PlaceKey) -> bool {
    let body = tcx.optimized_mir(caller);
    for (_bb, data) in body.basic_blocks.iter_enumerated() {
        if let TerminatorKind::Call {
            func, destination, ..
        } = &data.rapx_terminator().kind
        {
            let ptr_key = PlaceKey::from_mir_place(destination);
            if ptr_key != *ptr_place {
                continue;
            }
            return mir_utils::dep_callee_def_id(func).and_then(|callee| {
                crate::analysis::dataflow::pointer_offset::pointer_offset_direction(tcx, callee)
            }) == Some(
                crate::analysis::dataflow::pointer_offset::PointerOffsetDirection::Forward,
            );
        }
    }
    false
}

// ── Ownership transfer observations ────────────────────────

pub(crate) fn ownership_transfer_observation(
    tcx: TyCtxt<'_>,
    caller: DefId,
    call_block: BasicBlock,
    destination: Option<Local>,
    origin_place: &PlaceKey,
) -> Option<(TransferEffect, String)> {
    let body = tcx.optimized_mir(caller);
    let reachable = blocks_reachable_after_call(tcx, caller, call_block);

    let origins = places_holding_transferred_pointer(tcx, caller, call_block, origin_place);

    if let Some(reason) = pre_existing_view_on_origin(tcx, caller, call_block, &reachable, &origins)
    {
        return Some((TransferEffect::PreExistingView, reason));
    }

    let start = match &body.basic_blocks[call_block].rapx_terminator().kind {
        TerminatorKind::Call {
            target: Some(target),
            ..
        } => *target,
        _ => return None,
    };

    let mut entry_states: HashMap<(BasicBlock, Vec<usize>), Vec<PlaceKey>> = HashMap::new();
    let mut worklist = vec![(
        start,
        origins,
        destination.into_iter().collect::<HashSet<_>>(),
    )];

    while let Some((block_index, incoming, mut owners)) = worklist.pop() {
        let mut owner_key: Vec<_> = owners.iter().map(|local| local.as_usize()).collect();
        owner_key.sort_unstable();
        let state_key = (block_index, owner_key);
        let mut live_origins = match entry_states.get_mut(&state_key) {
            Some(known) => {
                let mut changed = false;
                for origin in &incoming {
                    if !known.contains(origin) {
                        known.push(origin.clone());
                        changed = true;
                    }
                }
                if !changed {
                    continue;
                }
                known.clone()
            }
            None => {
                entry_states.insert(state_key, incoming.clone());
                incoming
            }
        };

        let block = &body.basic_blocks[block_index];
        for statement in &block.statements {
            match &statement.kind {
                StatementKind::Assign(assign) => {
                    let (target, rvalue) = assign.as_ref();
                    let transfers_owner = match rvalue {
                        Rvalue::Use(Operand::Move(source) | Operand::Copy(source), ..)
                            if source.projection.is_empty() && owners.contains(&source.local) =>
                        {
                            true
                        }
                        _ => false,
                    };
                    if target.projection.is_empty() {
                        owners.remove(&target.local);
                        if transfers_owner {
                            owners.insert(target.local);
                        }
                    }
                    if let Rvalue::Use(Operand::Move(source), ..) = rvalue {
                        owners.remove(&source.local);
                    }
                    let target_key = PlaceKey::from_mir_place(target);
                    let is_deref_to_pointee = target_key.fields.is_empty()
                        && target
                            .projection
                            .iter()
                            .any(|p| matches!(p, ProjectionElem::Deref));
                    if !is_deref_to_pointee {
                        live_origins.retain(|origin| !place_key_is_prefix_of(&target_key, origin));
                    }
                    if place_is_raw_access_to_live_origin(target, &live_origins)
                        || rvalue_any_place_matching(rvalue, &mut |place| {
                            place_is_raw_access_to_live_origin(place, &live_origins)
                        })
                    {
                        return Some((
                            TransferEffect::RawAccess,
                            "raw pointer reused after ownership was transferred to an owning value"
                                .into(),
                        ));
                    }
                    let copies_origin = rvalue_copies_live_origin_value(rvalue, &live_origins);
                    kill_strongly_updated_origins(&body.local_decls, target, &mut live_origins);
                    if copies_origin
                        && !target
                            .projection
                            .iter()
                            .any(|projection| matches!(projection, ProjectionElem::Deref))
                    {
                        let target_key = PlaceKey::from_mir_place(target);
                        if !live_origins.contains(&target_key) {
                            live_origins.push(target_key);
                        }
                    }
                }
                StatementKind::StorageDead(local) => {
                    owners.remove(local);
                    live_origins
                        .retain(|origin| origin.base != PlaceBaseKey::Local(local.as_usize()));
                }
                _ => {}
            }
        }

        let terminator = &block.rapx_terminator();
        if terminator_uses_live_origin(&terminator.kind, &live_origins) {
            return Some((
                TransferEffect::PassedToCall,
                "raw pointer passed to another call after ownership was transferred".into(),
            ));
        }
        if let TerminatorKind::Call {
            func,
            args,
            destination: call_destination,
            ..
        } = &terminator.kind
        {
            let callee = mir_utils::dep_callee_def_id(func);
            // Moving the owner only releases this hazard if the callee returns
            // its allocation as a raw pointer without dropping it.
            let escaped = args.iter().enumerate().any(|(index, arg)| {
                let Operand::Move(place) = &arg.node else {
                    return false;
                };
                place.projection.is_empty()
                    && owners.contains(&place.local)
                    && callee.is_some_and(|did| {
                        pointer_semantics::returns_undropped_arg(tcx, did, index)
                    })
            });
            for arg in args {
                if let Operand::Move(place) = &arg.node {
                    owners.remove(&place.local);
                }
            }
            if escaped {
                live_origins.clear();
            }
            owners.remove(&call_destination.local);
            kill_strongly_updated_origins(&body.local_decls, call_destination, &mut live_origins);
        }
        if live_origins.is_empty() {
            continue;
        }
        for successor in terminator.successors() {
            worklist.push((successor, live_origins.clone(), owners.clone()));
        }
    }

    None
}

fn places_holding_transferred_pointer(
    tcx: TyCtxt<'_>,
    caller: DefId,
    call_block: BasicBlock,
    origin_place: &PlaceKey,
) -> Vec<PlaceKey> {
    let body = tcx.optimized_mir(caller);
    let mut holders = vec![origin_place.clone()];
    let mut killed: HashSet<Local> = HashSet::new();
    let mut block_index = call_block;

    loop {
        let block = &body.basic_blocks[block_index];
        for statement in block.statements.iter().rev() {
            let StatementKind::Assign(assign) = &statement.kind else {
                continue;
            };
            let (target, rvalue) = assign.as_ref();
            if target
                .projection
                .iter()
                .any(|projection| matches!(projection, ProjectionElem::Deref))
            {
                continue;
            }
            let target_key = PlaceKey::from_mir_place(target);
            let target_defines_holder =
                !killed.contains(&target.local) && holders.iter().any(|h| target_key.overlaps(h));

            let source_place = mir_utils::rvalue_source_place(rvalue);

            if target_defines_holder {
                if let Some(source) = source_place
                    && !killed.contains(&source.local)
                {
                    let source_key = PlaceKey::from_mir_place(source);
                    for holder in holders.clone() {
                        if let Some(spliced) =
                            splice_holder_fields(&target_key, &holder, &source_key)
                            && !holders.contains(&spliced)
                        {
                            holders.push(spliced);
                        }
                    }
                }
            } else if let Some(source) = source_place
                && !killed.contains(&target.local)
                && !source
                    .projection
                    .iter()
                    .any(|projection| matches!(projection, ProjectionElem::Deref))
            {
                let source_key = PlaceKey::from_mir_place(source);
                if holders.iter().any(|h| source_key.overlaps(h)) && !holders.contains(&target_key)
                {
                    holders.push(target_key.clone());
                }
            }
            killed.insert(target.local);
        }

        let predecessors = &body.basic_blocks.predecessors()[block_index];
        if predecessors.len() != 1 {
            break;
        }
        block_index = predecessors[0];
        let terminator = &body.basic_blocks[block_index].rapx_terminator();
        if let TerminatorKind::Call {
            func,
            args,
            destination: call_destination,
            ..
        } = &terminator.kind
        {
            let destination_key = PlaceKey::from_mir_place(call_destination);
            if !killed.contains(&call_destination.local)
                && holders.iter().any(|h| destination_key.overlaps(h))
                && pointer_flow::return_traces_first_arg(tcx, mir_utils::dep_callee_def_id(func))
                && let Some(arg) = args.first()
                && let Operand::Copy(place) | Operand::Move(place) = &arg.node
                && !killed.contains(&place.local)
            {
                let key = PlaceKey::from_mir_place(place);
                if !holders.contains(&key) {
                    holders.push(key);
                }
            }
            killed.insert(call_destination.local);
        }
    }

    holders
}

fn splice_holder_fields(
    target: &PlaceKey,
    holder: &PlaceKey,
    source: &PlaceKey,
) -> Option<PlaceKey> {
    if !place_key_is_prefix_of(target, holder) {
        return None;
    }
    let mut fields = source.fields.clone();
    fields.extend_from_slice(&holder.fields[target.fields.len()..]);
    Some(PlaceKey {
        base: source.base.clone(),
        fields,
    })
}

fn kill_strongly_updated_origins(
    local_decls: &LocalDecls<'_>,
    target: &Place<'_>,
    live_origins: &mut Vec<PlaceKey>,
) {
    let deref_count = target
        .projection
        .iter()
        .filter(|p| matches!(p, ProjectionElem::Deref))
        .count();
    if deref_count == 0 {
        let target_key = PlaceKey::from_mir_place(target);
        live_origins.retain(|origin| !place_key_is_prefix_of(&target_key, origin));
        return;
    }
    if deref_count == 1 && matches!(target.projection[0], ProjectionElem::Deref) {
        let ty = local_decls[target.local].ty;
        if matches!(ty.kind(), ty::Ref(_, _, ty::Mutability::Mut)) {
            let target_key = PlaceKey::from_mir_place(target);
            live_origins.retain(|origin| !place_key_is_prefix_of(&target_key, origin));
        }
    }
}

fn place_key_is_prefix_of(prefix: &PlaceKey, place: &PlaceKey) -> bool {
    prefix.base == place.base
        && prefix.fields.len() <= place.fields.len()
        && place.fields[..prefix.fields.len()] == prefix.fields[..]
}

fn place_is_raw_access_to_live_origin(place: &Place<'_>, live_origins: &[PlaceKey]) -> bool {
    if !place
        .projection
        .iter()
        .any(|projection| matches!(projection, ProjectionElem::Deref))
    {
        return false;
    }
    let key = PlaceKey::from_mir_place(place);
    live_origins.iter().any(|origin| key.overlaps(origin))
}

fn rvalue_copies_live_origin_value(rvalue: &Rvalue<'_>, live_origins: &[PlaceKey]) -> bool {
    let Some(place) = mir_utils::rvalue_source_place(rvalue) else {
        return false;
    };
    if place
        .projection
        .iter()
        .any(|projection| matches!(projection, ProjectionElem::Deref))
    {
        return false;
    }
    let key = PlaceKey::from_mir_place(place);
    live_origins.iter().any(|origin| key.overlaps(origin))
}

fn terminator_uses_live_origin(kind: &TerminatorKind<'_>, live_origins: &[PlaceKey]) -> bool {
    let TerminatorKind::Call { args, .. } = kind else {
        return false;
    };
    args.iter().any(|arg| {
        let Some(place) = operand_mir_place(&arg.node) else {
            return false;
        };
        let key = PlaceKey::from_mir_place(place);
        live_origins.iter().any(|origin| key.overlaps(origin))
    })
}

fn pre_existing_view_on_origin(
    tcx: TyCtxt<'_>,
    caller: DefId,
    call_block: BasicBlock,
    reachable_after: &HashSet<BasicBlock>,
    origin_holders: &[PlaceKey],
) -> Option<String> {
    let body = tcx.optimized_mir(caller);
    let tree = crate::analysis::alias::tree::AliasTree::build(tcx, caller);

    let holder_origins: Vec<(usize, Vec<usize>)> = origin_holders
        .iter()
        .flat_map(|h| {
            if let PlaceBaseKey::Local(l) = h.base {
                let resolved = resolve_via_tree(&tree, Local::from_usize(l), &h.fields);
                if resolved.0 == 1 && !resolved.1.is_empty() {
                    Some(resolved)
                } else {
                    None
                }
            } else {
                None
            }
        })
        .collect();

    for (bb, data) in body.basic_blocks.iter_enumerated() {
        if reachable_after.contains(&bb) || bb == call_block {
            continue;
        }
        let terminator = &data.rapx_terminator();
        if let TerminatorKind::Call { func, args, .. } = &terminator.kind {
            let callee_name = mir_utils::call_name(tcx, func);
            if mir_utils::dep_callee_def_id(func)
                .and_then(|callee| pointer_flow::nonnull_ref_return(tcx, callee))
                .is_some()
                && let Some(arg) = args.first()
                && let Some(place) = operand_mir_place(&arg.node)
            {
                let arg_resolved =
                    resolve_via_tree(&tree, place.local, &PlaceKey::from_mir_place(place).fields);
                if arg_resolved.0 == 1
                    && !arg_resolved.1.is_empty()
                    && holder_origins
                        .iter()
                        .any(|(h, hf)| *h == arg_resolved.0 && *hf == arg_resolved.1)
                {
                    return Some(format!(
                        "pre-existing view from {} aliases the ownership-transferred pointer",
                        callee_name,
                    ));
                }
            }
        }

        for statement in &data.statements {
            let StatementKind::Assign(assign) = &statement.kind else {
                continue;
            };
            let (_target, rvalue) = assign.as_ref();
            let src_place: Option<&Place<'_>> = match rvalue {
                Rvalue::Ref(_, _, place) => Some(place),
                Rvalue::Cast(
                    rustc_middle::mir::CastKind::PtrToPtr,
                    Operand::Copy(place) | Operand::Move(place),
                    _,
                ) => Some(place),
                _ => None,
            };
            let Some(place) = src_place else {
                continue;
            };
            if !place
                .projection
                .iter()
                .any(|p| matches!(p, ProjectionElem::Deref))
            {
                continue;
            }
            let resolved =
                resolve_via_tree(&tree, place.local, &PlaceKey::from_mir_place(place).fields);
            if resolved.0 == 1
                && !resolved.1.is_empty()
                && holder_origins
                    .iter()
                    .any(|(h, hf)| *h == resolved.0 && *hf == resolved.1)
            {
                return Some(
                    "pre-existing &*raw_ptr view aliases the ownership-transferred pointer".into(),
                );
            }
        }
    }
    None
}

/// Resolve `(local, fields)` through the alias tree: a place that already names
/// a field path resolves to itself; a whole-local place resolves to its ultimate
/// `(root, fields)` origin.
fn resolve_via_tree(
    tree: &crate::analysis::alias::tree::AliasTree,
    local: Local,
    fields: &[usize],
) -> (usize, Vec<usize>) {
    if !fields.is_empty() {
        return (local.as_usize(), fields.to_vec());
    }
    tree.resolve_local_to_root(local)
}

// ── Cross-crate callsite analysis ────────────────────────────────

pub(crate) fn private_fn_callsite_delegation(
    tcx: TyCtxt<'_>,
    caller: DefId,
    origin: &PlaceKey,
    kind: HazardKind,
) -> Option<String> {
    let param_index = param_index_of_origin(tcx, caller, origin)?;
    if is_externally_reachable(tcx, caller) {
        return None;
    }
    for site in local_callsites(tcx, caller) {
        let mut origins = callsite_arg_origins(tcx, site.caller, &site.args, param_index);
        if origins.is_empty() {
            continue;
        }
        let tree = crate::analysis::alias::tree::AliasTree::build(tcx, site.caller);
        let extra = find_as_ptr_receivers(tcx, site.caller, &origins, &tree, false);
        for place in extra {
            if !origins.contains(&place) {
                origins.push(place);
            }
        }
        if let Some(reason) = local_hazard_violation_with(
            tcx,
            site.caller,
            site.block,
            site.destination,
            &origins,
            kind,
            true,
            None,
        ) {
            return Some(format!(
                "call site `{}` conflicts with the returned view: {reason}",
                tcx.def_path_str(site.caller)
            ));
        }
    }
    None
}

fn local_callsites(tcx: TyCtxt<'_>, callee: DefId) -> Vec<LocalCallsite<'_>> {
    let mut sites = Vec::new();
    for def_id in tcx.mir_keys(()) {
        let def_id = def_id.to_def_id();
        if def_id == callee {
            continue;
        }
        if !matches!(tcx.def_kind(def_id), DefKind::Fn | DefKind::AssocFn) {
            continue;
        }
        if !tcx.is_mir_available(def_id) {
            continue;
        }
        let body = tcx.optimized_mir(def_id);
        for (block, data) in body.basic_blocks.iter_enumerated() {
            let terminator = &data.rapx_terminator();
            let TerminatorKind::Call {
                func,
                args,
                destination,
                ..
            } = &terminator.kind
            else {
                continue;
            };
            let Some(target) = mir_utils::dep_callee_def_id(func) else {
                continue;
            };
            if target != callee {
                continue;
            }
            sites.push(LocalCallsite {
                caller: def_id,
                block,
                args: args.iter().map(|arg| arg.node.clone()).collect(),
                destination: Some(destination.local),
            });
        }
    }
    sites
}

fn callsite_arg_origins(
    tcx: TyCtxt<'_>,
    caller: DefId,
    args: &[Operand<'_>],
    param_index: usize,
) -> Vec<PlaceKey> {
    let Some(arg) = args.get(param_index) else {
        return Vec::new();
    };
    let Some(place) = (match arg {
        Operand::Copy(place) | Operand::Move(place) => Some(PlaceKey::from_mir_place(place)),
        _ => None,
    }) else {
        return Vec::new();
    };
    let tree = crate::analysis::alias::tree::AliasTree::build(tcx, caller);
    let mut origins = vec![place.clone()];
    if let Some(local) = place.local()
        && tree.tag_of(local).is_some()
    {
        let (root, fields) = tree.resolve_local_to_root(local);
        let alias = PlaceKey::from_origin(root, fields);
        if !origins.contains(&alias) {
            origins.push(alias);
        }
    }
    origins
}
