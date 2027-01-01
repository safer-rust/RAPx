//! Check local uses and caller obligations for reference views.

use super::access::{
    SliceByteRange, place_is_raw_access_to_any_origin, slice_parts, terminator_writes_origin,
};
use super::slice::is_raw_slice_call;
use crate::analysis::dataflow::alias_tree::AliasTree;
use crate::analysis::dataflow::call_summary::{VerifierCallSemantics, pointer_semantics};
use crate::analysis::dataflow::origin::resolve_mir_place_tree;
use crate::analysis::dataflow::pointer_effect::{HazardKind, raw_pointer_view_from_mir};
use crate::analysis::dataflow::{call_write, pointer_flow};
use crate::analysis::dataflow::{
    liveness::used_after,
    origin::expand_origin_aliases,
    pointer_view::{transfer, view_derived_locals, view_entries},
};
use crate::compat::MirTerminatorExt as _;
use crate::def_ids::type_ids;
use crate::util::def_use::{PlaceBaseKey, PlaceKey};
use crate::util::fn_info::is_externally_reachable;
use crate::util::mir_utils;
use crate::util::mir_utils::{
    blocks_reachable_after_call, operand_mir_place, operand_place, rvalue_any_place_matching,
};
use crate::vm::query_context::QueryContext;
use rustc_hir::def::DefKind;
use rustc_hir::def_id::DefId;
use rustc_middle::mir::{BasicBlock, Local, Operand, Place, Rvalue, StatementKind, TerminatorKind};
use rustc_middle::ty::{TyCtxt, TyKind};
use std::collections::HashSet;

#[derive(Clone, Debug)]
struct LocalCallsite<'tcx> {
    pub caller: DefId,
    pub block: BasicBlock,
    pub args: Vec<Operand<'tcx>>,
    pub destination: Local,
}

/// Return the 0-based argument index for `origin` when it is a direct, whole
/// raw-pointer parameter (no field projections, no local-copy tracing).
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

// ── Local hazard scanning ────────────────────────────────────────

pub(super) struct ViewSite {
    caller: DefId,
    call_block: BasicBlock,
    view: Local,
    kind: HazardKind,
    strict_call_escape: bool,
    has_view_length: bool,
}

impl ViewSite {
    pub(super) fn from_query(
        query: &QueryContext<'_>,
        kind: HazardKind,
        length: Option<&Operand<'_>>,
    ) -> Option<Self> {
        Some(Self {
            caller: query.caller,
            call_block: query.block,
            view: query.destination?,
            kind,
            strict_call_escape: false,
            has_view_length: length.and_then(operand_mir_place).is_some(),
        })
    }
}

pub(super) fn local_hazard_violation<'tcx>(
    tcx: TyCtxt<'tcx>,
    site: ViewSite,
    origins: &[PlaceKey],
    tree: &AliasTree,
) -> Option<String> {
    let ViewSite {
        caller,
        call_block,
        view,
        kind,
        strict_call_escape,
        has_view_length,
    } = site;
    let body = tcx.optimized_mir(caller);
    let slice_range = slice_parts(tcx, body, call_block).and_then(|(pointer, length)| {
        SliceByteRange::from_parts(tcx, caller, body, pointer, length, tree)
    });
    let mut origins = origins.to_vec();
    expand_origin_aliases(tree, &mut origins);
    let mut entries = view_entries(tcx, body, call_block, view, |term| {
        if has_view_length
            && let TerminatorKind::Call { func, args, .. } = term
            && let Some((_, index)) =
                mir_utils::dep_callee_def_id(func).and_then(|id| raw_pointer_view_from_mir(tcx, id))
            && let Some(ptr) = args.get(index).and_then(|arg| operand_place(&arg.node))
        {
            is_ptr_from_ptr_add(tcx, caller, &ptr)
        } else {
            false
        }
    });
    origins.retain(|origin| origin.local() != Some(view));
    let check_writes = !is_raw_slice_call(tcx, body, call_block);
    let raw_read_matches = |place: &Place<'tcx>| {
        slice_range
            .as_ref()
            .and_then(|range| range.overlaps_deref(tcx, caller, body, tree, place, false))
            .unwrap_or_else(|| {
                place_is_raw_access_to_any_origin(place, &origins, tree, &body.local_decls)
            })
    };
    let vec_owners = find_as_ptr_receivers(tcx, caller, &origins, tree, true);
    let reachable = blocks_reachable_after_call(tcx, caller, call_block);
    let view_pointers =
        if check_writes && kind == HazardKind::UniqueView && !reachable.contains(&call_block) {
            view_derived_locals(tcx, caller, body, view)
        } else {
            HashSet::new()
        };

    for (block_index, block) in rustc_middle::mir::traversal::reverse_postorder(body) {
        if !reachable.contains(&block_index) {
            continue;
        }
        let mut hazard_locals = std::mem::take(&mut entries[block_index.as_usize()]);
        if hazard_locals.is_empty() {
            continue;
        }
        for (stmt_index, statement) in block.statements.iter().enumerate() {
            transfer(body, &statement.kind, &mut hazard_locals);
            match &statement.kind {
                StatementKind::Assign(assign) => {
                    let (target, rvalue) = assign.as_ref();
                    if !hazard_locals.is_empty()
                        && !hazard_locals.contains(&target.local)
                        && check_writes
                        && place_is_raw_access_to_any_origin(
                            target,
                            &origins,
                            tree,
                            &body.local_decls,
                        )
                        && used_after(body, block_index, Some(stmt_index), &hazard_locals)
                    {
                        return Some(format!(
                            "raw write through original pointer after {:?} view creation",
                            kind
                        ));
                    }
                    if !hazard_locals.is_empty()
                        && !hazard_locals.contains(&target.local)
                        && kind == HazardKind::UniqueView
                        // Taking a reference forms another view. Its own
                        // checkpoint compares the two ranges for overlap.
                        && !matches!(rvalue, Rvalue::Ref(..) | Rvalue::RawPtr(..))
                        && !mir_utils::rvalue_source_place(rvalue).is_some_and(|place|
                            hazard_locals.contains(&place.local) || view_pointers.contains(&place.local))
                        && rvalue_any_place_matching(rvalue, &mut |place| raw_read_matches(place))
                        && used_after(
                            body, block_index, Some(stmt_index),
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
                    tree,
                    &view_pointers,
                )
                && used_after(body, block_index, None, &hazard_locals)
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
                    tree,
                )
                && used_after(body, block_index, None, &hazard_locals)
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
                    .any(|origin| terminator_uses_origin(&terminator.kind, origin, tree))
                && used_after(body, block_index, None, &hazard_locals)
            {
                return Some(format!(
                    "raw pointer escapes to another call while the {:?} view is live",
                    kind
                ));
            }
        }
    }

    None
}

/// A sufficient, conservative reborrow witness. The pointer must be
/// derived through stable MIR definitions and the parent must remain
/// unused on every continuation. Later use after the child dies would
/// also be legal but requires a more precise lifetime proof.
pub(super) fn inactive_parent_reborrow<'tcx>(
    tcx: TyCtxt<'tcx>,
    caller: DefId,
    block: BasicBlock,
    statement: Option<usize>,
    parent: Local,
    pointer: Local,
) -> bool {
    let body = tcx.optimized_mir(caller);
    let parents = HashSet::from([parent]);
    !used_after(body, block, statement, &parents)
        && view_derived_locals(tcx, caller, body, parent).contains(&pointer)
}

fn terminator_uses_origin<'tcx>(
    terminator: &TerminatorKind<'tcx>,
    origin: &PlaceKey,
    tree: &AliasTree,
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
    tree: &AliasTree,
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
    tree: &AliasTree,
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

// ── Cross-crate callsite analysis ────────────────────────────────

pub(super) fn private_fn_callsite_delegation(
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
        let tree = AliasTree::build(tcx, site.caller);
        let mut origins = callsite_arg_origins(&tree, &site.args, param_index);
        if origins.is_empty() {
            continue;
        }
        let extra = find_as_ptr_receivers(tcx, site.caller, &origins, &tree, false);
        for place in extra {
            if !origins.contains(&place) {
                origins.push(place);
            }
        }
        let view = ViewSite {
            caller: site.caller,
            call_block: site.block,
            view: site.destination,
            kind,
            strict_call_escape: true,
            has_view_length: false,
        };
        if let Some(reason) = local_hazard_violation(tcx, view, &origins, &tree) {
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
                destination: destination.local,
            });
        }
    }
    sites
}

fn callsite_arg_origins(
    tree: &AliasTree,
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
