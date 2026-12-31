//! Check local uses and caller obligations for reference views.

use super::access::{
    SliceByteRange, place_is_raw_access_to_any_origin, slice_parts, terminator_writes_origin,
    view_call_source,
};
use super::slice::is_raw_slice_call;
use crate::analysis::dataflow::alias_tree::AliasTree;
use crate::analysis::dataflow::call_summary::{VerifierCallSemantics, pointer_semantics};
use crate::analysis::dataflow::liveness::{statement_uses_any_local, terminator_uses_any_local};
use crate::analysis::dataflow::origin::resolve_mir_place_tree;
use crate::analysis::dataflow::pointer_effect::{HazardKind, raw_pointer_view_from_mir};
use crate::analysis::dataflow::{call_write, pointer_flow};
use crate::compat::MirTerminatorExt as _;
use crate::def_ids::type_ids;
use crate::util::def_use::{PlaceBaseKey, PlaceKey};
use crate::util::fn_info::is_externally_reachable;
use crate::util::mir_utils;
use crate::util::mir_utils::{
    blocks_reachable_after_call, operand_mir_place, operand_place, rvalue_any_place_matching,
};
use rustc_hir::def::DefKind;
use rustc_hir::def_id::DefId;
use rustc_middle::mir::{
    BasicBlock, Body, Local, Operand, Place, ProjectionElem, Rvalue, StatementKind, TerminatorKind,
};
use rustc_middle::ty;
use rustc_middle::ty::{TyCtxt, TyKind};
use std::collections::HashSet;

#[derive(Clone, Debug)]
struct LocalCallsite<'tcx> {
    pub caller: DefId,
    pub block: BasicBlock,
    pub args: Vec<Operand<'tcx>>,
    pub destination: Option<Local>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) enum HazardCheck {
    Safe(String),
    Violation(String),
    Inconclusive,
}

// ── Origin-based parameter safety ────────────────────────────────

pub(super) fn alias_proved_for_param_local(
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

/// Return the 0-based argument index for `origin` when it is a direct, whole
/// raw-pointer parameter (no field projections, no local-copy tracing).
///
/// Unlike [`crate::analysis::dataflow::origin::resolve_param_origin`], this returns a 0-based index into the call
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

// ── Local hazard scanning ────────────────────────────────────────

pub(super) fn local_hazard_violation(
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
    let tree = AliasTree::build(tcx, caller);
    let slice_range = slice_parts(tcx, body, call_block).and_then(|(pointer, length)| {
        SliceByteRange::from_parts(tcx, caller, body, pointer, length, &tree)
    });
    let mut origins = origins.to_vec();
    expand_origin_aliases(&tree, &mut origins);
    let mut hazard_locals: HashSet<Local> = destination.into_iter().collect();
    expand_hazard_alias_locals(tcx, body, body.basic_blocks.iter(), &mut hazard_locals);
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

    for (block_index, block) in rustc_middle::mir::traversal::reverse_postorder(body) {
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
                        // Taking a reference forms another view. Its own
                        // checkpoint compares the two ranges for overlap.
                        && !matches!(rvalue, Rvalue::Ref(..) | Rvalue::RawPtr(..))
                        && !mir_utils::rvalue_source_place(rvalue).is_some_and(|place|
                            hazard_locals.contains(&place.local) || view_pointers.contains(&place.local))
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

fn expand_origin_aliases(tree: &AliasTree, origins: &mut Vec<PlaceKey>) {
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
    tcx: TyCtxt<'tcx>,
    body: &Body<'tcx>,
    blocks: impl Iterator<Item = &'a rustc_middle::mir::BasicBlockData<'tcx>> + Clone,
    hazard_locals: &mut HashSet<Local>,
) {
    let mut changed = true;
    while changed {
        changed = false;
        for block in blocks.clone() {
            // Follow extraction of an optional reference through a call
            // as well as direct MIR downcasts.
            if let TerminatorKind::Call {
                args, destination, ..
            } = &block.rapx_terminator().kind
                && let Some(dest) = destination.as_local()
                && body.local_decls[dest].ty.is_ref()
                && args.iter().any(|arg| {
                    let Some(src) = arg.node.place().and_then(|place| place.as_local()) else {
                        return false;
                    };
                    hazard_locals.contains(&src)
                        && matches!(body.local_decls[src].ty.kind(), TyKind::Adt(adt, params)
                            if crate::def_ids::diagnostic_api::is_option(tcx, adt.did())
                                && params.type_at(0) == body.local_decls[dest].ty)
                })
            {
                changed |= hazard_locals.insert(dest);
            }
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
        _ => {
            source.projection.is_empty()
                || matches!(
                    source.projection.as_slice(),
                    [ProjectionElem::Downcast(..), ProjectionElem::Field(..)]
                )
        }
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

fn is_ptr_add_offset_eq(
    tcx: TyCtxt<'_>,
    caller: DefId,
    ptr_place: &PlaceKey,
    view_len: &PlaceKey,
) -> bool {
    let body = tcx.optimized_mir(caller);
    let tree = AliasTree::build(tcx, caller);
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
        let mut origins = callsite_arg_origins(tcx, site.caller, &site.args, param_index);
        if origins.is_empty() {
            continue;
        }
        let tree = AliasTree::build(tcx, site.caller);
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
    let tree = AliasTree::build(tcx, caller);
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
