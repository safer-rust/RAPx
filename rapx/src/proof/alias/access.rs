//! Classify raw accesses and compare them with borrowed byte ranges.

use crate::analysis::dataflow::alias_tree::AliasTree;
use crate::analysis::dataflow::call_summary::VerifierCallSemantics;
use crate::analysis::dataflow::mir_effects::call_uses_only_argument_storage;
use crate::analysis::dataflow::origin::resolve_mir_place_tree;
use crate::analysis::dataflow::pointer_effect::pointer_result_source_arg;
use crate::analysis::dataflow::{call_write, pointer_copy};
use crate::compat::MirTerminatorExt as _;
use crate::util::def_use::PlaceKey;
use crate::util::mir_utils;
use crate::util::mir_utils::operand_mir_place;
use rustc_hir::def_id::DefId;
use rustc_middle::mir::{
    BasicBlock, Body, Local, LocalDecls, Operand, Place, ProjectionElem, TerminatorKind,
};
use rustc_middle::ty::TyCtxt;
use std::collections::HashSet;

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub(crate) enum SliceWriteOverlap {
    Unresolved,
    NonEmptySlice,
    Confirmed,
}

pub(super) fn raw_deref_origin(
    place: &Place<'_>,
    tree: &AliasTree,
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

pub(super) fn place_is_raw_access_to_any_origin(
    place: &Place<'_>,
    origins: &[PlaceKey],
    tree: &AliasTree,
    local_decls: &LocalDecls<'_>,
) -> bool {
    raw_deref_origin(place, tree, local_decls)
        .is_some_and(|pointer| origins.iter().any(|origin| pointer.overlaps(origin)))
}

pub(super) fn place_is_raw_access_to_origin(
    place: &Place<'_>,
    origin: &PlaceKey,
    tree: &AliasTree,
    local_decls: &LocalDecls<'_>,
) -> bool {
    place_is_raw_access_to_any_origin(place, std::slice::from_ref(origin), tree, local_decls)
}

pub(super) struct SliceByteRange {
    root: (Local, Vec<usize>),
    start: i128,
    end: i128,
}

pub(super) fn slice_parts<'a, 'tcx>(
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
    pub(super) fn is_empty(&self) -> bool {
        self.start >= self.end
    }

    pub(super) fn from_parts<'tcx>(
        tcx: TyCtxt<'tcx>,
        caller: DefId,
        body: &Body<'tcx>,
        pointer: &Operand<'tcx>,
        length: &Operand<'tcx>,
        tree: &AliasTree,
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

    pub(super) fn overlaps_deref<'tcx>(
        &self,
        tcx: TyCtxt<'tcx>,
        caller: DefId,
        body: &Body<'tcx>,
        tree: &AliasTree,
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

    pub(super) fn shares_root(
        &self,
        tree: &AliasTree,
        pointer: rustc_middle::mir::PlaceRef<'_>,
    ) -> bool {
        tree.resolve_pointer_address(pointer)
            .is_some_and(|(root, _)| root == self.root)
    }

    pub(super) fn overlaps(
        &self,
        tree: &AliasTree,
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

pub(super) fn terminator_writes_origin<'tcx>(
    tcx: TyCtxt<'tcx>,
    caller: DefId,
    terminator: &TerminatorKind<'tcx>,
    origins: &[PlaceKey],
    tree: &AliasTree,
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

pub(super) fn call_write_conflict<'tcx>(
    tcx: TyCtxt<'tcx>,
    caller: DefId,
    terminator: &TerminatorKind<'tcx>,
    tree: &AliasTree,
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

pub(super) fn view_call_source<'tcx>(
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
