//! Classify raw accesses and compare them with borrowed byte ranges.

use crate::analysis::dataflow::alias_tree::AliasTree;
use crate::analysis::dataflow::call_summary::VerifierCallSemantics;
use crate::analysis::dataflow::origin::resolve_mir_place_tree;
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
pub(crate) enum AccessOverlap {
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

/// Allocation-relative range with either a measured or symbolic byte count.
pub(super) struct ByteRange<N> {
    root: (Local, Vec<usize>),
    start: i128,
    pub(super) bytes: N,
}

impl<N> ByteRange<N> {
    pub(super) fn new(tree: &AliasTree, pointer: &Operand<'_>, bytes: N) -> Option<Self> {
        let (root, start) = tree.resolve_pointer_address(operand_mir_place(pointer)?.as_ref())?;
        Some(Self { root, start, bytes })
    }

    pub(super) fn relative_offset(
        &self,
        tree: &AliasTree,
        pointer: rustc_middle::mir::PlaceRef<'_>,
    ) -> Option<i128> {
        let (root, start) = tree.resolve_pointer_address(pointer)?;
        if root != self.root {
            return None;
        }
        start.checked_sub(self.start)
    }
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
        && !crate::def_ids::diagnostic_api::is_slice_from_raw_parts(tcx, callee)
    {
        return None;
    }
    let [pointer, length] = args.as_ref() else {
        return None;
    };
    Some((&pointer.node, &length.node))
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
        .then_some(AccessOverlap::Confirmed)
    })
    .is_some()
}

pub(super) fn call_write_conflict<'tcx>(
    tcx: TyCtxt<'tcx>,
    caller: DefId,
    terminator: &TerminatorKind<'tcx>,
    tree: &AliasTree,
    classify: impl Fn(&Place<'tcx>, Option<i128>) -> Option<AccessOverlap>,
) -> Option<AccessOverlap> {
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
    let may_write = callee.is_some_and(|id| crate::def_ids::ptr_write(tcx, id).is_some())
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
