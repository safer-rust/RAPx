//! Identify writes that may conflict with a slice view along a path.

pub(crate) use super::access::SliceWriteOverlap;
mod slice_places;
use super::access::{
    SliceByteRange, call_write_conflict, place_is_raw_access_to_origin, slice_parts,
    view_call_source,
};
use crate::analysis::dataflow::alias_tree::AliasTree;
use crate::analysis::dataflow::mir_effects::call_avoids_referent_access;
use crate::analysis::dataflow::origin::resolve_mir_place_tree;
use crate::compat::MirTerminatorExt as _;
#[cfg(not(rapx_ty_kind_ref))]
use crate::compat::TyKindRef as _;
use crate::def_ids::{diagnostic_api, lang_api, other_api, type_ids};
use crate::util::mir_utils;
use crate::util::mir_utils::{operand_mir_place, rvalue_any_place_matching};
use rustc_hir::def_id::DefId;
use rustc_middle::mir::{
    BasicBlock, Body, Local, Place, ProjectionElem, Rvalue, StatementKind, TerminatorKind,
};
use rustc_middle::ty;
use rustc_middle::ty::{TyCtxt, TyKind};
use slice_places::{Origin, SlicePlaces};

pub(crate) fn is_raw_slice_call<'tcx>(
    tcx: TyCtxt<'tcx>,
    body: &Body<'tcx>,
    block: BasicBlock,
) -> bool {
    slice_parts(tcx, body, block).is_some()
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
    let tree = AliasTree::build_on_path(tcx, caller, &blocks, &bindings);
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
                Some(size? > 0 && !range.is_empty())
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
