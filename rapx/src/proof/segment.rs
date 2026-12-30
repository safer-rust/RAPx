//! Preserve a finite pointer traversal by unfolding only the nodes that
//! the method accesses. An untouched middle can be folded back because
//! each constraint depends only on a node and its immediate neighbors.
mod binding;
mod heap;
pub(super) mod insert;
mod replay;
use crate::{
    contract::Property,
    def_ids::other_api,
    limit::{PATH_LIMIT, TargetTimeBudget},
    util::mir_utils,
};
use binding::Segment;
pub(crate) use binding::{bound_segment, query_binding};
use rustc_hir::def_id::DefId;
use rustc_middle::{
    mir::Local,
    ty::{Mutability, TyCtxt, TyKind},
};

/// This rule is only used for an identical fact established at entry.
pub(crate) fn preserves_pointer_query<'tcx>(
    tcx: TyCtxt<'tcx>,
    target: DefId,
    property: &Property<'tcx>,
    entry: &[Property<'tcx>],
    budget: TargetTimeBudget,
) -> bool {
    let Some((method, places)) = query_binding(tcx, property) else {
        return false;
    };
    if crate::analysis::dataflow::mir_effects::reads_receiver_without_writing(tcx, target) {
        return true;
    }
    let Some(goal) = bound_segment(tcx, method, &places) else {
        return false;
    };
    let preserves = |shape: &_| preserves_segment(tcx, target, shape, entry, budget);
    if preserves(&goal) {
        return true;
    }
    entry.iter().any(|fact| {
        if fact == property {
            return false;
        }
        let Some((id, args)) = query_binding(tcx, fact) else {
            return false;
        };
        bound_segment(tcx, id, &args)
            .is_some_and(|stronger| stronger.implies(&goal) && preserves(&stronger))
    })
}

fn preserves_segment<'tcx>(
    tcx: TyCtxt<'tcx>,
    target: DefId,
    shape: &Segment,
    entry: &[Property<'tcx>],
    budget: TargetTimeBudget,
) -> bool {
    let body = tcx.optimized_mir(target);
    let receiver = body.local_decls[Local::from_usize(1)].ty;
    let TyKind::Ref(_, _, Mutability::Mut) = receiver.kind() else {
        return false;
    };
    let owner = receiver.peel_refs();
    let Some(ptr) = mir_utils::projected_field_ty(tcx, owner, &[shape.root]) else {
        return false;
    };
    let Some(node) = mir_utils::pointee_ty(ptr) else {
        return false;
    };
    if !ptr.is_raw_ptr()
        // The model keeps container storage separate from traversal nodes.
        // An intrusive root could refer to the receiver itself.
        || owner.ty_adt_def() == node.ty_adt_def()
        || !owner.ty_adt_def().is_some_and(|a| a.is_struct())
        || !node
            .ty_adt_def()
            .is_some_and(|a| a.is_struct() && !a.has_dtor(tcx))
        || shape
            .tail
            .is_some_and(|t| mir_utils::projected_field_ty(tcx, owner, &[t]) != Some(ptr))
        || shape
            .fields
            .keys()
            .any(|&i| mir_utils::projected_field_ty(tcx, node, &[i]) != Some(ptr))
        || !other_api::uses_default_global_allocator(tcx)
    {
        return false;
    }
    if heap::unfold(shape, shape.nonempty(entry), |heap| {
        replay::replay(tcx, body, node, shape, heap, budget).is_some()
    }) {
        return true;
    }
    // An insertion through another endpoint can preserve plain acyclicity
    // even when the traversal does not tell us where that endpoint lies.
    if shape.tail.is_some() || shape.fields.len() != 1 || body.arg_count != 2 || budget.expired() {
        return false;
    }
    let TyKind::Adt(container, args) = owner.kind() else {
        return false;
    };
    let endpoints = container
        .non_enum_variant()
        .fields
        .iter()
        .enumerate()
        .filter_map(|(i, f)| (mir_utils::field_ty(tcx, f, args) == ptr).then_some((i, node)))
        .collect();
    insert::only_inserts(
        tcx,
        body,
        owner,
        &endpoints,
        insert::LinkRule::Acyclic {
            root: shape.root,
            field: shape.successor,
        },
        true,
        PATH_LIMIT,
        budget,
    )
    .is_some()
}
