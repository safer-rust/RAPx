//! Observe uses of a pointer after ownership has been transferred.

use crate::analysis::dataflow::alias_tree::AliasTree;
use crate::analysis::dataflow::call_summary::pointer_semantics;
use crate::analysis::dataflow::origin::resolve_via_tree;
use crate::analysis::dataflow::pointer_flow;
use crate::compat::MirTerminatorExt as _;
use crate::util::def_use::{PlaceBaseKey, PlaceKey};
use crate::util::mir_utils;
use crate::util::mir_utils::{
    blocks_reachable_after_call, operand_mir_place, rvalue_any_place_matching,
};
use rustc_hir::def_id::DefId;
use rustc_middle::mir::{
    BasicBlock, Local, LocalDecls, Operand, Place, ProjectionElem, Rvalue, StatementKind,
    TerminatorKind,
};
use rustc_middle::ty;
use rustc_middle::ty::TyCtxt;
use safety_tags::spec::TransferEffect;
use std::collections::{HashMap, HashSet};

pub(super) fn ownership_transfer_observation(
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
    let tree = AliasTree::build(tcx, caller);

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
