//! Observe uses of a pointer after ownership has been transferred.

use super::hazard::{AliasTrace, access_guard, reads_binding};
use crate::analysis::dataflow::call_summary::pointer_semantics;
use crate::compat::MirTerminatorExt as _;
use crate::util::def_use::{PlaceBaseKey, PlaceKey};
use crate::util::mir_utils;
use crate::util::mir_utils::{operand_mir_place, rvalue_any_place_matching};
use crate::vm::{VmExecutor, query_context::QueryContext, state::VmValue};
use rustc_middle::mir::{
    BasicBlock, LocalDecls, Operand, Place, ProjectionElem, Rvalue, StatementKind, TerminatorKind,
};
use rustc_middle::ty;
use safety_tags::spec::{Access, AccessEvent, LiveAlias};
use std::collections::HashSet;
use z3::ast::Bool;

pub(super) fn explore<'tcx>(
    vm: &VmExecutor<'tcx>,
    query: &QueryContext<'tcx>,
    place: &Place<'tcx>,
    pointer: &VmValue<'tcx>,
    suffixes: &[Vec<BasicBlock>],
) -> AliasTrace {
    let tcx = vm.tcx;
    let body = vm.frame_body();
    let mut origins = vec![PlaceKey::from_mir_place(place)];
    let root = pointer.provenance_alloc_id().map(|id| vm.root_alloc(id));
    let mut trace = AliasTrace::new(Access::Exclusive);
    trace.incomplete = Bool::from_bool(root.is_none() || suffixes.is_empty());
    // Read the actual binding on this path, including pointer copies held
    // in aggregate fields. Raw pointers matter only if accessed later.
    for local in super::live_bindings(vm, query, true) {
        for fields in std::iter::once(Vec::new()).chain(vm.field_paths(local)) {
            let Some(value) = vm.field_value(local, &fields) else {
                continue;
            };
            let id = value.provenance_alloc_id().map(|id| vm.root_alloc(id));
            if id.is_some() && id != root {
                continue;
            }
            if value.ty.is_raw_ptr() {
                let key = PlaceKey::from_origin(local.as_usize(), fields);
                if id.is_some() && key != origins[0] {
                    origins.push(key);
                }
                continue;
            }
            if !value.ty.is_ref() {
                continue;
            }
            // Storage can outlive the borrow. Only paths using the original
            // binding after the transfer keep that reference live.
            let guards: Vec<_> = suffixes
                .iter()
                .filter(|path| reads_binding(body, path, local, 0))
                .map(|path| access_guard(vm, body, path))
                .collect();
            if guards.is_empty() {
                continue;
            }
            let memory_overlap = id.and_then(|_| {
                super::references_overlap(vm, (pointer, pointer.ty), (value, value.ty))
            });
            trace.state.other_aliases.push(LiveAlias {
                access: Access::Shared,
                guard: Bool::or(&guards),
                memory_overlap,
            });
        }
    }
    for suffix in suffixes {
        let mut owners: HashSet<_> = query.destination.into_iter().collect();
        let mut live_origins = origins.clone();
        let guard = std::cell::LazyCell::new(|| access_guard(vm, body, suffix));
        for &block_index in suffix {
            if crate::limit::verify_budget_expired() {
                trace.incomplete = Bool::from_bool(true);
                return trace;
            }
            let block = &body.basic_blocks[block_index];
            for statement in &block.statements {
                match &statement.kind {
                    StatementKind::Assign(assign) => {
                        let (target, rvalue) = assign.as_ref();
                        let transfers_owner = match rvalue {
                            Rvalue::Use(Operand::Move(source) | Operand::Copy(source), ..)
                                if source.projection.is_empty()
                                    && owners.contains(&source.local) =>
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
                            live_origins
                                .retain(|origin| !place_key_is_prefix_of(&target_key, origin));
                        }
                        if place_is_raw_access_to_live_origin(target, &live_origins) {
                            trace.events.push(AccessEvent::Write((*guard).clone()));
                        }
                        if rvalue_any_place_matching(rvalue, &mut |place| {
                            place_is_raw_access_to_live_origin(place, &live_origins)
                        }) {
                            trace.events.push(AccessEvent::Read((*guard).clone()));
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
                trace.events.push(AccessEvent::Escape((*guard).clone()));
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
                kill_strongly_updated_origins(
                    &body.local_decls,
                    call_destination,
                    &mut live_origins,
                );
            }
            if live_origins.is_empty() {
                break;
            }
        }
    }
    trace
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
