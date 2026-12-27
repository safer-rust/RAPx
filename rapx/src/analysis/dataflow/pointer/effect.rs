//! Classify pointer-producing calls and trace their source arguments.

use crate::analysis::dataflow::pointer_flow::trace_source_arg;
use crate::analysis::dataflow::{call_read, pointer_copy};
use crate::compat::MirTerminatorExt as _;
use crate::contract::MirBase as _;
use crate::contract::attr::instantiated_invariants;
use crate::contract::type_invariants::get_type_invariants_from_json;
use crate::contract::{ContractKind, PropertyKind};
use crate::def_ids::type_ids;
use crate::util::mir_utils;
use rustc_hir::def::DefKind;
use rustc_hir::def_id::DefId;
use rustc_middle::mir::{
    Body, Local, Operand, ProjectionElem, Rvalue, StatementKind, TerminatorKind,
};
use rustc_middle::ty;
use rustc_middle::ty::TyCtxt;
use std::collections::HashSet;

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
pub(crate) fn raw_pointer_view_from_mir(
    tcx: TyCtxt<'_>,
    callee: DefId,
) -> Option<(HazardKind, usize)> {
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
