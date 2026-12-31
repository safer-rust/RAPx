//! Classify pointer-producing calls and trace their source arguments.

use crate::analysis::dataflow::pointer_flow::{
    operand_local, trace_returned_ref, trace_source_arg,
};
use crate::analysis::dataflow::{call_read, pointer_copy};
use crate::compat::MirTerminatorExt as _;
use crate::contract::MirBase as _;
use crate::contract::PropertyKind;
use crate::contract::attr::instantiated_invariants;
use crate::contract::type_invariants::std_owner_paths;
use crate::def_ids::{diagnostic_api, other_api, type_ids};
use crate::util::mir_utils;
use rustc_hir::def::DefKind;
use rustc_hir::def_id::DefId;
use rustc_middle::mir::{Body, Local, Rvalue, StatementKind, TerminatorKind};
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

impl AliasProducer {
    pub(crate) fn source(self) -> usize {
        match self {
            Self::View(_, source)
            | Self::OwnershipTransfer(source)
            | Self::ReadMemory(source)
            | Self::CopyMemory(source) => source,
        }
    }
}

pub(crate) fn alias_producer(tcx: TyCtxt<'_>, callee: DefId) -> Option<AliasProducer> {
    if let Some((mutability, _)) = other_api::pointer_reference_method(tcx, callee) {
        let kind = match mutability {
            ty::Mutability::Mut => HazardKind::UniqueView,
            ty::Mutability::Not => HazardKind::SharedView,
        };
        return Some(AliasProducer::View(kind, 0));
    }
    if diagnostic_api::is_slice_from_raw_parts(tcx, callee) {
        return Some(AliasProducer::View(HazardKind::SharedView, 0));
    }
    if diagnostic_api::is_slice_from_raw_parts_mut(tcx, callee) {
        return Some(AliasProducer::View(HazardKind::UniqueView, 0));
    }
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
        crate::limit::POINTER_SOURCE_DEPTH,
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
        ty::Ref(..) => trace_returned_ref(
            tcx,
            body,
            result,
            &mut HashSet::new(),
            crate::limit::POINTER_SOURCE_DEPTH,
        ),
        ty::RawPtr(..) => trace_source_arg(
            tcx,
            body,
            result,
            &mut HashSet::new(),
            crate::limit::POINTER_SOURCE_DEPTH,
        ),
        _ => None,
    }
}

fn ownership_transfer_source_arg(tcx: TyCtxt<'_>, callee: DefId) -> Option<usize> {
    let output = tcx.fn_sig(callee).skip_binder().output().skip_binder();
    let ty::Adt(adt, _) = output.kind() else {
        return None;
    };
    let mut paths: Vec<_> = instantiated_invariants(tcx, callee, output)
        .iter()
        .filter(|invariant| invariant.kind() == Some(PropertyKind::Owning))
        .filter_map(|invariant| invariant.target_place()?.plain_field_path())
        .chain(std_owner_paths(tcx, output, PropertyKind::Owning))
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
            crate::limit::POINTER_SOURCE_DEPTH,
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
    let contracts = crate::contract::registry::query_json_contracts(tcx, callee)?;
    // An owning result and a single owned raw input identify the transfer
    // without assuming the very hazard we are trying to derive.
    contracts
        .iter()
        .any(|property| {
            property.kind() == Some(PropertyKind::Owning)
                && property.target_place().is_some_and(|place| {
                    place.projections.is_empty()
                        && place.base.to_local().as_usize() == source_arg + 1
                })
        })
        .then_some(source_arg)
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
