//! Trace pointer-preserving return values to a callee argument.

use crate::compat::MirTerminatorExt as _;
#[cfg(not(rapx_ty_kind_ref))]
use crate::compat::TyKindRef as _;
use std::collections::HashSet;

use rustc_hir::{def::DefKind, def_id::DefId};
use rustc_middle::{
    mir::{BinOp, Body, CastKind, Local, Rvalue, StatementKind, TerminatorKind},
    ty::{TyCtxt, TyKind},
};

use crate::def_ids::type_ids;
use crate::util::mir_utils;

/// Whether a raw pointer or `NonNull` return value traces to the first argument.
pub(crate) fn return_traces_first_arg(tcx: TyCtxt<'_>, callee: Option<DefId>) -> bool {
    callee.is_some_and(|id| return_source_arg(tcx, id) == Some(0) || is_nonnull_view(tcx, id))
}

pub(crate) fn return_source_arg(tcx: TyCtxt<'_>, callee: DefId) -> Option<usize> {
    if !tcx.is_mir_available(callee) {
        return None;
    }
    let body = tcx.optimized_mir(callee);
    let result = rustc_middle::mir::RETURN_PLACE;
    if !matches!(body.local_decls[result].ty.kind(), TyKind::RawPtr(..)) {
        return None;
    }
    trace_source_arg(tcx, body, result, &mut HashSet::new(), 5)
}

/// Identify an unchanged raw-pointer argument returned by copies or pointer
/// casts. Sharing a provenance root alone does not establish the same address.
pub(crate) fn returned_raw_pointer_arg(tcx: TyCtxt<'_>, callee: DefId) -> Option<usize> {
    if !tcx.is_mir_available(callee) {
        return None;
    }
    let body = tcx.optimized_mir(callee);
    let mut local = rustc_middle::mir::RETURN_PLACE;
    if !body.local_decls[local].ty.is_raw_ptr() {
        return None;
    }
    let bindings = mir_utils::LocalBindings::collect(body);
    for _ in 0..body.local_decls.len() {
        if !bindings.is_stable(local, &[]) || !body.local_decls[local].ty.is_raw_ptr() {
            return None;
        }
        let index = local.as_usize();
        if index > 0 && index <= body.arg_count {
            return Some(index - 1);
        }
        let value = body.basic_blocks.iter().find_map(|block| {
            block.statements.iter().find_map(|stmt| {
                let StatementKind::Assign(assign) = &stmt.kind else {
                    return None;
                };
                (assign.0.as_local() == Some(local)).then_some(&assign.1)
            })
        })?;
        let operand = match value {
            Rvalue::Use(operand, ..) | Rvalue::Cast(CastKind::PtrToPtr, operand, _) => operand,
            _ => return None,
        };
        local = operand.place()?.as_local()?;
    }
    None
}

/// Trace a returned reference to the argument from which it was derived.
pub(crate) fn return_reference_source_arg(tcx: TyCtxt<'_>, callee: DefId) -> Option<usize> {
    if !tcx.is_mir_available(callee) {
        return None;
    }
    let body = tcx.optimized_mir(callee);
    let result = rustc_middle::mir::RETURN_PLACE;
    if !matches!(body.local_decls[result].ty.kind(), TyKind::Ref(..)) {
        return None;
    }
    trace_source_arg(tcx, body, result, &mut HashSet::new(), 5)
}

/// Mutability of a reference returned from a standard `NonNull<T>` receiver.
pub(crate) fn nonnull_ref_return(
    tcx: TyCtxt<'_>,
    callee: DefId,
) -> Option<rustc_middle::mir::Mutability> {
    if !matches!(tcx.def_kind(callee), DefKind::Fn | DefKind::AssocFn)
        || !tcx.is_mir_available(callee)
    {
        return None;
    }
    let sig = tcx.fn_sig(callee).skip_binder();
    let [receiver] = sig.inputs().skip_binder() else {
        return None;
    };
    let TyKind::Ref(_, inner, _) = receiver.kind() else {
        return None;
    };
    let TyKind::Adt(adt, args) = inner.kind() else {
        return None;
    };
    if !type_ids::is_std_nonnull(adt.did()) {
        return None;
    }
    let pointee = args.first().and_then(|arg| arg.as_type())?;
    let output = sig.output().skip_binder();
    let TyKind::Ref(_, returned, mutability) = output.kind_ref() else {
        return None;
    };
    (*returned == pointee && return_reference_source_arg(tcx, callee) == Some(0))
        .then_some(*mutability)
}

/// A `NonNull` result that still points into its sole `NonNull` argument.
pub(crate) fn is_nonnull_view(tcx: TyCtxt<'_>, callee: DefId) -> bool {
    if !matches!(tcx.def_kind(callee), DefKind::Fn | DefKind::AssocFn)
        || !tcx.is_mir_available(callee)
    {
        return false;
    }
    let sig = tcx.fn_sig(callee).skip_binder();
    let [input] = sig.inputs().skip_binder() else {
        return false;
    };
    let output = sig.output().skip_binder();
    let is_nonnull = |ty: rustc_middle::ty::Ty<'_>| matches!(ty.kind(), TyKind::Adt(adt, _) if type_ids::is_std_nonnull(adt.did()));
    is_nonnull(*input)
        && is_nonnull(output)
        && return_source_arg_with_depth(tcx, callee, 5) == Some(0)
}

/// Trace a returned reference to interior mutable storage back to its input.
pub(crate) fn interior_mutable_borrow_source_arg(tcx: TyCtxt<'_>, callee: DefId) -> Option<usize> {
    if !tcx.is_mir_available(callee) {
        return None;
    }
    let body = tcx.optimized_mir(callee);
    let result = rustc_middle::mir::RETURN_PLACE;
    let TyKind::Ref(_, pointee, _) = body.local_decls[result].ty.kind_ref() else {
        return None;
    };
    if !contains_unsafe_cell(tcx, *pointee, 4) {
        return None;
    }
    trace_source_arg(tcx, body, result, &mut HashSet::new(), 5)
}

fn contains_unsafe_cell<'tcx>(
    tcx: TyCtxt<'tcx>,
    ty: rustc_middle::ty::Ty<'tcx>,
    depth: usize,
) -> bool {
    if depth == 0 {
        return false;
    }
    let TyKind::Adt(adt, args) = ty.kind() else {
        return false;
    };
    if tcx.is_lang_item(adt.did(), crate::def_ids::lang_api::LangItem::UnsafeCell) {
        return true;
    }
    !adt.is_enum()
        && adt.non_enum_variant().fields.iter().any(|field| {
            contains_unsafe_cell(tcx, mir_utils::field_ty(tcx, field, args), depth - 1)
        })
}

/// Follow pointer-preserving MIR values through fields and calls to an input.
pub(crate) fn trace_source_arg<'tcx>(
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
    if index > 0 && index <= body.arg_count {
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
                Rvalue::Use(operand, _) => {
                    mir_utils::operand_mir_place(operand).and_then(|place| {
                        trace_source_arg(tcx, body, place.local, &mut seen.clone(), depth)
                    })
                }
                Rvalue::Cast(CastKind::BoxDerefTransmute, operand, _) => {
                    mir_utils::operand_mir_place(operand).and_then(|place| {
                        trace_source_arg(tcx, body, place.local, &mut seen.clone(), depth)
                    })
                }
                Rvalue::Cast(_, operand, _) => mir_utils::operand_mir_place(operand)
                    .filter(|place| mir_utils::pointee_ty(place.ty(body, tcx).ty).is_some())
                    .and_then(|place| {
                        trace_source_arg(tcx, body, place.local, &mut seen.clone(), depth)
                    }),
                Rvalue::BinaryOp(BinOp::Offset, operands) => {
                    mir_utils::operand_mir_place(&operands.0).and_then(|place| {
                        trace_source_arg(tcx, body, place.local, &mut seen.clone(), depth)
                    })
                }
                Rvalue::RawPtr(_, place) | Rvalue::Ref(_, _, place) => {
                    trace_source_arg(tcx, body, place.local, &mut seen.clone(), depth)
                }
                Rvalue::Aggregate(kind, operands)
                    if matches!(&**kind, rustc_middle::mir::AggregateKind::RawPtr(..)) =>
                {
                    operands
                        .iter()
                        .next()
                        .and_then(mir_utils::operand_mir_place)
                        .and_then(|place| {
                            trace_source_arg(tcx, body, place.local, &mut seen.clone(), depth)
                        })
                }
                _ => None,
            }?;
            if source.is_some_and(|old| old != candidate) {
                return None;
            }
            source = Some(candidate);
        }
    }
    if depth > 0 {
        for data in body.basic_blocks.iter() {
            let TerminatorKind::Call {
                func,
                args,
                destination,
                ..
            } = &data.rapx_terminator().kind
            else {
                continue;
            };
            if destination.local != local || !destination.projection.is_empty() {
                continue;
            }
            let callee = mir_utils::dep_callee_def_id(func)?;
            let arg_index = return_source_arg_with_depth(tcx, callee, depth - 1)?;
            let arg = args.get(arg_index)?;
            let candidate = mir_utils::operand_mir_place(&arg.node).and_then(|place| {
                trace_source_arg(tcx, body, place.local, &mut seen.clone(), depth)
            })?;
            if source.is_some_and(|old| old != candidate) {
                return None;
            }
            source = Some(candidate);
        }
    }
    source
}

fn return_source_arg_with_depth(tcx: TyCtxt<'_>, callee: DefId, depth: usize) -> Option<usize> {
    if !tcx.is_mir_available(callee) {
        return None;
    }
    let body = tcx.optimized_mir(callee);
    let result = rustc_middle::mir::RETURN_PLACE;
    trace_source_arg(tcx, body, result, &mut HashSet::new(), depth)
}
