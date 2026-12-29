//! Trace pointer-preserving return values to a callee argument.

use crate::compat::MirTerminatorExt as _;
#[cfg(not(rapx_ty_kind_ref))]
use crate::compat::TyKindRef as _;
use std::collections::HashSet;

use rustc_hir::{def::DefKind, def_id::DefId};
use rustc_middle::{
    mir::{
        BinOp, Body, CastKind, Local, Operand, ProjectionElem, Rvalue, StatementKind,
        TerminatorKind,
    },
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
    trace_source_arg(
        tcx,
        body,
        result,
        &mut HashSet::new(),
        crate::limit::POINTER_SOURCE_DEPTH,
    )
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
    trace_source_arg(
        tcx,
        body,
        result,
        &mut HashSet::new(),
        crate::limit::POINTER_SOURCE_DEPTH,
    )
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
        && return_source_arg_with_depth(tcx, callee, crate::limit::POINTER_SOURCE_DEPTH) == Some(0)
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
    if !contains_unsafe_cell(tcx, *pointee, crate::limit::UNSAFE_CELL_DEPTH) {
        return None;
    }
    trace_source_arg(
        tcx,
        body,
        result,
        &mut HashSet::new(),
        crate::limit::POINTER_SOURCE_DEPTH,
    )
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
    let follow = |local| trace_source_arg(tcx, body, local, &mut seen.clone(), depth);
    unique_source(
        body,
        local,
        mir_utils::arg_of_local(local, body.arg_count),
        |value| {
            let operand = match value {
                Rvalue::Use(op, _) | Rvalue::Cast(CastKind::BoxDerefTransmute, op, _) => op,
                Rvalue::Cast(_, op, _) => {
                    let place = mir_utils::operand_mir_place(op)?;
                    mir_utils::pointee_ty(place.ty(body, tcx).ty)?;
                    return follow(place.local);
                }
                Rvalue::BinaryOp(BinOp::Offset, operands) => &operands.0,
                Rvalue::RawPtr(_, place) | Rvalue::Ref(_, _, place) => return follow(place.local),
                Rvalue::Aggregate(kind, operands)
                    if matches!(&**kind, rustc_middle::mir::AggregateKind::RawPtr(..)) =>
                {
                    operands.iter().next()?
                }
                _ => return None,
            };
            follow(mir_utils::operand_mir_place(operand)?.local)
        },
        |func, args| {
            let remaining = depth.checked_sub(1)?;
            let callee = mir_utils::dep_callee_def_id(func)?;
            let index = return_source_arg_with_depth(tcx, callee, remaining)?;
            follow(mir_utils::operand_mir_place(&args.get(index)?.node)?.local)
        },
    )
}

fn return_source_arg_with_depth(tcx: TyCtxt<'_>, callee: DefId, depth: usize) -> Option<usize> {
    if !tcx.is_mir_available(callee) {
        return None;
    }
    let body = tcx.optimized_mir(callee);
    let result = rustc_middle::mir::RETURN_PLACE;
    trace_source_arg(tcx, body, result, &mut HashSet::new(), depth)
}

pub(super) fn trace_returned_ref<'tcx>(
    tcx: TyCtxt<'tcx>,
    body: &Body<'tcx>,
    local: Local,
    seen: &mut HashSet<Local>,
    depth: usize,
) -> Option<usize> {
    if !seen.insert(local) {
        return None;
    }
    unique_source(
        body,
        local,
        mir_utils::arg_of_local(local, body.arg_count)
            .filter(|_| matches!(body.local_decls[local].ty.kind(), TyKind::Ref(..))),
        |value| match value {
            Rvalue::Ref(_, _, place)
                if place.projection.first() == Some(&ProjectionElem::Deref) =>
            {
                trace_source_arg(
                    tcx,
                    body,
                    place.local,
                    &mut HashSet::new(),
                    crate::limit::REBORROW_SOURCE_DEPTH,
                )
                .or_else(|| {
                    matches!(body.local_decls[place.local].ty.kind(), TyKind::Ref(..))
                        .then(|| {
                            trace_returned_ref(tcx, body, place.local, &mut seen.clone(), depth)
                        })
                        .flatten()
                })
            }
            Rvalue::Use(operand, _) => operand_local(operand)
                .and_then(|local| trace_returned_ref(tcx, body, local, &mut seen.clone(), depth)),
            _ => None,
        },
        |func, args| {
            let remaining = depth.checked_sub(1)?;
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
                remaining,
            )?;
            let arg_local = args
                .get(arg_index)
                .and_then(|arg| operand_local(&arg.node))?;
            match body.local_decls[arg_local].ty.kind() {
                TyKind::Ref(..) => {
                    trace_returned_ref(tcx, body, arg_local, &mut seen.clone(), remaining)
                }
                TyKind::RawPtr(..) => {
                    trace_source_arg(tcx, body, arg_local, &mut HashSet::new(), remaining)
                }
                _ => None,
            }
        },
    )
}

pub(super) fn operand_local(operand: &Operand<'_>) -> Option<Local> {
    match operand {
        Operand::Copy(place) | Operand::Move(place) if place.projection.is_empty() => {
            Some(place.local)
        }
        _ => None,
    }
}

/// Merge only agreeing whole-local definitions, including a parameter's
/// incoming value. An unresolved assignment or call invalidates the result.
fn unique_source<'tcx, T: PartialEq>(
    body: &Body<'tcx>,
    local: Local,
    mut source: Option<T>,
    assignment: impl Fn(&Rvalue<'tcx>) -> Option<T>,
    call: impl Fn(&Operand<'tcx>, &[crate::compat::Spanned<Operand<'tcx>>]) -> Option<T>,
) -> Option<T> {
    let mut merge = |candidate| {
        if source.as_ref().is_some_and(|old| old != &candidate) {
            return None;
        }
        source = Some(candidate);
        Some(())
    };
    for data in body.basic_blocks.iter() {
        for stmt in &data.statements {
            if let StatementKind::Assign(assign) = &stmt.kind
                && assign.0.as_local() == Some(local)
            {
                merge(assignment(&assign.1)?)?;
            }
        }
        if let TerminatorKind::Call {
            func,
            args,
            destination,
            ..
        } = &data.rapx_terminator().kind
            && destination.as_local() == Some(local)
        {
            merge(call(func, args)?)?;
        }
    }
    source
}

/// A single MIR step used when a sliced call needs fields of a caller local.
#[derive(PartialEq)]
pub(crate) enum LocalSource {
    Copy(Local),
    Borrow(Local),
    Fields(Local, Vec<usize>),
}

/// A parameter already has an incoming value. A later assignment alone
/// cannot establish its source on all paths.
pub(crate) fn local_source(body: &Body<'_>, local: Local) -> Option<LocalSource> {
    if mir_utils::arg_of_local(local, body.arg_count).is_some() {
        return None;
    }
    unique_source(
        body,
        local,
        None,
        |value| {
            let place = match value {
                Rvalue::Use(op, ..) => return operand_local(op).map(LocalSource::Copy),
                Rvalue::Ref(_, _, place) | Rvalue::RawPtr(_, place) => place,
                _ => return None,
            };
            if place.projection.is_empty() {
                return matches!(
                    body.local_decls[local].ty.kind(),
                    TyKind::Ref(_, _, rustc_middle::ty::Mutability::Mut)
                        | TyKind::RawPtr(_, rustc_middle::ty::Mutability::Mut)
                )
                .then_some(LocalSource::Borrow(place.local));
            }
            let mut projection = place.projection.iter();
            if !matches!(projection.next()?.kind(), ProjectionElem::Deref) {
                return None;
            }
            let mut fields = Vec::new();
            for elem in projection {
                let ProjectionElem::Field(index, _) = elem.kind() else {
                    return None;
                };
                fields.push(index.as_usize());
            }
            Some(if fields.is_empty() {
                LocalSource::Borrow(place.local)
            } else {
                LocalSource::Fields(place.local, fields)
            })
        },
        |_, _| None,
    )
}
