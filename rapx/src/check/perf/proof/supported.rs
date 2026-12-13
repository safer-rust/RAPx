//! Audited MIR subset for bounds and immutable-byte encoding proofs.
//!
//! Unknown operations are rejected before replay, including integer casts,
//! arithmetic, pointer writes, and arbitrary calls. Encoding additionally permits
//! immutable byte loads and a small set of standard Vec<u8> operations. This avoids inheriting
//! approximations from unrelated VM rules into a rewrite authorization.
//! Type and operation restrictions define the current proof scope. Temporary
//! defenses against VM limitations are documented separately at their checks.

use super::PrefixKind;
#[cfg(not(rapx_ty_kind_ref))]
use crate::compat::TyKindRef as _;
use crate::{compat::MirTerminatorExt as _, def_ids::other_api, util::resolve};
use rustc_hir::def_id::DefId;
use rustc_middle::{
    mir::{
        AssertKind, BasicBlock, BinOp, Body, CastKind, Operand, ProjectionElem, Rvalue,
        StatementKind, TerminatorKind, UnOp,
    },
    ty::{Ty, TyCtxt, TyKind, UintTy, adjustment::PointerCoercion},
};

fn scalar(ty: Ty<'_>) -> bool {
    matches!(
        ty.kind(),
        TyKind::Bool | TyKind::Char | TyKind::Int(_) | TyKind::Uint(_)
    )
}

fn sequence(ty: Ty<'_>) -> bool {
    matches!(ty.kind_ref(), TyKind::Slice(element) | TyKind::Array(element, _) if scalar(*element))
}

fn sequence_ref(ty: Ty<'_>) -> bool {
    matches!(ty.kind_ref(), TyKind::Ref(_, inner, _) if sequence(*inner))
}

// Vec contents remain opaque here: only reference copies and reborrows are
// permitted, so index proofs cannot assume effects of collection operations.
fn vec_ref(ty: Ty<'_>) -> bool {
    matches!(ty.kind_ref(), TyKind::Ref(_, inner, _)
        if matches!(inner.kind_ref(), TyKind::Adt(adt, args)
            if crate::def_ids::type_ids::is_std_vec(adt.did()) && scalar(args.type_at(0))))
}

fn sequence_pointer(ty: Ty<'_>) -> bool {
    sequence_ref(ty) || matches!(ty.kind_ref(), TyKind::RawPtr(inner, _) if sequence(*inner))
}

fn operand<'tcx>(tcx: TyCtxt<'tcx>, body: &Body<'tcx>, value: &Operand<'tcx>) -> bool {
    match value {
        Operand::Copy(place) | Operand::Move(place) => {
            place.projection.is_empty()
                && (scalar(body.local_decls[place.local].ty)
                    || sequence_pointer(body.local_decls[place.local].ty)
                    || vec_ref(body.local_decls[place.local].ty))
        }
        Operand::Constant(constant) => {
            scalar(constant.const_.ty())
                || (immutable_bytes(constant.const_.ty())
                    && crate::util::mir_utils::const_operand_bytes(tcx, value).is_some())
                || matches!(constant.const_.ty().kind(), TyKind::Tuple(fields) if fields.is_empty())
        }
        _ => false,
    }
}

/// Function-wide prerequisites, independent of the candidate prefix.
pub(super) fn body_supported(body: &Body<'_>) -> bool {
    // Temporary VM defense: constant-byte fallback is not yet path-sensitive.
    unambiguous_reference_sources(body)
        && body.args_iter().all(|local| {
            let ty = body.local_decls[local].ty;
            scalar(ty) || sequence_ref(ty) || vec_ref(ty)
        })
}

/// Check path-specific operations after `body_supported` succeeds.
pub(super) fn prefix_supported<'tcx>(
    tcx: TyCtxt<'tcx>,
    def_id: DefId,
    body: &Body<'tcx>,
    path: &[BasicBlock],
    kind: PrefixKind,
) -> bool {
    let byte_vec = kind == PrefixKind::ByteVec;
    for (position, &block) in path.iter().enumerate() {
        let data = &body.basic_blocks[block];
        if data.is_cleanup {
            return false;
        }
        for statement in &data.statements {
            let supported = match &statement.kind {
                StatementKind::Assign(assign) => {
                    let (place, value) = &**assign;
                    if !place.projection.is_empty() {
                        return false;
                    }
                    match value {
                        Rvalue::Cast(
                            CastKind::PointerCoercion(PointerCoercion::Unsize, _),
                            value,
                            target,
                        ) => {
                            operand(tcx, body, value)
                                && immutable_bytes(value.ty(&body.local_decls, tcx))
                                && immutable_bytes(*target)
                        }
                        Rvalue::Use(value, ..) => {
                            operand(tcx, body, value)
                                || (byte_vec && byte_operand(tcx, body, value))
                        }
                        Rvalue::CopyForDeref(source) => {
                            (byte_vec && byte_operand(tcx, body, &Operand::Copy(*source)))
                                || source.projection.is_empty()
                                    && (sequence_ref(body.local_decls[source.local].ty)
                                        || vec_ref(body.local_decls[source.local].ty))
                        }
                        // Mutable indexing lowers to a temporary raw pointer
                        // solely to read metadata. Its source must be a valid
                        // slice/array reference, never a raw pointer argument.
                        Rvalue::Ref(_, _, source) | Rvalue::RawPtr(_, source) => {
                            (byte_vec
                                && source.projection.is_empty()
                                && other_api::is_global_byte_vec(
                                    tcx,
                                    body.local_decls[source.local].ty,
                                ))
                                || source.projection.len() == 1
                                    && matches!(source.projection[0].kind(), ProjectionElem::Deref)
                                    && (sequence_ref(body.local_decls[source.local].ty)
                                        || vec_ref(body.local_decls[source.local].ty))
                        }
                        Rvalue::UnaryOp(UnOp::PtrMetadata, value) => {
                            operand(tcx, body, value)
                                && matches!(value.ty(&body.local_decls, tcx).kind_ref(),
                                TyKind::Ref(_, inner, _) | TyKind::RawPtr(inner, _) if matches!(inner.kind(), TyKind::Slice(_)))
                        }
                        Rvalue::UnaryOp(UnOp::Not, value) => {
                            operand(tcx, body, value) && value.ty(&body.local_decls, tcx).is_bool()
                        }
                        Rvalue::BinaryOp(op, values) => {
                            matches!(
                                op,
                                BinOp::Lt
                                    | BinOp::Le
                                    | BinOp::Gt
                                    | BinOp::Ge
                                    | BinOp::Eq
                                    | BinOp::Ne
                            ) && operand(tcx, body, &values.0)
                                && operand(tcx, body, &values.1)
                                && scalar(values.0.ty(&body.local_decls, tcx))
                                && scalar(values.1.ty(&body.local_decls, tcx))
                        }
                        _ => false,
                    }
                }
                StatementKind::StorageLive(_)
                | StatementKind::StorageDead(_)
                | StatementKind::Nop
                | StatementKind::FakeRead(_)
                | StatementKind::PlaceMention(_)
                | StatementKind::AscribeUserType(..)
                | StatementKind::Coverage(_)
                | StatementKind::ConstEvalCounter => true,
                _ => false,
            };
            if !supported {
                return false;
            }
        }
        let Some(&next) = path.get(position + 1) else {
            continue;
        };
        let supported = match &data.rapx_terminator().kind {
            TerminatorKind::Goto { target, .. } => *target == next,
            TerminatorKind::SwitchInt { discr, targets } => {
                operand(tcx, body, discr)
                    && scalar(discr.ty(&body.local_decls, tcx))
                    // VM replay retains every value routed to this successor,
                    // including a default arm sharing an explicit target.
                    && targets.all_targets().contains(&next)
            }
            TerminatorKind::Assert { target, msg, .. } => {
                *target == next && matches!(&**msg, AssertKind::BoundsCheck { .. })
            }
            TerminatorKind::Call {
                func,
                args,
                destination,
                target,
                ..
            } => {
                *target == Some(next)
                    && destination.projection.is_empty()
                    && ((byte_vec
                        && resolve::resolve_callee_def_id(tcx, def_id, func).is_some_and(
                            |callee| byte_vec_call(tcx, body, callee, args, destination),
                        ))
                        || args.len() == 1
                            && operand(tcx, body, &args[0].node)
                            && sequence_ref(args[0].node.ty(&body.local_decls, tcx))
                            && resolve::resolve_callee_def_id(tcx, def_id, func)
                                .is_some_and(|callee| other_api::is_slice_len(tcx, callee)))
            }
            _ => false,
        };
        if !supported {
            return false;
        }
    }
    true
}

/// Only immutable references to actual bytes can introduce tracked constants.
fn immutable_bytes(ty: Ty<'_>) -> bool {
    matches!(ty.kind_ref(), TyKind::Ref(_, inner, mutability) if !mutability.is_mut()
        && matches!(inner.kind_ref(), TyKind::Array(element, _) | TyKind::Slice(element)
            if matches!(element.kind(), TyKind::Uint(UintTy::U8))))
}

/// The VM's constant-byte fallback scans assignments without a path position.
/// Reject ambiguous reference definitions, including reassigned parameters,
/// until that fallback becomes path-sensitive. The prefix whitelist excludes
/// writes through references, arbitrary calls, and mutable projected loads.
fn unambiguous_reference_sources(body: &Body<'_>) -> bool {
    let mut definitions = vec![0usize; body.local_decls.len()];
    for local in body.args_iter() {
        definitions[local.as_usize()] = 1;
    }
    for data in body.basic_blocks.iter() {
        for statement in &data.statements {
            if let StatementKind::Assign(assign) = &statement.kind {
                let local = assign.0.local;
                if assign.0.projection.is_empty() && body.local_decls[local].ty.is_ref() {
                    definitions[local.as_usize()] += 1;
                    if definitions[local.as_usize()] > 1 {
                        return false;
                    }
                }
            }
        }
        if let TerminatorKind::Call { destination, .. } = &data.rapx_terminator().kind
            && destination.projection.is_empty()
            && body.local_decls[destination.local].ty.is_ref()
        {
            definitions[destination.local.as_usize()] += 1;
            if definitions[destination.local.as_usize()] > 1 {
                return false;
            }
        }
    }
    true
}

/// Only immutable byte references may be projected; writes remain rejected.
fn byte_operand<'tcx>(tcx: TyCtxt<'tcx>, body: &Body<'tcx>, value: &Operand<'tcx>) -> bool {
    match value {
        Operand::Constant(constant) => {
            immutable_byte_chain(constant.const_.ty())
                && crate::util::mir_utils::const_operand_bytes(tcx, value).is_some()
        }
        Operand::Copy(place) | Operand::Move(place) => {
            let ty = body.local_decls[place.local].ty;
            if !immutable_byte_chain(ty) {
                return false;
            }
            match &place.projection[..] {
                [] => true,
                [ProjectionElem::Deref] => immutable_bytes(place.ty(body, tcx).ty),
                [ProjectionElem::Deref, ProjectionElem::Index(index)] => {
                    immutable_bytes(ty) && body.local_decls[*index].ty == tcx.types.usize
                }
                _ => false,
            }
        }
        _ => false,
    }
}

fn immutable_byte_chain(ty: Ty<'_>) -> bool {
    immutable_bytes(ty)
        || matches!(ty.kind_ref(), TyKind::Ref(_, inner, mutability)
        if !mutability.is_mut() && immutable_byte_chain(*inner))
}

fn byte_vec_call<'tcx>(
    tcx: TyCtxt<'tcx>,
    body: &Body<'tcx>,
    callee: DefId,
    args: &[crate::compat::Spanned<Operand<'tcx>>],
    destination: &rustc_middle::mir::Place<'tcx>,
) -> bool {
    let receiver = args.first().is_some_and(|arg| {
        operand(tcx, body, &arg.node)
            && matches!(arg.node.ty(&body.local_decls, tcx).kind_ref(), TyKind::Ref(_, inner, _)
                if other_api::is_global_byte_vec(tcx, *inner))
    });
    (other_api::is_vec_method(tcx, callee, "with_capacity")
        && args.len() == 1
        && operand(tcx, body, &args[0].node)
        && other_api::is_global_byte_vec(tcx, destination.ty(body, tcx).ty))
        || (other_api::is_vec_method(tcx, callee, "push")
            && args.len() == 2
            && receiver
            && operand(tcx, body, &args[1].node)
            && args[1].node.ty(&body.local_decls, tcx) == tcx.types.u8)
        || (other_api::is_vec_deref(tcx, callee) && args.len() == 1 && receiver)
}
