//! Function-wide prerequisites shared by performance checks.

use crate::compat::MirTerminatorExt as _;
#[cfg(not(rapx_ty_kind_ref))]
use crate::compat::TyKindRef as _;
use rustc_middle::{
    mir::{Body, StatementKind, TerminatorKind},
    ty::{Ty, TyKind},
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

fn vec_ref(ty: Ty<'_>) -> bool {
    matches!(ty.kind_ref(), TyKind::Ref(_, inner, _)
        if matches!(inner.kind_ref(), TyKind::Adt(adt, args)
            if crate::def_ids::type_ids::is_std_vec(adt.did()) && scalar(args.type_at(0))))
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

/// The VM's constant-byte fallback scans assignments without a path position.
/// Reject ambiguous reference definitions, including reassigned parameters,
/// until that fallback becomes path-sensitive.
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
