//! Resolve safety-tags calls against a rustc function signature.
use super::{
    ContractExpr, Property, PropertyArg, PropertyKind, place, resolve, resolve::Signature, spec,
};
use crate::util::name::access_ident_recursive;
use rustc_hir::def_id::DefId;
use rustc_middle::ty::{Region, Ty, TyCtxt};
use safety_tags::bind::Signature as _;

use spec::ArgKind::{self, Expr as Value, Ident, Target, Ty as Type};
use syn::Expr;

impl<'tcx> safety_tags::bind::Signature<Ty<'tcx>, DefId, Region<'tcx>> for Signature<'tcx> {
    fn accepts(&self, spec: &spec::PropertySpec, expr: &Expr, role: ArgKind) -> bool {
        let Self { tcx, def_id } = *self;
        let is_type = resolve::parse_type(tcx, def_id, expr, spec.tag).is_some();
        match role {
            Type => is_type,
            Value | Target => {
                !is_type || place::parse_expr_into_local_and_ty(tcx, def_id, expr).is_some()
            }
            Ident => access_ident_recursive(expr).is_some(),
            spec::ArgKind::Lifetime | spec::ArgKind::Bool(_) => false,
        }
    }
    fn argument(
        &self,
        spec: &spec::PropertySpec,
        binding: spec::Binding,
        role: ArgKind,
        expr: &Expr,
    ) -> Option<PropertyArg<'tcx>> {
        let Self { tcx, def_id } = *self;
        match role {
            Target => Some(self.target(expr)),
            Type if binding == spec::Binding::SliceElement => {
                resolve::unwrap_array_expr(tcx, def_id, expr).map(PropertyArg::Ty)
            }
            Type => resolve::parse_type(tcx, def_id, expr, spec.tag).map(PropertyArg::Ty),
            Value => Some(PropertyArg::Expr(resolve::bind_numeric(tcx, def_id, expr))),
            Ident => Some(PropertyArg::Ident(access_ident_recursive(expr)?.0)),
            spec::ArgKind::Lifetime | spec::ArgKind::Bool(_) => None,
        }
    }

    fn target(&self, expr: &Expr) -> PropertyArg<'tcx> {
        resolve::parse_target_arg(self.tcx, self.def_id, expr)
    }
    fn pointee(&self, expr: &Expr) -> Option<Ty<'tcx>> {
        let (_, _, ty) = place::parse_expr_into_local_and_ty(self.tcx, self.def_id, expr)?;
        crate::util::mir_utils::pointee_ty(ty)
    }
    fn compound(&self, name: &str, exprs: &[Expr]) -> Option<Vec<Property<'tcx>>> {
        super::compound::expand_compound(self.tcx, self.def_id, name, exprs)
    }
    fn slice_index(&self, target_expr: &Expr, second_expr: &Expr) -> Option<PropertyArg<'tcx>> {
        let Self { tcx, def_id } = *self;
        if let Some((_, _, ty)) = place::parse_expr_into_local_and_ty(tcx, def_id, target_expr)
            && !matches!(
                ty.peel_refs().kind(),
                rustc_middle::ty::TyKind::Slice(..) | rustc_middle::ty::TyKind::Array(..)
            )
            && !matches!(ty.kind(), rustc_middle::ty::TyKind::RawPtr(inner, _)
                        if matches!(inner.kind(), rustc_middle::ty::TyKind::Slice(_) | rustc_middle::ty::TyKind::Array(..)))
        {
            rap_error!(
                "InBound(slice, index): first argument must be a slice or array, got `{ty}`"
            );
            return None;
        }
        let slice = resolve::bind_numeric(tcx, def_id, target_expr);
        let index = resolve::bind_numeric(tcx, def_id, second_expr);
        if matches!(slice, ContractExpr::Unknown) || matches!(index, ContractExpr::Unknown) {
            return None;
        }
        let for_each = place::is_array_for_each(tcx, def_id, second_expr);
        let expr = ContractExpr::IndexAccess {
            slice: Box::new(slice),
            index: Box::new(index),
        };
        let arg = if for_each {
            PropertyArg::ForEach(expr)
        } else {
            PropertyArg::Expr(expr)
        };
        Some(arg)
    }
}

pub(crate) fn parse_list<'tcx>(
    tcx: TyCtxt<'tcx>,
    def_id: DefId,
    name: &str,
    exprs: &[Expr],
) -> Vec<Property<'tcx>> {
    Signature { tcx, def_id }
        .call(name, exprs)
        .unwrap_or_else(|err| {
            rap_error!("{err}");
            vec![Property::new_simple(PropertyKind::Unknown)]
        })
}
