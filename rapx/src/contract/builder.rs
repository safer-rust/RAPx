//! Assemble a safety tag into a [`Property`] via the declarative spec table.
//!
//! `Property::new` looks up `spec::SPECS`, dispatches on the tag's
//! `PropertyKind`, and resolves arguments positionally. `Property::parse_list`
//! is the shared entry point for all front-ends, including the `any(...)`
//! combinator.

use rustc_hir::def_id::DefId;
use rustc_middle::ty::TyCtxt;
use syn::Expr;

use crate::util::name::access_ident_recursive;

use super::spec;
use super::*;

impl<'tcx> Property<'tcx> {
    /// Parse a property from the declaration table, dispatching on the tag's
    /// `PropertyKind`.
    fn parse_from_spec(
        tcx: TyCtxt<'tcx>,
        def_id: DefId,
        spec: &spec::PropertySpec,
        exprs: &[Expr],
    ) -> Self {
        let mut prop = match spec.kind {
            PropertyKind::IndicesInBound => Self::build_indices_in_bound(tcx, def_id, exprs),
            PropertyKind::NonOverlap => Self::build_nonoverlap(tcx, def_id, spec, exprs),
            PropertyKind::Unknown => Self::new_simple(PropertyKind::Unknown),
            _ => Self::build_uniform(tcx, def_id, spec, exprs),
        };
        // Apply the spec-declared `ContractKind` centrally, so `Hazard` /
        // `Option_` tags keep their kind regardless of how they're built.
        prop.set_contract_kind(spec.contract_kind);
        prop
    }

    /// Bind the selected signature in either a function or a type invariant.
    /// The caller resolves names and types in its own scope.
    pub(super) fn bind_positional(
        spec: &spec::PropertySpec,
        form: &'static [spec::ArgKind],
        exprs: &[Expr],
        resolve: impl Fn(spec::ArgKind, &Expr) -> Option<PropertyArg<'tcx>>,
    ) -> Option<Vec<PropertyArg<'tcx>>> {
        use spec::ArgKind::{Bool, Ident, Lifetime};
        let binding = spec.kind.binding(form);
        let mut args = Vec::with_capacity(exprs.len());
        for (expr, role) in exprs.iter().zip(spec.roles(form, exprs.len())?) {
            let arg = match (binding, role, expr) {
                (_, Bool(name), _) => PropertyArg::Bool(name, spec::bool_arg(name, expr)?),
                (_, Lifetime, Expr::Path(path)) => {
                    PropertyArg::Ident(path.path.get_ident()?.to_string())
                }
                (spec::Binding::DefaultCount(n), Ident, Expr::Assign(assign)) => {
                    args.push(PropertyArg::Expr(ContractExpr::Const(n.into())));
                    resolve(role, &assign.right)?
                }
                _ => resolve(role, expr)?,
            };
            args.push(arg);
        }
        Some(args)
    }

    /// Positional resolution over one of the spec's accepted forms.
    fn build_uniform(
        tcx: TyCtxt<'tcx>,
        def_id: DefId,
        spec: &spec::PropertySpec,
        exprs: &[Expr],
    ) -> Self {
        use spec::ArgKind::{Expr as Value, Ident, Target, Ty};
        let form = spec.select_call(exprs, |expr, role| {
            let is_type = super::resolve::parse_type(tcx, def_id, expr, spec.tag).is_some();
            match role {
                Ty => is_type,
                Value | Target => {
                    !is_type
                        || super::place::parse_expr_into_local_and_ty(tcx, def_id, expr).is_some()
                }
                Ident => access_ident_recursive(expr).is_some(),
                spec::ArgKind::Lifetime | spec::ArgKind::Bool(_) => false,
            }
        });
        let form = match form {
            Ok(form) => form,
            Err(error) => {
                rap_error!(
                    "Cannot resolve {} with {} arguments ({error:?}), expected one of {:?}",
                    spec.tag,
                    exprs.len(),
                    spec.forms
                );
                return Self::new_simple(PropertyKind::Unknown);
            }
        };
        if spec.kind == PropertyKind::ValidNum {
            return Self::from_numeric_predicates(super::resolve::parse_valid_num(
                tcx, def_id, exprs,
            ));
        }
        let binding = spec.kind.binding(form);
        if let (spec::Binding::SliceIndex, [slice, index]) = (binding, exprs) {
            return Self::build_slice_index(tcx, def_id, slice, index);
        }
        let Some(args) = Self::bind_positional(spec, form, exprs, |role, expr| match role {
            Target => Some(super::resolve::parse_target_arg(tcx, def_id, expr)),
            Ty if binding == spec::Binding::SliceElement => {
                super::resolve::unwrap_array_expr(tcx, def_id, expr).map(PropertyArg::Ty)
            }
            Ty => super::resolve::parse_type(tcx, def_id, expr, spec.tag).map(PropertyArg::Ty),
            Value => Some(PropertyArg::Expr(super::resolve::expr_to_pest(
                tcx, def_id, expr,
            ))),
            Ident => Some(PropertyArg::Ident(access_ident_recursive(expr)?.0)),
            spec::ArgKind::Lifetime | spec::ArgKind::Bool(_) => None,
        }) else {
            return Self::new_simple(PropertyKind::Unknown);
        };
        Self::new_atom(spec.kind, args)
    }

    pub(crate) fn new(tcx: TyCtxt<'tcx>, def_id: DefId, name: &str, exprs: &[Expr]) -> Self {
        match spec::find_spec(name) {
            Some(spec) => Self::parse_from_spec(tcx, def_id, spec, exprs),
            None => Self::new_simple(PropertyKind::Unknown),
        }
    }

    fn build_indices_in_bound(tcx: TyCtxt<'tcx>, def_id: DefId, exprs: &[Expr]) -> Self {
        let [indices, length] = exprs else {
            rap_error!("expected IndicesInBound(indices, len)");
            return Self::new_simple(PropertyKind::Unknown);
        };
        let Some((indices, prefix)) = index_array_prefix(indices) else {
            rap_error!("expected an index array or a half-open prefix");
            return Self::new_simple(PropertyKind::Unknown);
        };
        let mut args = vec![
            super::resolve::parse_target_arg(tcx, def_id, indices),
            PropertyArg::Expr(super::resolve::expr_to_pest(tcx, def_id, length)),
        ];
        if let Some(prefix) = prefix {
            args.push(PropertyArg::Expr(super::resolve::expr_to_pest(
                tcx, def_id, prefix,
            )));
        }
        Self::new_atom(PropertyKind::IndicesInBound, args)
    }

    fn build_slice_index(
        tcx: TyCtxt<'tcx>,
        def_id: DefId,
        target_expr: &Expr,
        second_expr: &Expr,
    ) -> Self {
        if let Some((_, _, ty)) =
            super::place::parse_expr_into_local_and_ty(tcx, def_id, target_expr)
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
            return Self::new_simple(PropertyKind::Unknown);
        }
        let slice = super::resolve::expr_to_pest(tcx, def_id, target_expr);
        let index = super::resolve::expr_to_pest(tcx, def_id, second_expr);
        if matches!(slice, ContractExpr::Unknown) || matches!(index, ContractExpr::Unknown) {
            return Self::new_simple(PropertyKind::Unknown);
        }
        let for_each = super::place::is_array_for_each(tcx, def_id, second_expr);
        let expr = ContractExpr::IndexAccess {
            slice: Box::new(slice),
            index: Box::new(index),
        };
        let arg = if for_each {
            PropertyArg::ForEach(expr)
        } else {
            PropertyArg::Expr(expr)
        };
        Self::new_atom(PropertyKind::InBound, vec![arg])
    }

    fn build_nonoverlap(
        tcx: TyCtxt<'tcx>,
        def_id: DefId,
        spec: &spec::PropertySpec,
        exprs: &[Expr],
    ) -> Self {
        if let [indices, tail @ ..] = exprs
            && let Some((array, Some(prefix))) = index_array_prefix(indices)
        {
            let target = super::resolve::parse_target_arg(tcx, def_id, array);
            let mut args = vec![
                target.clone(),
                PropertyArg::Expr(super::resolve::expr_to_pest(tcx, def_id, prefix)),
            ];
            match tail {
                [] => {}
                [Expr::Index(element)]
                    if super::resolve::parse_target_arg(tcx, def_id, &element.expr) == target =>
                {
                    args.push(PropertyArg::Expr(super::resolve::expr_to_pest(
                        tcx,
                        def_id,
                        &element.index,
                    )));
                }
                _ => {
                    rap_error!("expected an element of the same index array");
                    return Self::new_simple(PropertyKind::Unknown);
                }
            }
            return Self::new_atom(PropertyKind::NonOverlapPrefix, args);
        }
        match exprs {
            [a, b] => {
                let left = super::resolve::parse_target_arg(tcx, def_id, a);
                let right = super::resolve::parse_target_arg(tcx, def_id, b);
                let ta = super::place::parse_expr_into_local_and_ty(tcx, def_id, a)
                    .and_then(|(_, _, ty)| crate::util::mir_utils::pointee_ty(ty));
                let tb = super::place::parse_expr_into_local_and_ty(tcx, def_id, b)
                    .and_then(|(_, _, ty)| crate::util::mir_utils::pointee_ty(ty));
                match (ta, tb) {
                    (Some(ta), Some(tb)) if ta == tb => Self::new_atom(
                        PropertyKind::NonOverlap,
                        vec![left, right, PropertyArg::Ty(ta)],
                    ),
                    (Some(_), Some(_)) => {
                        rap_error!(
                            "NonOverlap(a, b): `a` and `b` have different pointee types; specify `T` explicitly"
                        );
                        Self::new_simple(PropertyKind::Unknown)
                    }
                    _ => Self::new_atom(PropertyKind::NonOverlap, vec![left, right]),
                }
            }
            _ => Self::build_uniform(tcx, def_id, spec, exprs),
        }
    }

    /// Function and loop contracts resolve names in different scopes, then share this atom.
    pub(super) fn from_numeric_predicates(predicates: Vec<NumericPredicate<'tcx>>) -> Self {
        if predicates.is_empty() {
            Self::new_simple(PropertyKind::Unknown)
        } else {
            Self::new_atom(
                PropertyKind::ValidNum,
                vec![PropertyArg::Predicates(predicates)],
            )
        }
    }

    fn new_simple(kind: PropertyKind) -> Self {
        Self::new_atom(kind, Vec::new())
    }

    /// Parse one annotation entry into the properties it denotes.
    ///
    /// Plain entries (`Align(p, T)`, `Owning(p)`, ...) yield one property.
    /// The `any(...)` combinator may expand to several: see [`Self::parse_any`].
    pub(crate) fn parse_list(
        tcx: TyCtxt<'tcx>,
        def_id: DefId,
        name: &str,
        exprs: &[Expr],
    ) -> Vec<Self> {
        // User-defined / compound property macro expansion takes precedence, so
        // `#[rapx::requires(MyTag(...))]` can reference DSL-defined contracts.
        if let Some(props) = super::compound::expand_compound(tcx, def_id, name, exprs) {
            return props;
        }
        let mut props = if name == "any" {
            Self::parse_any(tcx, def_id, exprs)
        } else {
            vec![Self::new(tcx, def_id, name, exprs)]
        };
        for prop in &mut props {
            if let Property::Atom(atom) = prop
                && !atom
                    .args
                    .iter()
                    .any(|arg| matches!(arg, PropertyArg::ForEach(_)))
            {
                for arg in &mut atom.args {
                    if super::place::strip_for_each(arg)
                        && let PropertyArg::Expr(expr) = arg
                    {
                        *arg = PropertyArg::ForEach(expr.clone());
                        break;
                    }
                }
            }
        }
        props
    }

    /// Parse the disjunctive combinator `any(D1, D2, ...)` written in DNF:
    /// `any` means logical OR between disjuncts, and commas inside a
    /// parenthesised disjunct mean logical AND:
    ///
    /// ```text
    /// any(Null(p), (P1(p, ...), P2(p, ...), ...))
    /// any(Trait(T, Copy), Trait(T, TrivialClone), ...)
    /// ```
    ///
    /// A disjunct is either a single property application `P(...)` or a
    /// parenthesised conjunction `(P1(...), ..., Pn(...))`.  Any number (≥ 2)
    /// of disjuncts is accepted; each is expanded into its constituent
    /// properties, producing a single `Property::Or` whose disjuncts are atoms
    /// or `And` nodes.
    fn parse_any(tcx: TyCtxt<'tcx>, def_id: DefId, exprs: &[Expr]) -> Vec<Self> {
        if exprs.len() < 2 {
            rap_error!(
                "any(...) requires at least 2 disjuncts, got {}",
                exprs.len()
            );
            return vec![Self::new_simple(PropertyKind::Unknown)];
        }

        let mut disjuncts: Vec<Vec<(String, Vec<Expr>)>> = Vec::with_capacity(exprs.len());
        for expr in exprs {
            let Some(parts) = Self::disjunct_parts(expr) else {
                rap_error!("any(...) expects tags, comparisons or (P1, P2, ...) groups");
                return vec![Self::new_simple(PropertyKind::Unknown)];
            };
            disjuncts.push(parts);
        }

        let mut or_disjuncts: Vec<Self> = Vec::with_capacity(disjuncts.len());
        for parts in disjuncts {
            let mut conjuncts: Vec<Self> = Vec::new();
            for (name, args) in parts {
                conjuncts.extend(Self::parse_list(tcx, def_id, &name, &args));
            }
            or_disjuncts.push(Self::conjunction(conjuncts));
        }
        vec![Self::new_or(or_disjuncts)]
    }

    /// Split one disjunct into its conjunct calls: a `(P1, P2, ...)` tuple, a
    /// parenthesised single property `(P)`, or a bare property application.
    fn disjunct_parts(expr: &Expr) -> Option<Vec<(String, Vec<Expr>)>> {
        match expr {
            Expr::Tuple(tuple) => tuple.elems.iter().map(Self::call_parts).collect(),
            Expr::Paren(paren) => Self::call_parts(&paren.expr).map(|parts| vec![parts]),
            _ => Self::call_parts(expr).map(|parts| vec![parts]),
        }
    }

    fn call_parts(expr: &Expr) -> Option<(String, Vec<Expr>)> {
        super::syntax::predicate_parts(expr).ok()
    }
}

pub(super) fn index_array_prefix(indices: &Expr) -> Option<(&Expr, Option<&Expr>)> {
    match indices {
        Expr::Index(index)
            if let Expr::Range(range) = index.index.as_ref()
                && range.start.is_none()
                && matches!(range.limits, syn::RangeLimits::HalfOpen(_))
                && let Some(end) = &range.end =>
        {
            Some((index.expr.as_ref(), Some(end.as_ref())))
        }
        Expr::Path(_) => Some((indices, None)),
        _ => None,
    }
}
