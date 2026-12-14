//! Bind function contracts against source parameters. A numeric constant in
//! the general contract IR has no provenance: it could be a literal, a named
//! item resolved in another scope, or bits read from a signed integer.

use super::spec::{Predicate, check_types, comparison};
use crate::contract::attr::is_rapx_named_attr;
use rustc_hir::{BindingMode, ByRef, PatKind, def::DefKind, def_id::DefId};
use rustc_middle::{mir::Local, ty::TyCtxt};
use syn::{Expr, Token, parse::Parser, punctuated::Punctuated};

fn precondition(
    text: &str,
    bind: impl Fn(&str) -> Result<Local, String>,
) -> Result<Predicate, String> {
    let attrs = syn::Attribute::parse_outer
        .parse_str(text)
        .map_err(|e| format!("malformed precondition: {e}"))?;
    let [attr] = attrs.as_slice() else {
        return Err("expected one precondition attribute".into());
    };
    let mut path = attr.path().segments.iter();
    if !matches!((path.next(), path.next(), path.next()), (Some(tool), Some(name), None) if tool.ident == "rapx" && name.ident == "requires")
    {
        return Err("expected a direct rapx::requires attribute".into());
    }
    let args = attr
        .parse_args_with(Punctuated::<Expr, Token![,]>::parse_terminated)
        .map_err(|e| format!("malformed precondition arguments: {e}"))?;
    let mut args = args.iter();
    let Some(first @ Expr::Call(call)) = args.next() else {
        return Err("expected ValidNum precondition".into());
    };
    if !matches!(&*call.func, Expr::Path(path) if path.qself.is_none() && path.path.is_ident("ValidNum"))
    {
        return Err("expected a direct ValidNum precondition".into());
    }
    if let Some(metadata) = args.next() {
        let Expr::Assign(assignment) = metadata else {
            return Err("expected only kind = \"precond\" metadata".into());
        };
        let valid = matches!(&*assignment.left, Expr::Path(path) if path.path.is_ident("kind"))
            && matches!(&*assignment.right, Expr::Lit(lit) if matches!(&lit.lit, syn::Lit::Str(s) if s.value() == "precond"));
        if !valid || args.next().is_some() {
            return Err("expected an unconditional ValidNum precondition".into());
        }
    }
    comparison(first, bind)
}

/// Return all direct scalar preconditions, bound to the formal MIR locals
/// (`_1` is the first argument). A partially understood list cannot certify
/// the matching checkpoint's complete set of obligations.
pub(super) fn declared(tcx: TyCtxt<'_>, def_id: DefId) -> Result<Vec<Predicate>, String> {
    if !matches!(tcx.def_kind(def_id), DefKind::Fn | DefKind::AssocFn) {
        return Err("expected a function with named formal parameters".into());
    }
    let local = def_id
        .as_local()
        .ok_or("no local source for scalar preconditions")?;
    if tcx
        .opt_associated_item(def_id)
        .is_some_and(|item| item.trait_item_def_id().is_some())
    {
        return Err("inherited trait preconditions are unsupported by loop induction".into());
    }
    let source = tcx
        .hir_maybe_body_owned_by(local)
        .ok_or("no local body for scalar preconditions")?;
    let attrs = tcx.hir_attrs(tcx.local_def_id_to_hir_id(local));
    let inputs = tcx
        .fn_sig(def_id)
        .instantiate_identity()
        .skip_binder()
        .inputs();
    if inputs.len() != source.params.len() {
        return Err("unsupported function parameter layout".into());
    }
    let mut predicates = Vec::new();
    for attr in attrs.iter().filter(|a| is_rapx_named_attr(a, "requires")) {
        let text = crate::compat::attribute_to_string(attr);
        let predicate = precondition(&text, |name| {
            let i = source
                .params
                .iter()
                .position(|p| match p.pat.kind {
                    PatKind::Binding(BindingMode(ByRef::No, _), _, ident, None) => {
                        ident.name.as_str() == name && !ident.span.from_expansion()
                    }
                    _ => false,
                })
                .ok_or_else(|| format!("`{name}` is not a direct scalar parameter"))?;
            Ok(Local::from_usize(i + 1))
        })?;
        check_types(tcx, predicate, |local| inputs[local.index() - 1])?;
        predicates.push(predicate);
    }
    Ok(predicates)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn requires_accepts_only_simple_unconditional_numeric_clauses() {
        let parse = |s: &str| {
            precondition(s, |name| {
                (name == "x")
                    .then(|| Local::from_usize(1))
                    .ok_or_else(|| "not a formal".into())
            })
        };
        assert!(parse("#[rapx::requires(ValidNum(x >= -1), kind = \"precond\")]").is_ok());
        for attr in [
            "#[rapx::requires(ValidNum(x == NEG))]",
            "#[rapx::requires(ValidNum(x <= 3), when = ValidNum(x == 0))]",
            "#[rapx::requires(ValidNum(x > 0), kind = \"hazard\")]",
            "#[rapx::requires(ValidNum(x > 0), ValidNum(x < 4))]",
            "#[rapx::requires(foo::ValidNum(x <= 3))]",
        ] {
            assert!(parse(attr).is_err(), "{attr}");
        }
    }
}
