//! Source annotations on Rust `while`, `loop` and integer range `for` expressions.
//!
//! Rust requires the raw identifier `r#loop` for the `loop` namespace.
//! `rapx::r#loop::requires` describes the first entry, `rapx::r#loop::invariant`
//! the loop head (first entry and backedges), and `rapx::r#loop::ensures` normal exits including
//! `break`. Each takes one or more comma-separated comparisons, for example
//! `#[rapx::r#loop::invariant(i <= limit, ValidNum(value == i))]`.
//! The operators are `==`, `!=`, `<`, `<=`, `>`, and `>=`; operands are names
//! or unsuffixed integer literals. Bindings are metadata, never assumptions.
//! For `for i in lo..hi`, the head value of `i` is the iterator's `start`
//! before `next`. The body receives a separate local only on `Some`.

mod bind;
pub(crate) use bind::{LoopAnnotation, collect};

use syn::{
    Attribute, Expr, ExprBinary, Lit, MacroDelimiter, Meta, Token, ext::IdentExt, parse::Parser,
    punctuated::Punctuated,
};

fn unparen(mut expr: &Expr) -> &Expr {
    while let Expr::Paren(p) = expr {
        expr = &p.expr;
    }
    expr
}

fn integer_literal<'tcx>(operand: &Expr) -> syn::Result<super::ContractExpr<'tcx>> {
    let (literal, negative) = match operand {
        Expr::Unary(u) if matches!(u.op, syn::UnOp::Neg(_)) => (unparen(&u.expr), true),
        _ => (operand, false),
    };
    let Expr::Lit(syn::ExprLit {
        lit: Lit::Int(n), ..
    }) = literal
    else {
        return Err(syn::Error::new_spanned(
            operand,
            "expected a name or an unsuffixed integer literal",
        ));
    };
    if !n.suffix().is_empty() {
        return Err(syn::Error::new_spanned(
            n,
            "expected an unsuffixed integer literal",
        ));
    }
    let value = super::ContractExpr::Const(n.base10_parse()?);
    Ok(if negative {
        super::ContractExpr::Unary {
            op: super::UnaryOp::Neg,
            expr: Box::new(value),
        }
    } else {
        value
    })
}

fn comparison(expr: &Expr) -> syn::Result<ExprBinary> {
    let mut expr = unparen(expr);
    if let Expr::Call(call) = expr
        && let Expr::Path(path) = &*call.func
        && path.qself.is_none()
        && path.path.is_ident("ValidNum")
        && call.args.len() == 1
    {
        expr = unparen(&call.args[0]);
    }
    let Expr::Binary(binary) = expr else {
        return Err(syn::Error::new_spanned(
            expr,
            "expected an integer comparison",
        ));
    };
    if super::resolve::comparison_op(&binary.op).is_none() {
        return Err(syn::Error::new_spanned(
            binary.op,
            "expected a comparison operator",
        ));
    }
    Ok(binary.clone())
}

fn read_clause(text: &str) -> Option<(String, syn::Result<Vec<ExprBinary>>)> {
    let attr = super::attr::parse_outer_attr.parse_str(text).ok()?;
    let mut path = attr.path().segments.iter();
    let (Some(tool), Some(scope), Some(clause), None) =
        (path.next(), path.next(), path.next(), path.next())
    else {
        return None;
    };
    let name = clause.ident.to_string();
    if tool.ident != "rapx"
        || scope.ident.unraw() != "loop"
        || !matches!(name.as_str(), "requires" | "invariant" | "ensures")
    {
        return None;
    }
    Some((name, parse_predicates(&attr)))
}

fn parse_predicates(attr: &Attribute) -> syn::Result<Vec<ExprBinary>> {
    if !matches!(&attr.meta, Meta::List(list) if matches!(list.delimiter, MacroDelimiter::Paren(_)))
    {
        return Err(syn::Error::new_spanned(
            attr,
            "expected a parenthesized list of loop predicates",
        ));
    }
    let terms = attr.parse_args_with(Punctuated::<Expr, Token![,]>::parse_terminated)?;
    if terms.is_empty() {
        return Err(syn::Error::new_spanned(
            attr,
            "expected at least one loop predicate",
        ));
    }
    terms.iter().map(comparison).collect()
}
