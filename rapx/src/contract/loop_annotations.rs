//! Source annotations on Rust `while` and `loop` expressions.
//!
//! `loop_requires` describes the first entry, `loop_invariant` the loop head
//! (first entry and backedges), and `loop_ensures` normal exits including
//! `break`. Each takes one or more comma-separated comparisons, for example
//! `#[rapx::loop_invariant(i <= limit, ValidNum(value == i))]`.
//! The operators are `==`, `!=`, `<`, `<=`, `>`, and `>=`; operands are names
//! or unsuffixed integer literals. This pass reads syntax
//! for `cargo rapx verify --debug-contracts`; it does not resolve or prove it.

use syn::{
    Attribute, BinOp, Expr, ExprBinary, Lit, MacroDelimiter, Meta, Token, parse::Parser,
    punctuated::Punctuated,
};

fn unparen(mut expr: &Expr) -> &Expr {
    while let Expr::Paren(p) = expr {
        expr = &p.expr;
    }
    expr
}

fn check_operand(expr: &Expr) -> syn::Result<()> {
    let operand = unparen(expr);
    if matches!(operand, Expr::Path(p) if p.qself.is_none() && p.path.get_ident().is_some()) {
        return Ok(());
    }
    let literal = match operand {
        Expr::Unary(u) if matches!(u.op, syn::UnOp::Neg(_)) => unparen(&u.expr),
        _ => operand,
    };
    if matches!(literal, Expr::Lit(lit) if matches!(&lit.lit, Lit::Int(i) if i.suffix().is_empty()))
    {
        return Ok(());
    }
    Err(syn::Error::new_spanned(
        expr,
        "expected a name or an unsuffixed integer literal",
    ))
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
    if !matches!(
        binary.op,
        BinOp::Eq(_) | BinOp::Ne(_) | BinOp::Lt(_) | BinOp::Le(_) | BinOp::Gt(_) | BinOp::Ge(_)
    ) {
        return Err(syn::Error::new_spanned(
            binary.op,
            "expected a comparison operator",
        ));
    }
    check_operand(&binary.left)?;
    check_operand(&binary.right)?;
    Ok(binary.clone())
}

pub(crate) fn read_clause(text: &str) -> Option<(String, syn::Result<Vec<ExprBinary>>)> {
    let attr = super::attr::parse_outer_attr.parse_str(text).ok()?;
    let mut path = attr.path().segments.iter();
    let (Some(tool), Some(clause), None) = (path.next(), path.next(), path.next()) else {
        return None;
    };
    let name = clause.ident.to_string();
    if tool.ident != "rapx"
        || !matches!(
            name.as_str(),
            "loop_requires" | "loop_invariant" | "loop_ensures"
        )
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
