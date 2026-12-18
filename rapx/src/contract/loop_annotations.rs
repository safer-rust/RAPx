//! Source annotations on Rust `while`, `loop` and integer range `for` expressions.
//!
//! `rapx::loops::requires` describes the first entry, `rapx::loops::invariant`
//! the loop head on entry and on each backedge, and `rapx::loops::ensures`
//! normal exits including `break`. Each takes one or more comparisons, as in
//! `#[rapx::loops::invariant(i <= limit, ValidNum(value == i))]`.
//! The operators are `==`, `!=`, `<`, `<=`, `>`, and `>=`; operands are names
//! or unsuffixed integer literals. Bindings are metadata, never assumptions.
//! For `for i in lo..hi`, the head value of `i` is the iterator's `start`
//! before `next`. The body receives a separate local only on `Some`.

mod bind;
pub(crate) use bind::{CollectedLoops, collect};

use super::{ContractExpr, Property, PropertyArg};
use crate::compat::FxHashMap;
use rustc_middle::mir::BasicBlock;
use rustc_span::Span;

use syn::{
    Attribute, Expr, ExprBinary, Lit, MacroDelimiter, Meta, Token, parse::Parser,
    punctuated::Punctuated,
};

/// Local to one MIR body. All clauses at a head share the same binding context.
pub(crate) type LoopAnnotations<'tcx> = FxHashMap<BasicBlock, Vec<LoopAnnotation<'tcx>>>;

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum LoopAnnotationKind {
    Requires,
    Invariant,
    Ensures,
}

impl std::fmt::Display for LoopAnnotationKind {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(match self {
            Self::Requires => "requires",
            Self::Invariant => "invariant",
            Self::Ensures => "ensures",
        })
    }
}

/// One source attribute. Its kind determines when its properties apply.
/// These properties never enter the function's caller requirements.
#[derive(Clone, Debug)]
pub(crate) struct LoopAnnotation<'tcx> {
    pub span: Span,
    pub name: LoopAnnotationKind,
    pub properties: Vec<Property<'tcx>>,
}

impl LoopAnnotation<'_> {
    /// The loop grammar currently admits only comparisons of names and literals.
    /// Substitute the selected array length without touching other const parameters.
    pub(crate) fn bind_length(&mut self, index: u32, length: usize) {
        for property in &mut self.properties {
            let Property::Atom(atom) = property else {
                continue;
            };
            let [PropertyArg::Predicates(predicates)] = atom.args.as_mut_slice() else {
                continue;
            };
            for predicate in predicates {
                for operand in [&mut predicate.lhs, &mut predicate.rhs] {
                    if matches!(operand, ContractExpr::ConstParam { index: i, .. } if *i == index) {
                        *operand = ContractExpr::Const(length as u128);
                    }
                }
            }
        }
    }
}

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

fn read_clause(text: &str) -> Option<(LoopAnnotationKind, syn::Result<Vec<ExprBinary>>)> {
    let attr = super::attr::parse_outer_attr.parse_str(text).ok()?;
    let mut path = attr.path().segments.iter();
    let (Some(tool), Some(scope), Some(clause), None) =
        (path.next(), path.next(), path.next(), path.next())
    else {
        return None;
    };
    if tool.ident != "rapx" || scope.ident != "loops" {
        return None;
    }
    let name = match clause.ident.to_string().as_str() {
        "requires" => LoopAnnotationKind::Requires,
        "invariant" => LoopAnnotationKind::Invariant,
        "ensures" => LoopAnnotationKind::Ensures,
        _ => return None,
    };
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
