//! Source annotations on Rust `while`, `loop` and `for` expressions.
//!
//! `rapx::loops::entry` holds at the loop head on first entry and on every
//! backedge. `rapx::loops::exits` gives the default postconditions. With the
//! `exits()` marker, `rapx::loops::exit` on a break replaces that default
//! for its exit. The older spellings `invariant` and `ensures` are aliases.
//! Numeric operands are names or unsuffixed integer literals.
//! At the head, `i` in `for i in lo..hi` denotes `Range.start`; `i` in
//! `for (i, x) in xs.iter().enumerate()` denotes `Enumerate.count`. The body
//! receives a separate local on `Some`. Numeric range invariants can be assumed
//! locally during symbolic replay. Supported loops can assume numeric facts and
//! initialized prefixes at an arbitrary iteration or on a summarized exit.
//! No clause is a function precondition.

mod bind;
pub(crate) use bind::{CollectedLoops, LoopIndex, collect};

use super::{ContractExpr, Property, PropertyArg};
use crate::compat::FxHashMap;
use rustc_middle::mir::BasicBlock;
use rustc_span::Span;

use syn::{
    Attribute, Expr, Lit, MacroDelimiter, Meta, Token, parse::Parser, punctuated::Punctuated,
};

/// Local to one MIR body. All clauses at a head share the same binding context.
pub(crate) type LoopAnnotations<'tcx> = FxHashMap<BasicBlock, Vec<LoopAnnotation<'tcx>>>;

#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub(crate) enum LoopAnnotationKind {
    RemovedRequires,
    Invariant,
    Ensures,
    EnsuresExits,
    EnsuresExit,
}

impl std::fmt::Display for LoopAnnotationKind {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(match self {
            Self::RemovedRequires => "requires",
            Self::Invariant => "invariant",
            Self::Ensures => "ensures",
            Self::EnsuresExits => "exits",
            Self::EnsuresExit => "exit",
        })
    }
}

/// One source attribute. Its kind determines when its properties apply.
/// These properties never enter the function's caller requirements.
#[derive(Clone, Debug)]
pub(crate) struct LoopAnnotation<'tcx> {
    pub span: Span,
    pub name: LoopAnnotationKind,
    /// Source extent used to identify the loop's normal exits.
    pub loop_span: Option<Span>,
    pub break_span: Option<Span>,
    pub properties: Vec<Property<'tcx>>,
}

impl LoopAnnotation<'_> {
    /// Substitute the selected array length without touching other const parameters.
    pub(crate) fn bind_length(&mut self, index: u32, length: usize) {
        let bind = |expr: &mut ContractExpr<'_>| {
            if matches!(expr, ContractExpr::ConstParam { index: i, .. } if *i == index) {
                *expr = ContractExpr::Const(length as u128);
            }
        };
        for property in &mut self.properties {
            let Property::Atom(atom) = property else {
                continue;
            };
            for arg in &mut atom.args {
                match arg {
                    PropertyArg::Expr(expr) => bind(expr),
                    PropertyArg::Predicates(predicates) => {
                        for predicate in predicates {
                            bind(&mut predicate.lhs);
                            bind(&mut predicate.rhs);
                        }
                    }
                    _ => {}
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

fn integer_literal<'tcx>(expr: &Expr) -> Result<ContractExpr<'tcx>, String> {
    let (literal, negative) = match expr {
        Expr::Unary(u) if matches!(u.op, syn::UnOp::Neg(_)) => (unparen(&u.expr), true),
        _ => (expr, false),
    };
    let Expr::Lit(syn::ExprLit {
        lit: Lit::Int(n), ..
    }) = literal
    else {
        return Err("expected a name or an unsuffixed integer literal".into());
    };
    if !n.suffix().is_empty() {
        return Err("expected an unsuffixed integer literal".into());
    }
    let value = ContractExpr::Const(n.base10_parse().map_err(|e| e.to_string())?);
    Ok(if negative {
        ContractExpr::Unary {
            op: super::UnaryOp::Neg,
            expr: Box::new(value),
        }
    } else {
        value
    })
}

fn read_clause(text: &str) -> Option<(LoopAnnotationKind, syn::Result<Vec<Expr>>)> {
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
        "requires" => {
            return Some((
                LoopAnnotationKind::RemovedRequires,
                Err(syn::Error::new_spanned(
                    attr,
                    "loop requires was removed; entry applies at every visit to the loop head",
                )),
            ));
        }
        "invariant" | "entry" => LoopAnnotationKind::Invariant,
        "ensures" | "exits" => LoopAnnotationKind::Ensures,
        "exit" => LoopAnnotationKind::EnsuresExit,
        _ => return None,
    };
    if clause.ident == "exits"
        && matches!(&attr.meta, Meta::List(list)
            if matches!(list.delimiter, MacroDelimiter::Paren(_)) && list.tokens.is_empty())
    {
        return Some((LoopAnnotationKind::EnsuresExits, Ok(Vec::new())));
    }
    let terms = parse_predicates(&attr);
    if name == LoopAnnotationKind::Ensures
        && matches!(terms.as_deref(), Ok([Expr::Path(path)]) if path.qself.is_none() && path.path.is_ident("exits"))
    {
        return Some((LoopAnnotationKind::EnsuresExits, Ok(Vec::new())));
    }
    Some((name, terms))
}

fn parse_predicates(attr: &Attribute) -> syn::Result<Vec<Expr>> {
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
    Ok(terms.into_iter().collect())
}
