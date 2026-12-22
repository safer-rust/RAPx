//! Source annotations on Rust `while`, `loop` and `for` expressions.
//!
//! `rapx::loops::invariant` holds at the loop head on first entry and on every
//! backedge. The verifier can derive facts for a normal loop exit.
//! An empty `invariant()` requests pointer induction without supplying facts.
//! Reclaiming a cursor requires proof that later targets survive the release.
//! `rapx::loops::ensures` adds an explicit obligation at every normal exit.
//! `rapx::loops::exit` replaces that obligation at an annotated break.
//! Numeric comparisons also allow sums of names and unsuffixed integer literals.
//! At the head, `i` in `for i in lo..hi` denotes `Range.start`; `i` in
//! `for (i, x) in xs.iter().enumerate()` denotes `Enumerate.count`. The body
//! receives a separate local on `Some`. Numeric range invariants can be assumed
//! locally during symbolic replay. Supported loops can assume numeric facts and
//! initialized prefixes at an arbitrary iteration or on a summarized exit.
//! `Mem(x, lo..hi) == Mem(y, lo..hi)@loop_entry` compares current chunks
//! with memory before the first iteration of this loop. Bounds are evaluated
//! at the current head. For `0..n`, bounds may be zero, the cursor or n.
//! The proof replays whole-chunk transfers between two disjoint ranges.
//! A caller can use the exchange summary only if both directions follow
//! from the proved equalities at exhaustion.
//! Pointer invariants use ordinary MIR replay at the first visit. A checked
//! write footprint or complete backedge replay can establish preservation.
//! Pointer obligations do not supply assumptions about an abstract heap.
//! No clause is a function precondition.

#[cfg(not(rapx_ty_kind_ref))]
use crate::compat::TyKindRef as _;

mod bind;
pub(crate) use bind::{CollectedLoops, LoopIndex, collect};

pub(crate) fn local_init_array(
    ty: rustc_middle::ty::Ty<'_>,
) -> Option<(rustc_middle::ty::Ty<'_>, rustc_middle::ty::Const<'_>)> {
    use rustc_middle::ty::TyKind;

    let TyKind::Adt(def, args) = ty.kind() else {
        return None;
    };
    if !crate::def_ids::type_ids::is_maybe_uninit_type(def.did()) {
        return None;
    }
    let TyKind::Array(element, length) = args.type_at(0).kind_ref() else {
        return None;
    };
    Some((*element, *length))
}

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
    Exit,
    BreakExit,
    Unsupported,
}

impl std::fmt::Display for LoopAnnotationKind {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(match self {
            Self::RemovedRequires => "requires",
            Self::Invariant => "invariant",
            Self::Exit => "loop exit",
            Self::BreakExit => "exit",
            Self::Unsupported => "unsupported loop annotation",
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
    /// Source span of the break that completes this loop.
    pub break_span: Option<Span>,
    pub properties: Vec<Property<'tcx>>,
}

impl LoopAnnotation<'_> {
    /// Substitute the selected array length without touching other const parameters.
    pub(crate) fn bind_length(&mut self, index: u32, length: usize) {
        self.rewrite_lengths(&mut |param| (param == index).then_some(length));
    }

    pub(crate) fn uses_length(&self, index: u32) -> bool {
        let mut used = false;
        self.clone().rewrite_lengths(&mut |param| {
            used |= index == param;
            None
        });
        used
    }

    fn rewrite_lengths(&mut self, resolve: &mut impl FnMut(u32) -> Option<usize>) {
        fn bind(expr: &mut ContractExpr<'_>, resolve: &mut impl FnMut(u32) -> Option<usize>) {
            match expr {
                ContractExpr::ConstParam { index, .. } => {
                    if let Some(length) = resolve(*index) {
                        *expr = ContractExpr::Const(length as u128);
                    }
                }
                ContractExpr::Binary { lhs, rhs, .. } => {
                    bind(lhs, resolve);
                    bind(rhs, resolve);
                }
                _ => {}
            }
        }
        for property in &mut self.properties {
            let Property::Atom(atom) = property else {
                continue;
            };
            for arg in &mut atom.args {
                match arg {
                    PropertyArg::Expr(expr) => bind(expr, resolve),
                    PropertyArg::Predicates(predicates) => {
                        for predicate in predicates {
                            bind(&mut predicate.lhs, resolve);
                            bind(&mut predicate.rhs, resolve);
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

fn read_clause(text: &str) -> Option<(LoopAnnotationKind, syn::Result<Vec<LoopTerm>>)> {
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
                    "loop requires was removed; invariant applies at every visit to the loop head",
                )),
            ));
        }
        "invariant" => LoopAnnotationKind::Invariant,
        "ensures" => LoopAnnotationKind::Exit,
        "exit" => LoopAnnotationKind::BreakExit,
        _ => {
            return Some((
                LoopAnnotationKind::Unsupported,
                Err(syn::Error::new_spanned(
                    attr,
                    "expected rapx::loops::invariant, rapx::loops::ensures or rapx::loops::exit",
                )),
            ));
        }
    };
    Some((
        name,
        parse_predicates(
            &attr,
            matches!(
                name,
                LoopAnnotationKind::Invariant | LoopAnnotationKind::BreakExit
            ),
        ),
    ))
}

struct LoopTerm {
    expr: Expr,
    loop_entry: bool,
}

impl syn::parse::Parse for LoopTerm {
    fn parse(input: syn::parse::ParseStream<'_>) -> syn::Result<Self> {
        let expr = input.parse()?;
        let loop_entry = input.peek(Token![@]);
        if loop_entry {
            input.parse::<Token![@]>()?;
            let label: syn::Ident = input.parse()?;
            if label != "loop_entry" {
                return Err(syn::Error::new(label.span(), "expected @loop_entry"));
            }
        }
        Ok(Self { expr, loop_entry })
    }
}

fn parse_predicates(attr: &Attribute, allow_empty: bool) -> syn::Result<Vec<LoopTerm>> {
    if !matches!(&attr.meta, Meta::List(list) if matches!(list.delimiter, MacroDelimiter::Paren(_)))
    {
        return Err(syn::Error::new_spanned(
            attr,
            "expected a parenthesized list of loop predicates",
        ));
    }
    let terms = attr.parse_args_with(Punctuated::<LoopTerm, Token![,]>::parse_terminated)?;
    if terms.is_empty() && !allow_empty {
        return Err(syn::Error::new_spanned(
            attr,
            "expected at least one loop predicate",
        ));
    }
    Ok(terms.into_iter().collect())
}
