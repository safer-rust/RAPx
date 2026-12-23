//! Source syntax for loop invariants, normal exits and annotated breaks.
use crate::syntax::{memory_args, unparen};
use syn::{Attribute, Expr, MacroDelimiter, Meta, Token, punctuated::Punctuated};

#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub enum LoopAnnotationKind {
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

/// Return `None` for unrelated attributes and a diagnostic for an invalid loop clause.
pub fn read_clause(text: &str) -> Option<(LoopAnnotationKind, syn::Result<Vec<LoopTerm>>)> {
    let (name, attr) = super::syntax::scoped_attribute(text, &["loops"]).ok()??;
    let name = match name.as_str() {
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
    Some((name, parse_predicates(&attr, name)))
}

/// A memory read is an operand. Only the equality is a predicate.
pub struct MemoryRange {
    pub pointer: Expr,
    pub start: Expr,
    pub end: Expr,
}

impl MemoryRange {
    fn parse(expr: &Expr) -> syn::Result<Box<Self>> {
        let args = memory_args(expr);
        let Some([ptr, range]) = args.as_deref() else {
            return Err(syn::Error::new_spanned(
                expr,
                "expected mem(pointer, start..end)",
            ));
        };
        let Expr::Range(range) = unparen(range) else {
            return Err(syn::Error::new_spanned(
                expr,
                "expected a half-open mem range",
            ));
        };
        let (Some(start), Some(end), syn::RangeLimits::HalfOpen(_)) =
            (&range.start, &range.end, &range.limits)
        else {
            return Err(syn::Error::new_spanned(
                expr,
                "expected mem(pointer, start..end)",
            ));
        };
        Ok(Box::new(Self {
            pointer: (*ptr).clone(),
            start: *start.clone(),
            end: *end.clone(),
        }))
    }
}

pub enum LoopTerm {
    Predicate(Expr),
    EntryEquality {
        current: Box<MemoryRange>,
        entry: Box<MemoryRange>,
    },
}

impl syn::parse::Parse for LoopTerm {
    fn parse(input: syn::parse::ParseStream<'_>) -> syn::Result<Self> {
        let expr: Expr = input.parse()?;
        if !input.peek(Token![@]) {
            crate::syntax::reject_bare_operation(&expr)?;
            return Ok(Self::Predicate(expr));
        }
        input.parse::<Token![@]>()?;
        let label: syn::Ident = input.parse()?;
        if label != "loop_entry" {
            return Err(syn::Error::new(label.span(), "expected @loop_entry"));
        }
        let Expr::Binary(cmp) = unparen(&expr) else {
            return Err(syn::Error::new_spanned(
                expr,
                "expected a mem equality before @loop_entry",
            ));
        };
        if !matches!(cmp.op, syn::BinOp::Eq(_)) {
            return Err(syn::Error::new_spanned(
                expr,
                "expected a mem equality before @loop_entry",
            ));
        }
        Ok(Self::EntryEquality {
            current: MemoryRange::parse(&cmp.left)?,
            entry: MemoryRange::parse(&cmp.right)?,
        })
    }
}

fn parse_predicates(attr: &Attribute, kind: LoopAnnotationKind) -> syn::Result<Vec<LoopTerm>> {
    let allow_empty = matches!(
        kind,
        LoopAnnotationKind::Invariant | LoopAnnotationKind::BreakExit
    );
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
    if kind != LoopAnnotationKind::Invariant
        && terms
            .iter()
            .any(|t| matches!(t, LoopTerm::EntryEquality { .. }))
    {
        return Err(syn::Error::new_spanned(
            attr,
            "@loop_entry requires a mem equality in a loop invariant",
        ));
    }
    Ok(terms.into_iter().collect())
}
