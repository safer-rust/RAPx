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

use crate::ir::ContractExpr;
use syn::Lit;
pub fn integer_literal<T, D>(expr: &Expr) -> Result<ContractExpr<T, D>, String> {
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
            op: crate::expression::UnaryOp::Neg,
            expr: Box::new(value),
        }
    } else {
        value
    })
}

use crate::expression::BinOp;
pub fn bind_comparison_operand<T, D>(
    expr: &Expr,
    bind_integer: &impl Fn(&Expr) -> Result<ContractExpr<T, D>, String>,
) -> Result<ContractExpr<T, D>, String> {
    let expr = unparen(expr);
    if let Expr::Binary(binary) = expr
        && let Some(op) = match binary.op {
            syn::BinOp::Add(_) => Some(BinOp::Add),
            syn::BinOp::Sub(_) => Some(BinOp::Sub),
            _ => None,
        }
    {
        return Ok(ContractExpr::Binary {
            op,
            lhs: Box::new(bind_comparison_operand(&binary.left, bind_integer)?),
            rhs: Box::new(bind_comparison_operand(&binary.right, bind_integer)?),
        });
    }
    bind_integer(expr)
}

pub fn identifier(expr: &Expr) -> Result<String, String> {
    if let Expr::Path(path) = unparen(expr)
        && path.qself.is_none()
        && let Some(name) = path.path.get_ident()
    {
        return Ok(name.to_string());
    }
    Err("expected a name".into())
}

use crate::PropertyKind;

/// Syntactic forms supported at a loop head. The host resolves all operands
/// relative to the loop's scope and checks that their actual types agree.
pub enum Predicate<'a> {
    Comparison(&'a Expr),
    Pointer {
        kind: PropertyKind,
        target: &'a Expr,
        other: Option<&'a Expr>,
        pointee: Option<&'a Expr>,
        count: Option<&'a Expr>,
    },
    Indices {
        array: &'a Expr,
        length: &'a Expr,
        prefix: Option<&'a Expr>,
    },
    Prefix {
        array: &'a Expr,
        count: &'a Expr,
        other: Option<&'a syn::ExprIndex>,
    },
    Init {
        target: &'a Expr,
        ty: &'a Expr,
        count: &'a Expr,
    },
}

pub fn predicate(term: &Expr, site: LoopAnnotationKind) -> Result<Predicate<'_>, String> {
    use PropertyKind as K;
    let Expr::Call(call) = unparen(term) else {
        return Ok(Predicate::Comparison(term));
    };
    let tag = identifier(&call.func)?;
    let args = call.args.iter().collect::<Vec<_>>();
    let args = args.as_slice();
    let kind = crate::spec::find_spec(&tag).map(|spec| spec.kind);
    match kind {
        Some(K::ValidNum) if args.len() == 1 => Ok(Predicate::Comparison(args[0])),
        Some(
            kind @ (K::Align | K::Allocated | K::Typed | K::Owning | K::Alias | K::NonOverlap),
        ) if site == LoopAnnotationKind::Invariant
            && (kind != K::NonOverlap || args.len() == 4) =>
        {
            let (target, other, pointee, count) = match (kind, args) {
                (K::Align | K::Typed, [target, ty]) => (*target, None, Some(*ty), None),
                (K::Allocated, [target, ty, count]) => (*target, None, Some(*ty), Some(*count)),
                (K::Owning | K::Alias, [target]) => (*target, None, None, None),
                (K::NonOverlap, [first, second, ty, count]) => {
                    (*first, Some(*second), Some(*ty), Some(*count))
                }
                _ => return Err(format!("wrong arguments for loop invariant {tag}")),
            };
            Ok(Predicate::Pointer {
                kind,
                target,
                other,
                pointee,
                count,
            })
        }
        Some(K::IndicesInBound) => {
            let [array, length] = args else {
                return Err("expected IndicesInBound(indices, len)".into());
            };
            let (array, prefix) = crate::bind::index_array_prefix(array)
                .ok_or("expected an index array or a half-open prefix")?;
            Ok(Predicate::Indices {
                array,
                length,
                prefix,
            })
        }
        Some(K::NonOverlap) => {
            let [first, tail @ ..] = args else {
                return Err("expected NonOverlap(indices[..count])".into());
            };
            let Some((array, Some(count))) = crate::bind::index_array_prefix(first) else {
                return Err("expected an index array prefix in NonOverlap".into());
            };
            let other = match tail {
                [] => None,
                [Expr::Index(element)] => Some(element),
                _ => return Err("expected an element of the same index array".into()),
            };
            Ok(Predicate::Prefix {
                array,
                count,
                other,
            })
        }
        Some(K::Init) => {
            let [target, ty, count] = args else {
                return Err("expected Init(target, type, count)".into());
            };
            Ok(Predicate::Init { target, ty, count })
        }
        _ => Err("expected an integer comparison or Init(target, type, count)".into()),
    }
}
