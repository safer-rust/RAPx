//! Parsing utilities for RAPx contract attributes.
//!
//! Parses raw `#[rapx::<name>(...)]` attributes (`requires` / `invariant` /
//! `ensures`) and the scoped paths of loop annotations.
//!
//! The supported shape is:
//!
//! ```text
//! #[rapx::<name>(property_call if condition, kind = "...")]
//! ```
//!
//! where `kind = "..."` (a string literal) applies to the property in the same
//! attribute. `if ...` is only valid in `ensures`: the property is promised
//! if an entry property holds or a boolean return value matches.

pub mod compound;
pub mod expression;
pub mod loops;

use syn::{
    Expr, Lit, Result as SynResult, Token, Type,
    parse::{Parse, ParseStream},
};

use quote::ToTokens;

/// The raw syntactic form of a property call `tag(arg0, arg1, ...)` parsed
/// from an attribute — the *unevaluated* stage, before semantic resolution
/// into a bound property.
#[derive(Debug, Clone)]
pub struct AttrProperty {
    /// The property name extracted from the call target.
    pub tag: String,
    /// The positional arguments passed to the property call.
    pub args: Vec<Expr>,
    /// Optional `kind` metadata associated with this property.
    pub kind: Option<String>,
    /// Optional premise from `if ...` in an `ensures` attribute.
    pub condition: Option<Condition>,
}

#[derive(Debug, Clone)]
pub enum Condition<P = Box<AttrProperty>> {
    Entry(P),
    Return(bool),
}

/// Both JSON and attribute guards accept the same boolean return expressions.
pub struct ReturnGuard(pub bool);

impl Parse for ReturnGuard {
    fn parse(input: ParseStream<'_>) -> SynResult<Self> {
        let negated = input.parse::<Option<Token![!]>>()?.is_some();
        input.parse::<Token![return]>()?;
        if input.peek(Token![==]) {
            input.parse::<Token![==]>()?;
        } else if input.peek(Token![=]) {
            input.parse::<Token![=]>()?;
        } else {
            return Ok(Self(!negated));
        }
        Ok(Self(input.parse::<syn::LitBool>()?.value != negated))
    }
}

impl Parse for AttrProperty {
    /// Parse a single property item from an attribute argument list.
    ///
    /// Supported forms:
    /// - `NonNull(x)`
    /// - `NonNull(x), kind = "precond"`
    /// - `Align(return, T) if Align(p, T)`
    fn parse(input: ParseStream<'_>) -> SynResult<Self> {
        let mut property = parse_property_head(input)?;

        if input.peek(Token![if]) {
            input.parse::<Token![if]>()?;
            property.condition = Some(if input.peek(Token![return]) || input.peek(Token![!]) {
                Condition::Return(input.parse::<ReturnGuard>()?.0)
            } else {
                Condition::Entry(Box::new(parse_property_head(input)?))
            });
        }
        while input.peek(Token![,]) {
            let fork = input.fork();
            let _: Token![,] = fork.parse()?;
            if !(fork.peek(syn::Ident) && fork.peek2(Token![=])) {
                break;
            }
            let _: Token![,] = input.parse()?;
            let ident: syn::Ident = input.parse()?;
            let _: Token![=] = input.parse()?;

            if ident == "kind" {
                if property.kind.is_some() {
                    return Err(syn::Error::new(ident.span(), "duplicate RAPx kind"));
                }
                let value: Expr = input.parse()?;
                if let Expr::Lit(ref expr_lit) = value
                    && let Lit::Str(ref kind) = expr_lit.lit
                {
                    property.kind = Some(kind.value());
                } else {
                    return Err(syn::Error::new_spanned(
                        value,
                        "RAPx attribute kind must be a string literal",
                    ));
                }
            } else {
                return Err(syn::Error::new(
                    ident.span(),
                    "unsupported named RAPx attribute argument",
                ));
            }
        }

        Ok(property)
    }
}

pub fn parse_outer_attr(input: ParseStream<'_>) -> SynResult<syn::Attribute> {
    input
        .call(syn::Attribute::parse_outer)?
        .into_iter()
        .next()
        .ok_or_else(|| input.error("expected an outer attribute"))
}

/// Parse the common tool path before binding operands in the function or loop scope.
pub fn scoped_attribute(text: &str, scope: &[&str]) -> SynResult<Option<(String, syn::Attribute)>> {
    let attr = syn::parse::Parser::parse_str(parse_outer_attr, text)?;
    let mut segments = attr.path().segments.iter();
    for expected in std::iter::once("rapx").chain(scope.iter().copied()) {
        if segments.next().is_none_or(|s| s.ident != expected) {
            return Ok(None);
        }
    }
    match (segments.next(), segments.next()) {
        (Some(name), None) => Ok(Some((name.ident.to_string(), attr))),
        _ => Ok(None),
    }
}

/// Both function and trait declarations use the same property grammar.
pub fn parse_rapx_attr(attr_str: &str, expected_name: &str) -> SynResult<Option<AttrProperty>> {
    let Some((name, attr)) = scoped_attribute(&strip_lifetime_ticks(attr_str), &[])? else {
        return Ok(None);
    };
    if name != expected_name || !matches!(attr.meta, syn::Meta::List(_)) {
        return Ok(None);
    }
    attr.parse_args::<AttrProperty>().map(Some)
}

pub fn unparen(mut expr: &Expr) -> &Expr {
    while let Expr::Paren(p) = expr {
        expr = &p.expr;
    }
    expr
}

fn call(expr: &Expr) -> Option<(&syn::Ident, &syn::ExprCall)> {
    let Expr::Call(c) = unparen(expr) else {
        return None;
    };
    let Expr::Path(path) = unparen(&c.func) else {
        return None;
    };
    if path.qself.is_some() {
        return None;
    }
    Some((path.path.get_ident()?, c))
}

pub(crate) fn memory_args(expr: &Expr) -> Option<Vec<&Expr>> {
    let (name, c) = call(expr)?;
    (name == "mem").then(|| c.args.iter().collect())
}

pub(crate) fn reject_bare_operation(expr: &Expr) -> SynResult<()> {
    if let Some((name, _)) = call(expr)
        && matches!(
            name.to_string().as_str(),
            "mem" | "addr" | "align_of" | "size_of" | "len" | "iter" | "unwrap_if_some" | "deref"
        )
    {
        return Err(syn::Error::new(
            name.span(),
            "expected a predicate, found a value operation",
        ));
    }
    Ok(())
}

/// Match inline comparisons to registered address predicates. Numeric comparisons
/// use the same operand binder as an explicit ValidNum call.
fn inline_comparison(expr: &Expr) -> SynResult<Option<AttrProperty>> {
    use crate::predicate::{AddressPredicate, Comparison};
    let expr = unparen(expr);
    let Expr::Binary(binary) = expr else {
        return Ok(None);
    };
    if crate::numeric::RelOp::from_binary(&binary.op).is_none() {
        return Ok(None);
    }
    let property = |tag: &str, args| {
        Some(AttrProperty {
            tag: tag.to_owned(),
            args,
            kind: None,
            condition: None,
        })
    };
    if matches!(binary.op, syn::BinOp::Eq(_))
        && let Some((name, size)) = call(&binary.left)
        && name == "size_of"
    {
        if size.args.len() != 1 {
            return Err(syn::Error::new_spanned(size, "expected size_of(T)"));
        }
        // Parentheses keep an expression named `sized` distinct from the keyword.
        let rhs = &binary.right;
        let bytes = if matches!(unparen(rhs), Expr::Path(p) if p.path.is_ident("sized")) {
            syn::parse_quote!((#rhs))
        } else {
            *rhs.clone()
        };
        return Ok(property("Size", vec![size.args[0].clone(), bytes]));
    }
    let (address, alignment) = match unparen(&binary.left) {
        Expr::Binary(rem) if matches!(rem.op, syn::BinOp::Rem(_)) => {
            (&*rem.left, Some(&*rem.right))
        }
        left => (left, None),
    };
    let Some((name, addr)) = call(address).filter(|(name, _)| *name == "addr") else {
        if memory_args(&binary.left).is_some() || memory_args(&binary.right).is_some() {
            return Err(syn::Error::new_spanned(
                expr,
                "expected a supported memory snapshot equality",
            ));
        }
        return Ok(property("ValidNum", vec![expr.clone()]));
    };
    let unsupported = || syn::Error::new(name.span(), "no matching address predicate");
    let Expr::Lit(syn::ExprLit {
        lit: Lit::Int(n), ..
    }) = unparen(&binary.right)
    else {
        return Err(unsupported());
    };
    let n = n.base10_parse()?;
    let cmp = match binary.op {
        syn::BinOp::Eq(_) => Comparison::Eq(n),
        syn::BinOp::Ne(_) => Comparison::Ne(n),
        _ => return Err(unsupported()),
    };
    if addr.args.len() != 1 {
        return Err(unsupported());
    }
    let mut args = vec![addr.args[0].clone()];
    let predicate = if let Some(rhs) = alignment {
        let (_, align) = call(rhs)
            .filter(|(id, a)| *id == "align_of" && a.args.len() == 1)
            .ok_or_else(unsupported)?;
        args.push(align.args[0].clone());
        AddressPredicate::Remainder(cmp)
    } else {
        AddressPredicate::Address(cmp)
    };
    let mut specs = crate::spec::SPECS
        .iter()
        .filter(|s| s.kind.predicate() == Some(predicate));
    let spec = specs.next().ok_or_else(unsupported)?;
    if specs.next().is_some() {
        return Err(syn::Error::new(name.span(), "ambiguous inline predicate"));
    }
    Ok(property(spec.tag, args))
}

/// Resolve a predicate inside an expression group such as `any(...)`.
/// Type arguments of a top-level tag are handled by the type-aware parser.
pub fn predicate_parts(expr: &Expr) -> SynResult<(String, Vec<Expr>)> {
    reject_bare_operation(expr)?;
    if let Some(property) = inline_comparison(expr)? {
        return Ok((property.tag, property.args));
    }
    let (name, call) =
        call(expr).ok_or_else(|| syn::Error::new_spanned(expr, "expected a tag or comparison"))?;
    Ok((name.to_string(), call.args.iter().cloned().collect()))
}

/// Parse a property call head `tag(arg0, arg1, ...)`.
///
/// The argument list is parsed position-by-position rather than as a single
/// `Expr::Call`, because property arguments may be generic *types* (e.g.
/// `ValidTransmute(T, Option<NonZero<T>>)`) that `syn` cannot parse as value
/// expressions.
fn parse_property_head(input: ParseStream<'_>) -> SynResult<AttrProperty> {
    // Keep the type-aware call parser for ordinary tags with generic type arguments.
    let fork = input.fork();
    if let Ok(expr) = fork.parse::<Expr>() {
        reject_bare_operation(&expr)?;
        if let Some(property) = inline_comparison(&expr)? {
            use syn::parse::discouraged::Speculative;
            input.advance_to(&fork);
            return Ok(property);
        }
    }
    let path: syn::Path = input.parse()?;
    let tag = path
        .segments
        .last()
        .map(|seg| seg.ident.to_string())
        .ok_or_else(|| syn::Error::new_spanned(&path, "missing property name"))?;

    let content;
    syn::parenthesized!(content in input);

    let mut args: Vec<Expr> = Vec::new();
    while !content.is_empty() {
        args.push(parse_property_arg(&content)?);
        if content.is_empty() {
            break;
        }
        content.parse::<Token![,]>()?;
    }

    Ok(AttrProperty {
        tag,
        args,
        kind: None,
        condition: None,
    })
}

/// Parse a single property argument as an `Expr`.
///
/// Arguments are usually types (`Option<NonZero<T>>`, `[T; N]`, `T`), which
/// `syn` cannot parse as value expressions (it would read `<`/`>` as comparison
/// operators), so we try `Type` first and wrap its token stream as
/// `Expr::Verbatim`.  Plain path types (single- or multi-segment identifiers
/// without generics) are kept as `Expr::Path` so downstream place/ident
/// resolution still recognises them.  Arguments that are genuine expressions
/// (`0`, `x + 1`, `ptr.0`) fail type parsing and fall back to `Expr`.
fn parse_property_arg(input: ParseStream<'_>) -> SynResult<Expr> {
    // Arguments that begin with a parenthesised group are tuple/parenthesised
    // expressions (e.g. the disjunctive grouping `(Align(head, T), ValidPtr(...))`
    // inside `any`), never types.  syn's `Type` parser is fooled by these: it
    // parses `(Align(head, T))` as a `Type::Paren` around just `Align` and
    // silently leaves the rest of the group unparsed, which then surfaces as a
    // spurious `unexpected token, expected `)`` error.  Parse them directly as
    // expressions instead.
    if input.peek(syn::token::Paren) {
        return input.parse::<Expr>();
    }

    let fork = input.fork();
    if fork.parse::<Type>().is_ok() && (fork.is_empty() || fork.peek(Token![,])) {
        let ty: Type = input.parse()?;
        return Ok(type_to_arg_expr(ty));
    }
    input.parse::<Expr>()
}

/// Convert a parsed argument `Type` back into the `Expr` form expected by the
/// property builder: plain paths stay `Expr::Path`, everything else (generics,
/// arrays, tuples, references) becomes `Expr::Verbatim`.
fn type_to_arg_expr(ty: Type) -> Expr {
    if let Type::Path(type_path) = &ty
        && type_path.qself.is_none()
        && type_path
            .path
            .segments
            .iter()
            .all(|s| matches!(s.arguments, syn::PathArguments::None))
    {
        return Expr::Path(syn::ExprPath {
            attrs: Vec::new(),
            qself: None,
            path: type_path.path.clone(),
        });
    }
    Expr::Verbatim(ty.to_token_stream())
}

/// Strips the leading `'` from Rust lifetime tokens so that `syn` can
/// parse them as regular identifier expressions inside attribute arguments.
/// For example, `'a` becomes `a`, `'static` becomes `static_lifetime`.
///
/// String literals (`"..."`) and char literals (`'x'`) are copied verbatim so
/// their contents are never altered.
fn strip_lifetime_ticks(s: &str) -> String {
    let chars: Vec<char> = s.chars().collect();
    let mut out = String::with_capacity(s.len());
    let mut i = 0;
    while i < chars.len() {
        match chars[i] {
            '"' => {
                out.push('"');
                i += 1;
                while i < chars.len() {
                    let c = chars[i];
                    out.push(c);
                    i += 1;
                    if c == '\\' && i < chars.len() {
                        out.push(chars[i]);
                        i += 1;
                    } else if c == '"' {
                        break;
                    }
                }
            }
            '\'' => {
                // `'static` is a Rust keyword, so it cannot be parsed as a
                // plain ident after the tick is stripped. Map it to a
                // non-keyword token that `resolve_region_name` recognises.
                let rest: String = chars[i + 1..].iter().collect();
                if rest.starts_with("static")
                    && chars
                        .get(i + 1 + "static".len())
                        .is_none_or(|&c| !c.is_ascii_alphanumeric() && c != '_')
                {
                    out.push_str(crate::STATIC_LIFETIME_IDENT);
                    i += 1 + "static".len();
                    continue;
                }
                let len = match chars.get(i + 1) {
                    Some('\\') if chars.get(i + 3) == Some(&'\'') => 4,
                    Some(_) if chars.get(i + 2) == Some(&'\'') => 3,
                    _ => 0,
                };
                if len > 0 {
                    out.extend(&chars[i..i + len]);
                    i += len;
                } else {
                    i += 1;
                }
            }
            c => {
                out.push(c);
                i += 1;
            }
        }
    }
    out
}

/// A typed snapshot of the shared receiver, taken before the call.
pub struct ReceiverSnapshot;

impl Parse for ReceiverSnapshot {
    fn parse(input: ParseStream<'_>) -> SynResult<Self> {
        input.parse::<Token![return]>()?;
        input.parse::<Token![=]>()?;
        let read: Expr = input.parse()?;
        if !matches!(memory_args(&read).as_deref(), Some([Expr::Path(p)]) if p.qself.is_none() && p.path.is_ident("self"))
        {
            return Err(syn::Error::new_spanned(read, "expected mem(self)"));
        }
        input.parse::<Token![@]>()?;
        let snapshot = input.parse::<syn::Ident>()?;
        if snapshot != "fn_entry" {
            return Err(syn::Error::new(snapshot.span(), "expected fn_entry"));
        }
        Ok(Self)
    }
}

pub struct InheritedEnsures(pub syn::Path);

impl Parse for InheritedEnsures {
    fn parse(input: ParseStream<'_>) -> SynResult<Self> {
        let method = input.call(syn::Path::parse_mod_style)?;
        input.parse::<Token![,]>()?;
        input.parse::<ReceiverSnapshot>()?;
        Ok(Self(method))
    }
}

/// Whether contract source text names the `return` place.
pub fn mentions_return(text: &str) -> bool {
    text.split(|c: char| !(c.is_ascii_alphanumeric() || c == '_'))
        .any(|word| word == "return")
}
