//! Parsing utilities for RAPx contract attributes.
//!
//! Parses raw `#[rapx::<name>(...)]` attributes (`requires` / `hazard` / `option` / `invariant` /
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
    Ok(scoped_name(&attr, scope).map(|name| (name, attr)))
}

fn scoped_name(attr: &syn::Attribute, scope: &[&str]) -> Option<String> {
    let mut segments = attr.path().segments.iter();
    for expected in std::iter::once("rapx").chain(scope.iter().copied()) {
        if segments.next().is_none_or(|s| s.ident != expected) {
            return None;
        }
    }
    match (segments.next(), segments.next()) {
        (Some(name), None) => Some(name.ident.to_string()),
        _ => None,
    }
}

/// Both function and trait declarations use the same property grammar.
pub fn parse_rapx_attr(attr_str: &str, expected_name: &str) -> SynResult<Option<AttrProperty>> {
    let attr = syn::parse::Parser::parse_str(parse_outer_attr, &strip_lifetime_ticks(attr_str))?;
    let syn::Meta::List(list) = &attr.meta else {
        return Ok(None);
    };
    let mut property = if scoped_name(&attr, &[]).as_deref() == Some(expected_name) {
        attr.parse_args::<AttrProperty>()?
    } else if expected_name == "requires"
        && scoped_name(&attr, &["requires"]).as_deref() == Some("any")
    {
        // Share the full alternative grammar, including per-arm contract kinds.
        let args = &list.tokens;
        syn::parse2(quote::quote!(any(#args)))?
    } else {
        return Ok(None);
    };
    if expected_name == "option" || property.kind.as_deref() == Some("option") {
        return Err(syn::Error::new_spanned(
            &attr,
            "Option requires another alternative in any(...)",
        ));
    }
    if expected_name == "hazard" {
        if property.kind.is_some() {
            return Err(syn::Error::new_spanned(&attr, "duplicate RAPx kind"));
        }
        property.kind = Some(expected_name.into());
    }
    Ok(Some(property))
}

use safety_tags_syntax::Head;
pub use safety_tags_syntax::unparen;
pub(crate) use safety_tags_syntax::{memory_args, reject_bare_operation};

/// Resolve against the address predicates declared by this build, including
/// built-in compounds compiled by the procedural macro.
pub(crate) fn resolve_head(head: Head) -> SynResult<String> {
    match head {
        Head::Tag(tag) => Ok(tag),
        Head::Address {
            name,
            aligned,
            equal,
            value,
        } => address_tag(aligned, equal, value)
            .map(str::to_owned)
            .map_err(|error| syn::Error::new(name.span(), error)),
    }
}

pub(crate) const fn address_tag(
    aligned: bool,
    equal: bool,
    value: u64,
) -> Result<&'static str, &'static str> {
    use crate::predicate::{AddressPredicate, Comparison};
    let mut found = None;
    let mut i = 0;
    while i < crate::spec::SPECS.len() {
        let spec = &crate::spec::SPECS[i];
        i += 1;
        let comparison = match spec.kind.addr_predicate() {
            Some(AddressPredicate::Address(c)) if !aligned => c,
            Some(AddressPredicate::Remainder(c)) if aligned => c,
            _ => continue,
        };
        let matches = match comparison {
            Comparison::Eq(n) => equal && n == value,
            Comparison::Ne(n) => !equal && n == value,
        };
        if matches {
            if found.is_some() {
                return Err("ambiguous inline predicate");
            }
            found = Some(spec.tag);
        }
    }
    match found {
        Some(tag) => Ok(tag),
        None => Err("no matching address predicate"),
    }
}

pub fn predicate_parts(expr: &Expr) -> SynResult<(String, Vec<Expr>)> {
    let (head, args) = safety_tags_syntax::predicate_parts(expr)?;
    Ok((resolve_head(head)?, args))
}

/// Recover an explicitly annotated alternative, leaving ordinary Rust
/// expressions and tuple groups untouched.
pub(crate) fn alternative(
    expr: &Expr,
) -> SynResult<(std::borrow::Cow<'_, Expr>, Option<&'static str>)> {
    use std::borrow::Cow;
    use syn::parse::Parser;
    let Expr::Verbatim(tokens) = expr else {
        return Ok((Cow::Borrowed(expr), None));
    };
    let parse = |input: ParseStream<'_>| {
        let branch: Expr = input.parse()?;
        input.parse::<Token![:]>()?;
        let role: syn::Ident = input.parse()?;
        let kind = match role.to_string().as_str() {
            "Option" => "option",
            "Precond" => "precond",
            "Hazard" => "hazard",
            _ => {
                return Err(syn::Error::new(
                    role.span(),
                    "expected Precond, Hazard or Option",
                ));
            }
        };
        Ok((Cow::Owned(branch), Some(kind)))
    };
    parse.parse2(tokens.clone())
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
        if let Some((head, args)) = safety_tags_syntax::inline_comparison(&expr)? {
            use syn::parse::discouraged::Speculative;
            input.advance_to(&fork);
            return Ok(AttrProperty {
                tag: resolve_head(head)?,
                args,
                kind: None,
                condition: None,
            });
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
        let arg = parse_property_arg(&content)?;
        if tag == "any" && content.peek(Token![:]) {
            content.parse::<Token![:]>()?;
            let role: syn::Ident = content.parse()?;
            // A role suffix is contract syntax, not a Rust expression.
            args.push(Expr::Verbatim(quote::quote!(#arg : #role)));
        } else {
            args.push(arg);
        }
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
