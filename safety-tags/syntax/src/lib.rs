//! Grammar shared by the procedural macros and the runtime contract loader.
//! The host resolves address comparisons against its own predicate catalog.
use quote::ToTokens;
use syn::{Expr, Ident, Lit, Token, ext::IdentExt, parse::ParseStream};

pub enum Head {
    Tag(String),
    Address {
        name: Ident,
        aligned: bool,
        equal: bool,
        value: u64,
    },
}

/// A single argument in a compound body: a reference to a formal parameter, or a
/// literal (kept as source text, re-parsed as `syn::Expr` at expansion time).
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub enum CompoundArg {
    Param(usize),
    Lit(String),
}

/// The body of a compound property: a boolean tree over primitive-property
/// calls (`Call` leaves), freely nested via `And`/`Or`.  The DSL `&&`/`||`
/// grammar permits arbitrary nesting of conjunctions and disjunctions.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum CompoundBody<T = String> {
    And(Vec<CompoundBody<T>>),
    Or(Vec<CompoundBody<T>>),
    Call { tag: T, args: Vec<CompoundArg> },
}

impl<T> CompoundBody<T> {
    /// Flatten only adjacent occurrences of the same operator.
    fn binary(and: bool, left: Self, right: Self) -> Self {
        let mut parts = Vec::new();
        for operand in [left, right] {
            match operand {
                Self::And(items) if and => parts.extend(items),
                Self::Or(items) if !and => parts.extend(items),
                other => parts.push(other),
            }
        }
        if and {
            Self::And(parts)
        } else {
            Self::Or(parts)
        }
    }
}

/// A parsed compound-property declaration.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Declaration<T> {
    pub name: String,
    pub params: Vec<String>,
    pub param_tys: Vec<String>,
    /// Number of leading required parameters; the rest are optional.
    pub required: usize,
    pub body: CompoundBody<T>,
    pub doc: Vec<String>,
}

pub fn parse<T>(
    input: ParseStream,
    resolve: impl Fn(Head) -> syn::Result<T>,
) -> syn::Result<Vec<Declaration<T>>> {
    let mut names = std::collections::HashSet::new();
    let mut specs = Vec::new();
    while !input.is_empty() {
        let mut doc = Vec::new();
        for attr in input.call(syn::Attribute::parse_outer)? {
            if attr.path().is_ident("doc")
                && let syn::Meta::NameValue(meta) = &attr.meta
                && let Expr::Lit(value) = &meta.value
                && let syn::Lit::Str(text) = &value.lit
            {
                doc.push(text.value().trim().to_owned());
            } else {
                return Err(syn::Error::new_spanned(attr, "expected documentation"));
            }
        }
        let id = input.call(Ident::parse_any)?;
        let name = id.to_string();
        if !names.insert(name.clone()) {
            return Err(syn::Error::new(id.span(), "duplicate compound tag"));
        }
        let args;
        syn::parenthesized!(args in input);
        let mut params = Vec::new();
        let mut param_tys = Vec::new();
        let mut required = 0;
        while !args.is_empty() {
            let param = args.call(Ident::parse_any)?;
            if params.contains(&param.to_string()) {
                return Err(syn::Error::new(param.span(), "duplicate parameter"));
            }
            let ty = if args.parse::<Option<Token![:]>>()?.is_some() {
                let role = args.call(Ident::parse_any)?;
                if !matches!(role.to_string().as_str(), "Ptr" | "Ty" | "Expr" | "Ident") {
                    return Err(syn::Error::new(
                        role.span(),
                        "unknown compound argument role",
                    ));
                }
                role.to_string()
            } else {
                String::new()
            };
            if args.parse::<Option<Token![?]>>()?.is_none() {
                if required != params.len() {
                    return Err(syn::Error::new(
                        param.span(),
                        "required parameter after optional parameter",
                    ));
                }
                required += 1;
            }
            params.push(param.to_string());
            param_tys.push(ty);
            if !args.is_empty() {
                args.parse::<Token![,]>()?;
            }
        }
        let block;
        syn::braced!(block in input);
        let body = parse_body(&block.parse::<Expr>()?, &params, &resolve)?;
        if !block.is_empty() {
            return Err(block.error("expected a single predicate"));
        }
        specs.push(Declaration {
            name,
            params,
            param_tys,
            required,
            body,
            doc,
        });
    }
    Ok(specs)
}

fn parse_body<T>(
    expr: &Expr,
    params: &[String],
    resolve: &impl Fn(Head) -> syn::Result<T>,
) -> syn::Result<CompoundBody<T>> {
    let expr = unparen(expr);
    if let Expr::Binary(binary) = expr
        && matches!(binary.op, syn::BinOp::And(_) | syn::BinOp::Or(_))
    {
        return Ok(CompoundBody::binary(
            matches!(binary.op, syn::BinOp::And(_)),
            parse_body(&binary.left, params, resolve)?,
            parse_body(&binary.right, params, resolve)?,
        ));
    }
    let (tag, args) = predicate_parts(expr)?;
    let args = args
        .iter()
        .map(|expr| {
            if let Expr::Path(path) = expr
                && let Some(id) = path.path.get_ident()
                && let Some(i) = params.iter().position(|p| id == p)
            {
                CompoundArg::Param(i)
            } else {
                CompoundArg::Lit(expr.to_token_stream().to_string())
            }
        })
        .collect();
    Ok(CompoundBody::Call {
        tag: resolve(tag)?,
        args,
    })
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

pub fn memory_args(expr: &Expr) -> Option<Vec<&Expr>> {
    let (name, c) = call(expr)?;
    (name == "mem").then(|| c.args.iter().collect())
}

pub fn reject_bare_operation(expr: &Expr) -> syn::Result<()> {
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
pub fn inline_comparison(expr: &Expr) -> syn::Result<Option<(Head, Vec<Expr>)>> {
    let expr = unparen(expr);
    let Expr::Binary(binary) = expr else {
        return Ok(None);
    };
    if !matches!(
        binary.op,
        syn::BinOp::Eq(_)
            | syn::BinOp::Ne(_)
            | syn::BinOp::Lt(_)
            | syn::BinOp::Le(_)
            | syn::BinOp::Gt(_)
            | syn::BinOp::Ge(_)
    ) {
        return Ok(None);
    }
    let property = |tag: &str, args| Some((Head::Tag(tag.to_owned()), args));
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
    let equal = match binary.op {
        syn::BinOp::Eq(_) => true,
        syn::BinOp::Ne(_) => false,
        _ => return Err(unsupported()),
    };
    if addr.args.len() != 1 {
        return Err(unsupported());
    }
    let mut args = vec![addr.args[0].clone()];
    if let Some(rhs) = alignment {
        let (_, align) = call(rhs)
            .filter(|(id, a)| *id == "align_of" && a.args.len() == 1)
            .ok_or_else(unsupported)?;
        args.push(align.args[0].clone());
    }
    Ok(Some((
        Head::Address {
            name: name.clone(),
            aligned: alignment.is_some(),
            equal,
            value: n,
        },
        args,
    )))
}

/// Resolve a predicate inside an expression group such as `any(...)`.
/// Type arguments of a top-level tag are handled by the type-aware parser.
pub fn predicate_parts(expr: &Expr) -> syn::Result<(Head, Vec<Expr>)> {
    reject_bare_operation(expr)?;
    if let Some(property) = inline_comparison(expr)? {
        return Ok(property);
    }
    let (name, call) =
        call(expr).ok_or_else(|| syn::Error::new_spanned(expr, "expected a tag or comparison"))?;
    Ok((
        Head::Tag(name.to_string()),
        call.args.iter().cloned().collect(),
    ))
}
