//! Compound property definitions shared by built-in and user predicates.
use crate::syntax::{predicate_parts, unparen};
use quote::ToTokens;
use std::collections::{HashMap, HashSet};
use syn::{
    Expr, Ident, Token,
    ext::IdentExt,
    parse::{ParseStream, Parser},
};

pub use crate::spec::compound::STD_PROPERTIES;
pub const USER_PROPERTIES: &str = include_str!("../../assets/user-compound-properties.rs");
pub const SUBSUMPTION: &str = include_str!("../../assets/std-subsumption.rs");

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
pub enum CompoundBody {
    And(Vec<CompoundBody>),
    Or(Vec<CompoundBody>),
    Call { tag: String, args: Vec<CompoundArg> },
}

impl CompoundBody {
    /// Flatten only adjacent occurrences of the same operator.
    pub(crate) fn binary(and: bool, left: Self, right: Self) -> Self {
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
pub struct CompoundSpec {
    pub name: String,
    pub params: Vec<String>,
    pub param_tys: Vec<String>,
    /// Number of leading required parameters; the rest are optional.
    pub required: usize,
    pub body: CompoundBody,
    pub doc: Vec<String>,
}

pub fn parse_compounds(source: &str) -> syn::Result<Vec<CompoundSpec>> {
    (|input: ParseStream| {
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
            let name = input.call(Ident::parse_any)?.to_string();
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
                    args.call(Ident::parse_any)?.to_string()
                } else {
                    String::new()
                };
                if args.parse::<Option<Token![?]>>()?.is_none() {
                    if required != params.len() {
                        return Err(args.error("required parameter after optional parameter"));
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
            let body = parse_body(&block.parse::<Expr>()?, &params)?;
            if !block.is_empty() {
                return Err(block.error("expected a single predicate"));
            }
            specs.push(CompoundSpec {
                name,
                params,
                param_tys,
                required,
                body,
                doc,
            });
        }
        Ok(specs)
    })
    .parse_str(source)
}

fn parse_body(expr: &Expr, params: &[String]) -> syn::Result<CompoundBody> {
    let expr = unparen(expr);
    if let Expr::Binary(binary) = expr
        && matches!(binary.op, syn::BinOp::And(_) | syn::BinOp::Or(_))
    {
        return Ok(CompoundBody::binary(
            matches!(binary.op, syn::BinOp::And(_)),
            parse_body(&binary.left, params)?,
            parse_body(&binary.right, params)?,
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
    Ok(CompoundBody::Call { tag, args })
}

pub fn find_cycle_in(start: &str, table: &HashMap<String, CompoundSpec>) -> Option<Vec<String>> {
    fn dfs(
        name: &str,
        table: &HashMap<String, CompoundSpec>,
        path: &mut Vec<String>,
        done: &mut HashSet<String>,
    ) -> Option<Vec<String>> {
        if let Some(pos) = path.iter().position(|n| n == name) {
            let mut cycle: Vec<String> = path[pos..].to_vec();
            cycle.push(name.to_string());
            return Some(cycle);
        }
        if done.contains(name) {
            return None;
        }
        let compound = table.get(name)?;
        path.push(name.to_string());
        for tag in compound_refs(&compound.body) {
            if let Some(cycle) = dfs(&tag, table, path, done) {
                return Some(cycle);
            }
        }
        path.pop();
        done.insert(name.to_string());
        None
    }

    let mut path = Vec::new();
    let mut done = HashSet::new();
    dfs(start, table, &mut path, &mut done)
}

/// Collect the tag names referenced by a `CompoundBody`, in left-to-right order.
fn compound_refs(body: &CompoundBody) -> Vec<String> {
    let mut out = Vec::new();
    collect_compound_refs(body, &mut out);
    out
}

fn collect_compound_refs(body: &CompoundBody, out: &mut Vec<String>) {
    match body {
        CompoundBody::And(parts) | CompoundBody::Or(parts) => {
            for part in parts {
                collect_compound_refs(part, out);
            }
        }
        CompoundBody::Call { tag, .. } => out.push(tag.clone()),
    }
}

/// Render a `syn::Expr` back to source-like text.  `proc_macro2` stringifies
/// tokens space-separated (`self . 0`, `size_of (T)`), so collapse the spaces
/// around punctuation for a readable form.
pub fn render_expr_src(e: &Expr) -> String {
    quote::ToTokens::to_token_stream(e)
        .to_string()
        .replace(" . ", ".")
        .replace(" ,", ",")
        .replace(" (", "(")
        .replace(" :: ", "::")
}

pub fn extract_def_property_string(attr_str: &str) -> Option<String> {
    let attr = syn::parse::Parser::parse_str(super::parse_outer_attr, attr_str).ok()?;
    let syn::Meta::List(list) = attr.meta else {
        return None;
    };
    let lit: syn::LitStr = syn::parse2(list.tokens).ok()?;
    Some(lit.value())
}

#[cfg(test)]
mod tests {
    use super::*;
    // rustc and proc_macro2 space method calls differently. Re-emit literals
    // through the same Rust parser before comparing the two trees.
    fn normalize_literals(body: &mut CompoundBody) {
        match body {
            CompoundBody::And(parts) | CompoundBody::Or(parts) => {
                parts.iter_mut().for_each(normalize_literals)
            }
            CompoundBody::Call { args, .. } => {
                for arg in args {
                    if let CompoundArg::Lit(text) = arg {
                        *text = syn::parse_str::<Expr>(text)
                            .unwrap()
                            .to_token_stream()
                            .to_string();
                    }
                }
            }
        }
    }

    #[test]
    fn builtin_references_resolve_without_cycles() {
        let table = crate::spec::compound::definitions()
            .into_iter()
            .map(|spec| (spec.name.clone(), spec))
            .collect::<HashMap<_, _>>();
        for (name, spec) in &table {
            assert!(
                crate::spec::find_spec(name).is_none(),
                "duplicate primitive {name}"
            );
            assert_eq!(find_cycle_in(name, &table), None);
            for tag in compound_refs(&spec.body) {
                assert!(
                    table.contains_key(&tag) || crate::spec::find_spec(&tag).is_some(),
                    "{name} references {tag}"
                );
            }
        }
    }

    #[test]
    fn definitions() {
        let specs = parse_compounds(STD_PROPERTIES).unwrap();
        let mut compiled = crate::spec::compound::definitions();
        for spec in &mut compiled {
            normalize_literals(&mut spec.body);
        }
        assert_eq!(specs, compiled);
        let deref = specs.iter().find(|s| s.name == "Deref").unwrap();
        assert_eq!(deref.required, 1);
        assert_eq!(deref.params.len(), 3);
        assert!(!deref.doc.is_empty());
        parse_compounds(USER_PROPERTIES).unwrap();
        parse_compounds(SUBSUMPTION).unwrap();
        let specs = parse_compounds("Tag(x){ A(x) || B(x) && C(x) || D(x) }").unwrap();
        assert!(
            matches!(&specs[0].body,CompoundBody::Or(items) if matches!(items.as_slice(),[_,CompoundBody::And(_),_]))
        );
        assert!(parse_compounds("Bad(x: Ty?, y){ A(y) }").is_err());
        assert!(parse_compounds("Bad(x){ A(x) B(x) }").is_err());
    }
}
