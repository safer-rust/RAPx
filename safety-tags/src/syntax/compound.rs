//! Compound property definitions shared by built-in and user predicates.
pub use safety_tags_syntax::{CompoundArg, CompoundBody};
use std::collections::{HashMap, HashSet};
use syn::{Expr, parse::Parser};

pub use crate::spec::compound::STD_PROPERTIES;
pub const USER_PROPERTIES: &str = include_str!("../../assets/user-compound-properties.rs");
pub const SUBSUMPTION: &str = include_str!("../../assets/std-subsumption.rs");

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
    let parsed =
        (|input: syn::parse::ParseStream| safety_tags_syntax::parse(input, super::resolve_head))
            .parse_str(source)?;
    Ok(parsed
        .into_iter()
        .map(|d| CompoundSpec {
            name: d.name,
            params: d.params,
            param_tys: d.param_tys,
            required: d.required,
            body: d.body,
            doc: d.doc,
        })
        .collect())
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
mod tests;
