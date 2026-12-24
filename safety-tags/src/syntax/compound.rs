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
mod tests {
    use super::*;
    use quote::ToTokens;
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
    fn both_paths_resolve_inline_predicates_and_optional_arguments() {
        mod sample {
            safety_tags_macros::define_compounds! {
                Readable(p: Ptr, T: Ty?, n: Expr?) {
                    addr(p) != 0 && (size_of(T) == 0 || addr(p) % align_of(T) == 0) && Init(p, T, n)
                }
                Small(n) { n <= 8 }
            }
        }
        let parsed = parse_compounds(sample::STD_PROPERTIES).unwrap();
        let compiled = sample::definitions();
        assert_eq!(parsed, compiled);
        assert_eq!(compiled[0].required, 1);
        assert_eq!(
            compound_refs(&compiled[0].body),
            ["NonNull", "Size", "Align", "Init"]
        );
        assert_eq!(compound_refs(&compiled[1].body), ["ValidNum"]);
    }

    #[test]
    fn rejects_invalid_user_definitions() {
        for source in [
            "Bad(p: Ptr) { addr(p) == 42 }",
            "Bad(p: Ptr) { mem(p) }",
            "Bad(p: Missing) { Null(p) }",
            "Bad(p) { Null(p) } Bad(p) { NonNull(p) }",
        ] {
            assert!(parse_compounds(source).is_err(), "{source}");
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
