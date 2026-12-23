//! Bundled standard library contracts and path lookup.
use serde::{Deserialize, Serialize};
use std::collections::HashMap;
use std::sync::OnceLock;

/// Structure of JSON entries.
///
/// When the `any` field is present, the entry represents a disjunction (logical
/// OR) of property groups.  Each element in `any` is either a single
/// [`JsonProperty`] (one disjunct) or an array of entries (a conjunction group —
/// all must hold).
///
/// JSON format for `any` (flat OR):
/// ```json
/// {
///   "any": [
///     {"tag": "Trait", "args": ["T", "Copy"]},
///     {"tag": "Alias", "args": ["T", "return"]}
///   ]
/// }
/// ```
///
/// JSON format for `any` with conjunction group (null-guard):
/// ```json
/// {
///   "any": [
///     {"tag": "Null", "args": ["head"]},
///     [
///       {"tag": "Align", "args": ["head", "Node"]},
///       {"tag": "ValidPtr", "args": ["head", "Node", "1"]}
///     ]
///   ]
/// }
/// ```
#[derive(Debug, Serialize, Deserialize, Clone)]
#[serde(deny_unknown_fields)]
pub struct JsonProperty {
    #[serde(default)]
    pub tag: String,
    #[serde(default)]
    pub args: Vec<String>,
    #[serde(default)]
    pub kind: Option<String>,
    /// The list of disjuncts (OR alternatives) when this entry is a disjunction.
    /// Each element is either a single entry or a conjunction group.
    #[serde(default)]
    pub any: Option<Vec<AnyItem>>,
    #[serde(default, rename = "if")]
    pub condition: Option<JsonCondition>,
}

#[derive(Debug, Serialize, Deserialize, Clone)]
#[serde(untagged)]
pub enum JsonCondition {
    Entry(Box<JsonProperty>),
    Return(String),
}

/// One disjunct inside a JSON `any` entry.
///
/// `Single` is one property; `And` is a conjunction of properties
/// (all must hold together, forming one OR alternative).
#[derive(Debug, Serialize, Deserialize, Clone)]
#[serde(untagged)]
pub enum AnyItem {
    Single(JsonProperty),
    And(Vec<JsonProperty>),
}

#[derive(Debug, Deserialize)]
struct StdTraitContracts {
    #[serde(default)]
    pub ensures: Vec<JsonProperty>,
    #[serde(default)]
    methods: HashMap<String, StdTraitMethodContracts>,
    #[serde(default)]
    supertrait_methods: HashMap<String, InheritedMethod>,
}

#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
struct InheritedMethod {
    ensures: Vec<String>,
}

#[derive(Debug, Deserialize)]
pub struct StdTraitMethodContracts {
    #[serde(default)]
    requires: Vec<JsonProperty>,
    #[serde(default)]
    pub ensures: Vec<JsonProperty>,
}

/// Look up trait methods first, then exact API paths and impl-stripped paths.
pub fn requirements(cleaned_path_name: &str) -> Option<&'static [JsonProperty]> {
    if let Some(entries) = get_std_trait_method_requires(cleaned_path_name) {
        return Some(entries);
    }
    let db = load_std_contracts_json();

    if let Some(entries) = db.get(cleaned_path_name) {
        return Some(entries.as_slice());
    }

    // Strip intra-path type segments that appear in impl blocks.
    // E.g. `core::slice::[T]::as_chunks_unchecked` → `core::slice::as_chunks_unchecked`.
    {
        let stripped: Vec<&str> = cleaned_path_name
            .split("::")
            .filter(|s| !s.starts_with('[') && !s.starts_with('<'))
            .collect();
        if stripped.len() != cleaned_path_name.matches("::").count() + 1 {
            let stripped_path = stripped.join("::");
            if let Some(entries) = db.get(&stripped_path) {
                return Some(entries.as_slice());
            }
        }
    }

    None
}

/// Lazily loads the backup contract database for standard-library APIs.
pub fn load_std_contracts_json() -> &'static HashMap<String, Vec<JsonProperty>> {
    static STD_CONTRACTS: OnceLock<HashMap<String, Vec<JsonProperty>>> = OnceLock::new();
    STD_CONTRACTS.get_or_init(|| {
        serde_json::from_str(include_str!("../assets/std-api-requires.json"))
            .expect("failed to parse verify std contracts backup")
    })
}

/// Returns the std-type-invariants database, mapping a type path key
/// (e.g. `"core::num::nonzero::NonZero"`) to its invariant entries.
pub fn get_std_type_invariants() -> &'static HashMap<String, Vec<JsonProperty>> {
    static TYPE_INVARIANTS: OnceLock<HashMap<String, Vec<JsonProperty>>> = OnceLock::new();
    TYPE_INVARIANTS.get_or_init(|| {
        serde_json::from_str(include_str!("../assets/std-type-invariants.json"))
            .expect("failed to parse std type invariants")
    })
}

/// Lazily loads std trait contracts and marker-trait obligations.
fn load_std_trait_json() -> &'static HashMap<String, StdTraitContracts> {
    static STD_TRAITS: OnceLock<HashMap<String, StdTraitContracts>> = OnceLock::new();
    STD_TRAITS.get_or_init(|| {
        serde_json::from_str(include_str!("../assets/std-trait.json"))
            .expect("failed to parse std trait contracts")
    })
}

pub fn get_std_trait_method(path: &str) -> Option<&'static StdTraitMethodContracts> {
    let (trait_path, method_name) = path.rsplit_once("::")?;
    load_std_trait_json()
        .get(trait_path)?
        .methods
        .get(method_name)
}

fn get_std_trait_method_requires(path: &str) -> Option<&'static [JsonProperty]> {
    get_std_trait_method(path).map(|method| method.requires.as_slice())
}

/// Returns the `ensures` obligation template for a marker trait such as
/// `Send`/`Sync`, keyed by the trait's def path (e.g. `"core::marker::Send"`).
///
/// The returned entries are templates: `ty:Self` placeholders are resolved to
/// the concrete implementing type by the caller (`TraitEnsurance` collection).
///
/// Matching falls back to the trait's short name so that `std`/`core` re-exports
/// (`std::marker::Send` vs `core::marker::Send`) resolve to the same entry.
pub fn trait_ensures(key: &str) -> Vec<JsonProperty> {
    let db = load_std_trait_json();
    if let Some(contracts) = db.get(key) {
        return contracts.ensures.clone();
    }
    let short = key.rsplit("::").next();
    for (k, contracts) in db.iter() {
        if k.rsplit("::").next() == short {
            return contracts.ensures.clone();
        }
    }
    Vec::new()
}

impl JsonProperty {
    pub fn invariant_args(&self) -> syn::Result<Vec<syn::Expr>> {
        self.args
            .iter()
            .map(|arg| syn::parse_str(&arg.replace("$self", "self").replace("$elem", "__elem")))
            .collect()
    }
    /// Resolve named and positional arguments, including lifetime placeholders.
    pub fn parse_args(&self, names: Option<&[String]>) -> syn::Result<Vec<syn::Expr>> {
        self.args
            .iter()
            .map(|arg| {
                let resolved = names.map(|names| resolve_json_param_name(arg, names));
                let normalized = normalize_json_contract_arg(resolved.as_deref().unwrap_or(arg));
                let value = match normalized.strip_prefix('\'') {
                    Some("static") => crate::STATIC_LIFETIME_IDENT,
                    Some(name)
                        if !name.is_empty()
                            && name.chars().all(|c| c.is_alphabetic() || c == '_') =>
                    {
                        name
                    }
                    _ => &normalized,
                };
                syn::parse_str(value).map_err(|err| {
                    syn::Error::new(err.span(), format!("invalid argument '{arg}': {err}"))
                })
            })
            .collect()
    }
}

/// Resolve a simple parameter-name reference in a JSON contract arg string to
/// the `arg:N` positional form.  Complex expressions (containing function
/// calls, field access, etc.) are left unchanged — they are handled later by
/// the expression parser which already knows how to resolve named parameters.
fn resolve_json_param_name(arg: &str, param_names: &[String]) -> String {
    if arg.starts_with("arg:")
        || arg.starts_with("const:")
        || arg.starts_with("ty:")
        || arg.contains('(')
        || arg.contains('.')
        || arg.contains("::")
        || arg.contains(' ')
        || arg.starts_with('\'')
    {
        return arg.to_string();
    }
    if let Some(pos) = param_names.iter().position(|n| n == arg) {
        format!("arg:{pos}")
    } else {
        arg.to_string()
    }
}

/// Convert explicit JSON contract tokens into the expression syntax accepted by
/// the existing property parser.
///
/// Supported explicit tokens:
/// - `arg:N` names callee argument `N` and becomes internal `Arg_N`.
/// - `const:N` names an integer constant and becomes `N`.
/// - `ty:T` names a type parameter/type identifier and becomes `T`.
///
/// Unprefixed strings are kept unchanged for compatibility with older entries
/// such as `"0"`, `"T"`, and `"1"`.
pub fn normalize_json_contract_arg(arg: &str) -> String {
    let mut out = String::with_capacity(arg.len());
    let mut i = 0;

    while i < arg.len() {
        if arg[i..].starts_with("arg:") {
            let start = i + "arg:".len();
            let end = scan_while(arg, start, |ch| ch.is_ascii_digit());
            if end > start {
                out.push_str("Arg_");
                out.push_str(&arg[start..end]);
                i = end;
                continue;
            }
        }

        if arg[i..].starts_with("const:") {
            let start = i + "const:".len();
            let end = scan_while(arg, start, is_contract_token_char);
            if end > start {
                out.push_str(&arg[start..end]);
                i = end;
                continue;
            }
        }

        if arg[i..].starts_with("ty:") {
            let start = i + "ty:".len();
            let end = scan_while(arg, start, is_contract_token_char);
            if end > start {
                out.push_str(&arg[start..end]);
                i = end;
                continue;
            }
        }

        let ch = arg[i..].chars().next().unwrap();
        out.push(ch);
        i += ch.len_utf8();
    }

    out
}

fn scan_while(arg: &str, mut index: usize, predicate: impl Fn(char) -> bool) -> usize {
    while index < arg.len() {
        let ch = arg[index..].chars().next().unwrap();
        if !predicate(ch) {
            break;
        }
        index += ch.len_utf8();
    }
    index
}

fn is_contract_token_char(ch: char) -> bool {
    ch.is_ascii_alphanumeric() || ch == '_' || ch == ':'
}

pub fn inherited_ensures(owner: &str, method: &str) -> &'static [String] {
    load_std_trait_json()
        .get(owner)
        .and_then(|contracts| contracts.supertrait_methods.get(method))
        .map_or(&[], |entry| &entry.ensures)
}

use crate::{
    PropertyKind,
    ir::{Property, PropertyArg},
    syntax::{ReceiverSnapshot, ReturnGuard, mentions_return},
};

pub enum Guard<'a> {
    Entry(&'a JsonProperty),
    Return(bool),
}

/// A named signature may be absent from external metadata.
pub fn parameter_names(names: &[String]) -> Option<&[String]> {
    names
        .first()
        .is_some_and(|name| !name.chars().all(|c| c.is_ascii_digit()))
        .then_some(names)
}

pub fn receiver_snapshot(owner: &str, method: &str) -> syn::Result<bool> {
    for expr in inherited_ensures(owner, method) {
        syn::parse_str::<ReceiverSnapshot>(expr)?;
    }
    Ok(!inherited_ensures(owner, method).is_empty())
}

impl JsonProperty {
    /// Reject invalid guards before lowering the conclusion. An invalid guard
    /// must never turn a conditional guarantee into an unconditional fact.
    pub fn guard(&self) -> Result<Option<Guard<'_>>, String> {
        match &self.condition {
            None => Ok(None),
            Some(JsonCondition::Entry(input)) => {
                if input.condition.is_some()
                    || input.any.is_some()
                    || input.args.iter().any(|arg| mentions_return(arg))
                {
                    return Err("expected a single entry property".into());
                }
                Ok(Some(Guard::Entry(input)))
            }
            Some(JsonCondition::Return(text)) => syn::parse_str::<ReturnGuard>(text)
                .map(|value| Some(Guard::Return(value.0)))
                .map_err(|_| format!("invalid return guard '{text}'")),
        }
    }

    /// Apply kind metadata and assemble all alternatives. A failed member
    /// invalidates the entry. An empty leaf means a template cannot apply
    /// to this type, so discard its whole conjunction and keep the other alternatives.
    pub fn bind<T: Copy, D: Copy, R: Copy>(
        &self,
        bind_leaf: impl Fn(&Self) -> Result<Vec<Property<T, D, R>>, String>,
    ) -> Result<Vec<Property<T, D, R>>, String> {
        let leaf = |entry: &Self| {
            let mut props = bind_leaf(entry)?;
            for prop in &mut props {
                prop.apply_kind(entry.kind.as_deref());
            }
            Ok::<_, String>(props)
        };
        let Some(items) = &self.any else {
            return leaf(self);
        };
        if items.len() < 2 {
            return Err(format!(
                "JSON any entry requires at least 2 disjuncts, got {}",
                items.len()
            ));
        }
        let mut alternatives = Vec::new();
        'alternatives: for item in items {
            let entries = match item {
                AnyItem::Single(e) => std::slice::from_ref(e),
                AnyItem::And(entries) => entries.as_slice(),
            };
            let mut group = Vec::new();
            for entry in entries {
                if entry.condition.is_some() || entry.any.is_some() {
                    return Err(
                        "Nested 'if' or 'any' inside 'any' is not supported in JSON contracts"
                            .into(),
                    );
                }
                let children = leaf(entry)?;
                if children.is_empty() {
                    continue 'alternatives;
                }
                group.extend(children);
            }
            if group.is_empty() {
                return Err("empty JSON any alternative".into());
            }
            alternatives.push(Property::conjunction(group));
        }
        if alternatives.is_empty() {
            return Err("no applicable JSON alternatives".into());
        }
        let mut property = Property::new_or(alternatives);
        property.apply_kind(self.kind.as_deref());
        Ok(vec![property])
    }

    /// Bind a type-level trait template. The host resolves fields used by
    /// compound properties against the concrete implementing type.
    pub fn trait_property<T: Copy, D: Copy, R: Copy>(
        &self,
        self_ty: T,
        compound: impl Fn(&Self) -> Option<Vec<Property<T, D, R>>>,
    ) -> Option<Property<T, D, R>> {
        let props = self
            .bind(|entry| {
                let mut args = vec![PropertyArg::Ty(self_ty)];
                let kind = match entry.tag.as_str() {
                    "ContainNoType" => {
                        args.extend(entry.args.iter().skip(1).map(|s| {
                            PropertyArg::Ident(s.strip_prefix("ty:").unwrap_or(s).to_owned())
                        }));
                        PropertyKind::ContainNoType
                    }
                    "NoRawPtr" | "NoInternalMut" | "UniInternalMut" | "AtomicUpdate"
                    | "RefSend" => {
                        crate::spec::find_spec(&entry.tag)
                            .ok_or("unknown type property")?
                            .kind
                    }
                    _ => {
                        let Some(mut props) = compound(entry).filter(|p| !p.is_empty()) else {
                            return Ok(Vec::new());
                        };
                        let origin = props.first().and_then(Property::origin).cloned();
                        for p in &mut props {
                            p.clear_origin();
                        }
                        let mut combined = Property::conjunction(props);
                        if let Some(o) = origin {
                            combined.set_origin(o.name, o.args, o.meaning);
                        }
                        return Ok(vec![combined]);
                    }
                };
                Ok(vec![Property::new_atom(kind, args)])
            })
            .ok()?;
        (!props.is_empty()).then(|| Property::conjunction(props))
    }
}
#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn bundled_databases_load() {
        assert!(!load_std_contracts_json().is_empty());
        assert!(!get_std_type_invariants().is_empty());
        assert!(!load_std_trait_json().is_empty());
        for contracts in load_std_trait_json().values() {
            for method in contracts.supertrait_methods.values() {
                for expr in &method.ensures {
                    syn::parse_str::<crate::syntax::ReceiverSnapshot>(expr).unwrap();
                }
            }
        }
    }
    #[test]
    fn std_contracts_valid() {
        let json = include_str!("../assets/std-api-requires.json");
        let db: std::collections::HashMap<String, Vec<serde_json::Value>> =
            serde_json::from_str(json).expect("failed to parse contracts JSON");

        for (key, entries) in &db {
            for entry in entries {
                if entry.get("any").is_some() {
                    assert!(
                        entry["any"].is_array(),
                        "{key}: any entry missing 'any' array"
                    );
                } else {
                    assert!(entry["tag"].is_string(), "{key}: missing or invalid tag");
                    assert!(entry["args"].is_array(), "{key}: missing or invalid args");
                }
            }
        }
        assert!(!db.is_empty(), "contract database is empty");
    }
}
