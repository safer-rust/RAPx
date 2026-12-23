//! Bind bundled JSON contracts to compiler definitions.
use rustc_hir::def_id::DefId;
use rustc_middle::ty::TyCtxt;

use crate::util::name::public_def_path;

use super::{Property, PropertyKind, ensures::EnsuresClause};

use safety_tags::json::{self, Guard, get_std_trait_method, load_std_contracts_json};
pub(crate) use safety_tags::json::{JsonProperty, get_std_type_invariants};

pub(crate) fn get_std_contracts_from_json(
    tcx: TyCtxt<'_>,
    def_id: DefId,
) -> Option<&'static [JsonProperty]> {
    let lookup_def_id = resolve_trait_method(tcx, def_id);
    let cleaned_path_name = public_def_path(tcx, lookup_def_id);
    json::requirements(&cleaned_path_name)
}

/// If `def_id` is a trait-method implementation, returns the corresponding
/// trait method's [`DefId`]; otherwise returns `def_id` unchanged.
fn resolve_trait_method(tcx: TyCtxt<'_>, def_id: DefId) -> DefId {
    if let Some(assoc_item) = tcx.opt_associated_item(def_id)
        && let Some(trait_def_id) = assoc_item.trait_item_def_id()
    {
        return trait_def_id;
    }
    def_id
}

/// The `ensures` clauses of a standard-library trait method. An entry with
/// `if` is a conditional clause.
pub(crate) fn query_trait_method_ensures<'tcx>(
    tcx: TyCtxt<'tcx>,
    def_id: DefId,
) -> Vec<EnsuresClause<'tcx>> {
    let path = public_def_path(tcx, resolve_trait_method(tcx, def_id));
    let Some(method) = get_std_trait_method(&path) else {
        return Vec::new();
    };
    let (param_names, _) = crate::util::name::parse_signature(tcx, def_id);
    let names = json::parameter_names(&param_names);
    let mut clauses = Vec::new();
    for entry in &method.ensures {
        let condition = match entry.guard() {
            Ok(condition) => condition,
            Err(err) => {
                rap_error!("std trait contract {path}: {err}");
                continue;
            }
        };
        let mut properties = entry_to_property(tcx, def_id, entry, names);
        if properties.is_empty() {
            continue;
        }
        let premise = match condition {
            None => Vec::new(),
            Some(Guard::Entry(input)) => {
                let premise = entry_to_property(tcx, def_id, input, names);
                if premise.is_empty() {
                    continue;
                }
                premise
            }
            Some(Guard::Return(value)) => {
                if !super::ensures::returns_bool(tcx, def_id) {
                    rap_error!("std trait contract {path}: expected a bool return type");
                    continue;
                }
                safety_tags::ir::guard_return(value, &mut properties);
                Vec::new()
            }
        };
        clauses.push(EnsuresClause {
            site: super::attr::Declaration {
                span: None,
                premise,
            },
            properties,
        });
    }
    clauses
}

pub(crate) fn query_trait_ensures(tcx: TyCtxt<'_>, trait_def_id: DefId) -> Vec<JsonProperty> {
    json::trait_ensures(&tcx.def_path_str(trait_def_id))
}

fn entry_to_property<'tcx>(
    tcx: TyCtxt<'tcx>,
    def_id: DefId,
    entry: &JsonProperty,
    names: Option<&[String]>,
) -> Vec<Property<'tcx>> {
    entry
        .bind(|leaf| {
            let exprs = leaf
                .parse_args(names)
                .map_err(|err| format!("{err} for tag {}", leaf.tag))?;
            let props = super::builder::parse_list(tcx, def_id, &leaf.tag, &exprs);
            if props
                .iter()
                .any(|prop| prop.kind() == Some(PropertyKind::Unknown))
            {
                return Err(format!(
                    "unsupported std safety contract tag '{}'",
                    leaf.tag
                ));
            }
            Ok(props)
        })
        .unwrap_or_else(|err| {
            rap_error!("JSON Contract Error: {err}");
            Vec::new()
        })
}

/// Query contracts for a function from the bundled JSON backup database.
///
/// Uses [`get_std_contracts_from_json`] for lookup,
/// then parses each entry into a [`Property`] via [`entry_to_property`].
pub(crate) fn query_json_contracts<'tcx>(tcx: TyCtxt<'tcx>, def_id: DefId) -> Vec<Property<'tcx>> {
    let Some(entries) = get_std_contracts_from_json(tcx, def_id) else {
        return Vec::new();
    };
    parse_json_contracts(tcx, def_id, entries)
}

/// Parse the contract at an explicit JSON key using a function's parameter types.
pub(crate) fn query_json_contracts_at_path<'tcx>(
    tcx: TyCtxt<'tcx>,
    signature_def_id: DefId,
    path: &str,
) -> Vec<Property<'tcx>> {
    let db = load_std_contracts_json();
    let Some(entries) = db.get(path) else {
        return Vec::new();
    };
    parse_json_contracts(tcx, signature_def_id, entries)
}

fn parse_json_contracts<'tcx>(
    tcx: TyCtxt<'tcx>,
    def_id: DefId,
    entries: &[JsonProperty],
) -> Vec<Property<'tcx>> {
    let (param_names, _) = crate::util::name::parse_signature(tcx, def_id);
    let names = json::parameter_names(&param_names);

    let mut results = Vec::new();
    for entry in entries {
        if entry.condition.is_some() {
            rap_error!(
                "JSON `if` is only supported in trait-method ensures (tag '{}')",
                entry.tag
            );
            continue;
        }
        results.extend(entry_to_property(tcx, def_id, entry, names));
    }
    results
}

pub(super) fn receiver_snapshot(owner: &str, method: &str) -> bool {
    json::receiver_snapshot(owner, method).unwrap_or_else(|err| {
        rap_error!("invalid inherited contract for {owner} on {method}: {err}");
        false
    })
}
