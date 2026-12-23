//! Bind bundled JSON contracts to compiler definitions.
use rustc_hir::def_id::DefId;
use rustc_middle::ty::TyCtxt;

use crate::util::name::public_def_path;

use super::{Property, PropertyKind, attr::mentions_return, ensures::EnsuresClause};

use safety_tags::json::{self, JsonCondition, get_std_trait_method, load_std_contracts_json};
pub(crate) use safety_tags::json::{
    AnyItem, JsonProperty, get_std_type_invariants, normalize_json_contract_arg,
};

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
    let has_names = !param_names.is_empty() && !param_names[0].chars().all(|c| c.is_ascii_digit());
    let mut clauses = Vec::new();
    for entry in &method.ensures {
        let mut conclusion = entry.clone();
        let condition = conclusion.condition.take();
        let mut properties = entry_to_property(tcx, def_id, &conclusion, &param_names, has_names);
        if properties.is_empty() {
            continue;
        }
        let premise = match condition {
            None => Vec::new(),
            Some(JsonCondition::Entry(input)) => {
                if input.condition.is_some()
                    || input.any.is_some()
                    || input.args.iter().any(|arg| mentions_return(arg))
                {
                    rap_error!("std trait contract {path}: expected a single entry property");
                    continue;
                }
                let premise = entry_to_property(tcx, def_id, &input, &param_names, has_names);
                if premise.is_empty() {
                    continue;
                }
                premise
            }
            Some(JsonCondition::Return(expr)) => {
                let Ok(guard) = syn::parse_str::<super::syntax::ReturnGuard>(&expr) else {
                    rap_error!("std trait contract {path}: invalid return guard '{expr}'");
                    continue;
                };
                if !super::ensures::guard_return(tcx, def_id, guard.0, &mut properties) {
                    rap_error!("std trait contract {path}: expected a bool return type");
                    continue;
                }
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

// ── Entry conversion & argument normalization ───────────────────────────────

/// Convert a single [`JsonProperty`] from JSON into the properties it denotes.
///
/// Resolves named parameter references (e.g. `"src"` → `"Arg_0"`), normalizes
/// explicit JSON tokens (`arg:`, `const:`, `ty:`), and delegates to
/// [`Property::parse_list`] for tag-based parsing.  A single entry may expand to
/// several properties (via a compound property or `any`), hence the `Vec` return.
pub(crate) fn entry_to_property<'tcx>(
    tcx: TyCtxt<'tcx>,
    def_id: DefId,
    entry: &JsonProperty,
    param_names: &[String],
    has_names: bool,
) -> Vec<Property<'tcx>> {
    if entry.condition.is_some() {
        rap_error!(
            "JSON `if` is only supported in trait-method ensures (tag '{}')",
            entry.tag
        );
        return Vec::new();
    }
    if let Some(disjuncts) = &entry.any {
        if disjuncts.len() >= 2 {
            let mut prop = any_entry_to_property(tcx, def_id, disjuncts, param_names, has_names);
            prop.apply_kind(entry.kind.as_deref());
            return vec![prop];
        }
        rap_error!(
            "JSON any entry requires at least 2 disjuncts, got {}",
            disjuncts.len()
        );
        return Vec::new();
    }

    let exprs = match entry.parse_args(has_names.then_some(param_names)) {
        Ok(exprs) => exprs,
        Err(err) => {
            rap_error!("JSON Contract Error: {} for tag {}", err, entry.tag);
            return Vec::new();
        }
    };

    let properties = Property::parse_list(tcx, def_id, entry.tag.as_str(), &exprs);
    let mut result = Vec::new();
    for mut property in properties {
        property.apply_kind(entry.kind.as_deref());
        if matches!(property.kind(), Some(PropertyKind::Unknown)) {
            rap_debug!(
                "skip unsupported std safety contract tag '{}' for callee {:?}",
                entry.tag,
                def_id
            );
            continue;
        }
        result.push(property);
    }
    result
}

/// Parse an `any` disjunction entry from JSON into a `Property::Or` property.
///
/// Each element of `disjuncts` is an [`AnyItem`]:
/// - `Single(entry)` → one-property disjunct
/// - `And(entries)` → conjunction group (all entries must hold for this disjunct)
fn any_entry_to_property<'tcx>(
    tcx: TyCtxt<'tcx>,
    def_id: DefId,
    disjuncts: &[AnyItem],
    param_names: &[String],
    has_names: bool,
) -> Property<'tcx> {
    let mut or_disjuncts: Vec<Property<'tcx>> = Vec::new();
    for item in disjuncts {
        match item {
            AnyItem::Single(entry) => {
                let group = resolve_entry_group(tcx, def_id, entry, param_names, has_names);
                if !group.is_empty() {
                    or_disjuncts.push(Property::conjunction(group));
                }
            }
            AnyItem::And(entries) => {
                let mut group: Vec<Property<'tcx>> = Vec::new();
                for entry in entries {
                    group.extend(resolve_entry_group(
                        tcx,
                        def_id,
                        entry,
                        param_names,
                        has_names,
                    ));
                }
                if !group.is_empty() {
                    or_disjuncts.push(Property::conjunction(group));
                }
            }
        }
    }
    Property::new_or(or_disjuncts)
}

/// Resolve a single JSON `any` entry into its property group (empty on error).
fn resolve_entry_group<'tcx>(
    tcx: TyCtxt<'tcx>,
    def_id: DefId,
    entry: &JsonProperty,
    param_names: &[String],
    has_names: bool,
) -> Vec<Property<'tcx>> {
    if entry.condition.is_some() || entry.any.is_some() {
        rap_error!("Nested 'if' or 'any' inside 'any' is not supported in JSON contracts");
        return Vec::new();
    }
    let exprs = match entry.parse_args(has_names.then_some(param_names)) {
        Ok(exprs) => exprs,
        Err(err) => {
            rap_error!("JSON Contract Error: {} for tag {}", err, entry.tag);
            return Vec::new();
        }
    };
    let props = Property::parse_list(tcx, def_id, entry.tag.as_str(), &exprs);
    let mut group = Vec::new();
    for mut prop in props {
        prop.apply_kind(entry.kind.as_deref());
        group.push(prop);
    }
    group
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
    let has_names = !param_names.is_empty() && !param_names[0].chars().all(|c| c.is_ascii_digit());

    let mut results = Vec::new();
    for entry in entries {
        results.extend(entry_to_property(
            tcx,
            def_id,
            entry,
            &param_names,
            has_names,
        ));
    }
    results
}

pub(super) fn receiver_snapshot(owner: &str, method: &str) -> bool {
    json::inherited_ensures(owner, method).iter().any(|expr| {
        match syn::parse_str::<super::syntax::ReceiverSnapshot>(expr) {
            Ok(_) => true,
            Err(err) => {
                rap_error!("invalid inherited contract for {owner} on {method}: {err}");
                false
            }
        }
    })
}
