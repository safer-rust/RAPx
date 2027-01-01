//! Collect contracts for one compilation and look up trait and API obligations.

use super::{
    Property, PropertyKind,
    attr::{
        CollectedProperties, DeclarationClause, declared_ensures, get_call_requires_from_annotation,
    },
    loop_annotations::{self, CollectedLoops},
    place::instantiate_call_property,
    resolve::{parse_list, returns_bool},
};
use crate::compat::{FxHashMap, GenericArgsRef};
use crate::def_ids::is_std_api;
use crate::util::name::{parse_signature, public_def_path};
use rustc_hir::def_id::DefId;
use rustc_middle::ty::{GenericArgs, TyCtxt};
use safety_tags::{
    ir::finish_ensures,
    json::{self, JsonProperty, get_std_trait_method, load_std_contracts_json},
    syntax,
};

pub(crate) struct ContractRegistry<'tcx> {
    tcx: TyCtxt<'tcx>,
    requires: FxHashMap<DefId, CollectedProperties<'tcx>>,
    traits: FxHashMap<DefId, Vec<(String, Vec<EnsuresClause<'tcx>>)>>,
    loops: FxHashMap<DefId, CollectedLoops<'tcx>>,
}

impl<'tcx> ContractRegistry<'tcx> {
    pub(crate) fn new(tcx: TyCtxt<'tcx>) -> Self {
        Self {
            tcx,
            requires: FxHashMap::default(),
            loops: FxHashMap::default(),
            traits: FxHashMap::default(),
        }
    }

    pub(crate) fn requires(&mut self, id: DefId) -> &CollectedProperties<'tcx> {
        self.requires.entry(id).or_insert_with(|| {
            let collected = get_call_requires_from_annotation(self.tcx, id);
            for diagnostic in &collected.diagnostics {
                rap_error!("{}", diagnostic.display(self.tcx));
            }
            collected
        })
    }

    /// Prefer the declaration, including any diagnostics. Empty library entries
    /// carry an unknown obligation so the call keeps its checkpoint.
    pub(crate) fn direct_requires(&mut self, id: DefId) -> Option<CollectedProperties<'tcx>> {
        let mut requirements = self.requires(id).clone();
        if requirements.is_empty() {
            // A local implementation can implement a standard-library trait.
            if !is_std_api(self.tcx, super::trait_method_or_self(self.tcx, id)) {
                return None;
            }
            requirements.properties = query_json_contracts(self.tcx, id)?;
        }
        Some(requirements)
    }

    /// Specialize a direct call without assuming anything about nested calls.
    /// Proofs requiring complete contracts cannot use a partial declaration.
    pub(crate) fn instantiated_requires(
        &mut self,
        caller: DefId,
        callee: DefId,
        args: GenericArgsRef<'tcx>,
    ) -> Option<Vec<Property<'tcx>>> {
        let mut requirements = self.direct_requires(callee)?;
        if !requirements.diagnostics.is_empty() || requirements.properties.is_empty() {
            return None;
        }
        for property in &mut requirements.properties {
            instantiate_call_property(self.tcx, caller, args, property);
        }
        Some(requirements.properties)
    }

    /// All implementations share a declaration. Rebind its generics only
    /// when checking an individual method body.
    pub(crate) fn trait_obligations(&mut self, id: DefId) -> &[(String, Vec<EnsuresClause<'tcx>>)] {
        self.traits.entry(id).or_insert_with(|| {
            self.tcx
                .associated_items(id)
                .in_definition_order()
                .filter(|item| item.is_fn())
                .filter_map(|item| {
                    let clauses = trait_obligations(self.tcx, item.def_id);
                    (!clauses.is_empty()).then(|| (self.tcx.def_path_str(item.def_id), clauses))
                })
                .collect()
        })
    }

    pub(crate) fn loops(&mut self, id: DefId) -> &CollectedLoops<'tcx> {
        self.loops
            .entry(id)
            .or_insert_with(|| loop_annotations::collect(self.tcx, id))
    }
}

/// For `ensures(Q if P)` with an input property P, the caller must prove P
/// before the call and the implementation may assume P at entry. A boolean
/// return guard belongs to the exit formula and leaves the entry premise empty.
pub(crate) type EnsuresClause<'tcx> = DeclarationClause<'tcx>;

/// Read obligations in the declaring trait's signature. Reading a promise
/// here does not grant permission to assume it at a call site.
fn trait_obligations<'tcx>(
    tcx: TyCtxt<'tcx>,
    trait_item_def_id: DefId,
) -> Vec<EnsuresClause<'tcx>> {
    // The contract is written on the trait method, so its names (such as `T`
    // in `SliceIndex<T>`) are resolved in the trait's generics.
    let mut clauses = declared_ensures(tcx, trait_item_def_id, "trait ensures");
    if clauses.is_empty() {
        clauses = query_trait_method_ensures(tcx, trait_item_def_id);
    }
    finish_ensures(clauses)
}

/// Rebind both halves of a trait contract through the same trait reference.
/// In `impl<U> SliceIndex<[U]> for usize`, the trait's `T` denotes `[U]`.
fn trait_method_args<'tcx>(tcx: TyCtxt<'tcx>, def_id: DefId) -> Option<GenericArgsRef<'tcx>> {
    let impl_id = tcx.impl_of_assoc(def_id)?;
    let trait_ref = tcx.impl_opt_trait_ref(impl_id)?;
    let args = trait_ref.instantiate_identity().skip_norm_wip().args;
    Some(GenericArgs::identity_for_item(tcx, def_id).rebase_onto(tcx, impl_id, args))
}

pub(crate) fn instantiate_trait_ensures<'tcx>(
    tcx: TyCtxt<'tcx>,
    def_id: DefId,
    clauses: &mut [EnsuresClause<'tcx>],
) {
    if let Some(args) = trait_method_args(tcx, def_id) {
        for clause in clauses {
            for property in clause.site.premise.iter_mut().chain(&mut clause.properties) {
                instantiate_call_property(tcx, def_id, args, property);
            }
        }
    }
}

/// Only an unsafe trait imposes a safety obligation on implementors.
/// An unsafe method on a safe trait only obligates its caller. Check the
/// declaring trait even when dispatch already selected an implementation.
pub(crate) fn trusted_trait_ensures<'tcx>(
    tcx: TyCtxt<'tcx>,
    def_id: DefId,
) -> Vec<EnsuresClause<'tcx>> {
    let item = super::trait_method_or_self(tcx, def_id);
    let Some(owner) = tcx.trait_of_assoc(item) else {
        return Vec::new();
    };
    if !tcx.trait_def(owner).safety.is_unsafe() {
        return Vec::new();
    }
    let mut clauses = trait_obligations(tcx, item);
    if def_id != item {
        instantiate_trait_ensures(tcx, def_id, &mut clauses);
    }
    clauses
}

pub(crate) fn get_call_ensures<'tcx>(tcx: TyCtxt<'tcx>, def_id: DefId) -> Vec<EnsuresClause<'tcx>> {
    if tcx.is_foreign_item(def_id) {
        finish_ensures(declared_ensures(tcx, def_id, "foreign function ensures"))
    } else {
        trusted_trait_ensures(tcx, def_id)
    }
}

/// An inherited guarantee belongs to the unsafe subtrait, never to all
/// implementations of the method. Require a direct positive Self bound.
pub(crate) fn receiver_snapshot(tcx: TyCtxt<'_>, owner: DefId, method: DefId) -> bool {
    use rustc_middle::ty::{ClausePolarity, TyKind};
    let Some(parent) = tcx.trait_of_assoc(method) else {
        return false;
    };
    if !tcx.trait_def(owner).safety.is_unsafe()
        || !tcx.clauses_of(owner).clauses.iter().any(|(clause, _)| {
            clause.as_trait_clause().is_some_and(|bound| {
                bound.def_id() == parent
                    && bound.skip_binder().polarity == ClausePolarity::Positive
                    && matches!(bound.self_ty().skip_binder().kind(), TyKind::Param(p) if p.index == 0)
            })
        })
    {
        return false;
    }
    let path = public_def_path(tcx, method);
    let owner_path = public_def_path(tcx, owner);
    match json::receiver_snapshot(&owner_path, &path) {
        Ok(true) => return true,
        Ok(false) => {}
        Err(err) => {
            rap_error!("invalid inherited contract for {owner_path} on {path}: {err}");
        }
    }
    let short = format!("{}::{}", tcx.item_name(parent), tcx.item_name(method));
    super::attr::declaration_attrs(tcx, owner)
        .iter()
        .any(|attr| {
            let text = crate::compat::attribute_to_string(attr);
            let Ok(Some((name, attr))) = syntax::scoped_attribute(&text, &["traits"]) else {
                return false;
            };
            if name != "ensures" {
                return false;
            }
            match attr.parse_args::<syntax::InheritedEnsures>() {
                Ok(decl) => {
                    let declared = decl
                        .0
                        .segments
                        .iter()
                        .map(|s| s.ident.to_string())
                        .collect::<Vec<_>>()
                        .join("::");
                    declared == path || declared == short
                }
                Err(err) => {
                    rap_error!(
                        "invalid inherited ensures on {}: {err}",
                        tcx.def_path_str(owner)
                    );
                    false
                }
            }
        })
}

pub(crate) fn inherited_snapshots(tcx: TyCtxt<'_>, owner: DefId) -> Vec<DefId> {
    let mut methods = Vec::new();
    for (clause, _) in tcx.clauses_of(owner).clauses.iter() {
        let Some(bound) = clause.as_trait_clause() else {
            continue;
        };
        if bound.def_id() == owner {
            continue;
        }
        for item in tcx.associated_items(bound.def_id()).in_definition_order() {
            if item.is_fn()
                && receiver_snapshot(tcx, owner, item.def_id)
                && !methods.contains(&item.def_id)
            {
                methods.push(item.def_id);
            }
        }
    }
    methods
}

pub(crate) fn get_std_contracts_from_json(
    tcx: TyCtxt<'_>,
    def_id: DefId,
) -> Option<&'static [JsonProperty]> {
    let lookup_def_id = super::trait_method_or_self(tcx, def_id);
    let cleaned_path_name = public_def_path(tcx, lookup_def_id);
    json::requirements(&cleaned_path_name)
}

/// The `ensures` clauses of a standard-library trait method. An entry with
/// `if` is a conditional clause.
fn query_trait_method_ensures<'tcx>(tcx: TyCtxt<'tcx>, def_id: DefId) -> Vec<EnsuresClause<'tcx>> {
    let path = public_def_path(tcx, super::trait_method_or_self(tcx, def_id));
    let Some(method) = get_std_trait_method(&path) else {
        return Vec::new();
    };
    let (param_names, _) = parse_signature(tcx, def_id);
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
        match safety_tags::bind::bind_ensures(
            entry,
            condition,
            None,
            |leaf| entry_to_property(tcx, def_id, leaf, names),
            || returns_bool(tcx, def_id),
        ) {
            Ok(clause) => clauses.push(clause),
            Err(safety_tags::bind::DeclarationError::NonBooleanReturn) => {
                rap_error!("std trait contract {path}: expected a bool return type");
            }
            Err(error) => {
                rap_error!("std trait contract {path} ({}): {error:?}", entry.tag);
            }
        }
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
            let props = parse_list(tcx, def_id, &leaf.tag, &exprs);
            if props
                .iter()
                .any(|prop| prop.contains_kind(PropertyKind::Unknown))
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
            vec![Property::new_simple(PropertyKind::Unknown)]
        })
}

/// Bind trait requirements in the declaring signature before substituting
/// the implementation's types. API entries use the callee's own signature.
pub(crate) fn query_json_contracts<'tcx>(
    tcx: TyCtxt<'tcx>,
    def_id: DefId,
) -> Option<Vec<Property<'tcx>>> {
    let declaration = super::trait_method_or_self(tcx, def_id);
    let path = public_def_path(tcx, declaration);
    let entries = json::requirements(&path)?;
    if declaration != def_id
        && get_std_trait_method(&path).is_some()
        && let Some(args) = trait_method_args(tcx, def_id)
    {
        let mut properties = parse_json_contracts(tcx, declaration, entries);
        for property in &mut properties {
            instantiate_call_property(tcx, def_id, args, property);
        }
        return Some(properties);
    }
    Some(parse_json_contracts(tcx, def_id, entries))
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
    if entries.is_empty() {
        return vec![Property::new_simple(PropertyKind::Unknown)];
    }
    let (param_names, _) = parse_signature(tcx, def_id);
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
    // A nullable pointer conversion returns None without accessing memory.
    // Older templates list Null and the non-null obligations side by side.
    if crate::def_ids::other_api::pointer_reference_method(tcx, def_id)
        .is_some_and(|(_, nullable)| nullable)
        && !results.is_empty()
        && !results
            .iter()
            .any(|p| matches!(p, Property::Or(_)) && p.contains_kind(super::PropertyKind::Null))
    {
        results.retain(|p| p.kind() != Some(super::PropertyKind::Null));
        let null = Property::new_atom(
            super::PropertyKind::Null,
            vec![super::PropertyArg::Expr(super::ContractExpr::Place(
                super::ContractPlace::arg(0),
            ))],
        );
        return vec![Property::new_or(vec![null, Property::conjunction(results)])];
    }
    results
}
