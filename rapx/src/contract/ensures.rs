//! Trait-method and foreign-call postcondition lookup.

use rustc_hir::def_id::DefId;
use rustc_middle::ty::{GenericArgs, TyCtxt};

use super::{Property, attr::declared_ensures, place::instantiate_call_property};

/// For `ensures(Q if P)` with an input property P, the caller must prove P
/// before the call and the implementation may assume P at entry. A boolean
/// return guard belongs to the exit formula and leaves the entry premise empty.
pub(crate) type EnsuresClause<'tcx> = super::attr::DeclarationClause<'tcx>;

impl EnsuresClause<'_> {
    pub(crate) fn has_entry_premise(&self) -> bool {
        !self.site.premise.is_empty()
    }
}

fn trait_method(tcx: TyCtxt<'_>, def_id: DefId) -> Option<(DefId, DefId)> {
    let trait_item_def_id = tcx
        .opt_associated_item(def_id)
        .and_then(|item| item.trait_item_def_id())
        .unwrap_or(def_id);
    tcx.trait_of_assoc(trait_item_def_id)
        .map(|owner| (owner, trait_item_def_id))
}

/// Read obligations in the declaring trait's signature. Reading a promise
/// here does not grant permission to assume it at a call site.
pub(super) fn trait_obligations<'tcx>(
    tcx: TyCtxt<'tcx>,
    trait_item_def_id: DefId,
) -> Vec<EnsuresClause<'tcx>> {
    // The contract is written on the trait method, so its names (such as `T`
    // in `SliceIndex<T>`) are resolved in the trait's generics.
    let mut clauses = declared_ensures(tcx, trait_item_def_id, "trait ensures");
    if clauses.is_empty() {
        clauses = super::json::query_trait_method_ensures(tcx, trait_item_def_id);
    }
    finish_ensures(clauses)
}

pub(crate) fn instantiate_trait_ensures<'tcx>(
    tcx: TyCtxt<'tcx>,
    def_id: DefId,
    clauses: &mut [EnsuresClause<'tcx>],
) {
    // An implementation sees the trait's generics through its trait reference,
    // e.g. `T` is `[U]` in `impl<U> SliceIndex<[U]> for usize`.
    if let Some(impl_id) = tcx.impl_of_assoc(def_id)
        && let Some(trait_ref) = tcx.impl_opt_trait_ref(impl_id)
    {
        let trait_args = trait_ref.instantiate_identity().skip_norm_wip().args;
        let args =
            GenericArgs::identity_for_item(tcx, def_id).rebase_onto(tcx, impl_id, trait_args);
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
    let Some((owner, item)) = trait_method(tcx, def_id) else {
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

/// Mark the promised properties as postconditions, and leave hazards, such as
/// the `Alias` in `Ptr2Ref`, out of conditional clauses. As for entry facts
/// (see [`Property::strip_hazards`]), such a hazard is checked where the
/// pointer is used: it is neither checked as a premise nor added as a fact. A
/// clause whose premise has nothing else left is dropped, so that it does not
/// become unconditional.
fn finish_ensures(clauses: Vec<EnsuresClause<'_>>) -> Vec<EnsuresClause<'_>> {
    clauses
        .into_iter()
        .filter_map(|mut clause| {
            if clause
                .site
                .premise
                .iter()
                .chain(&clause.properties)
                .any(|p| p.contains_kind(super::PropertyKind::Unknown))
            {
                return None;
            }
            if clause.has_entry_premise() {
                clause.site.premise = clause
                    .site
                    .premise
                    .iter()
                    .filter_map(Property::strip_hazards)
                    .collect();
                if clause.site.premise.is_empty() {
                    return None;
                }
                clause.properties = clause
                    .properties
                    .iter()
                    .filter_map(Property::strip_hazards)
                    .collect();
            }
            for property in &mut clause.properties {
                property.set_contract_kind(super::ContractKind::Postcond);
            }
            (!clause.properties.is_empty()).then_some(clause)
        })
        .collect()
}

/// A return guard is an exit implication, never a premise at function entry.
/// Lower Q if return == b to (return != b) || Q for both callers and impls.
pub(super) fn guard_return<'tcx>(
    tcx: TyCtxt<'tcx>,
    method: DefId,
    expected: bool,
    properties: &mut Vec<Property<'tcx>>,
) -> bool {
    use super::{ContractExpr, ContractPlace, NumericPredicate, RelOp};
    if !tcx
        .fn_sig(method)
        .skip_binder()
        .output()
        .skip_binder()
        .is_bool()
    {
        return false;
    }
    let opposite = Property::from_numeric_predicates(vec![NumericPredicate::new(
        ContractExpr::Place(ContractPlace::local(0, vec![])),
        RelOp::Ne,
        ContractExpr::Const(expected.into()),
    )]);
    let conclusion = Property::conjunction(std::mem::take(properties));
    properties.push(Property::new_or(vec![opposite, conclusion]));
    true
}

/// An inherited guarantee belongs to the unsafe subtrait, never to all
/// implementations of the method. Require a direct positive Self bound.
pub(crate) fn receiver_snapshot(tcx: TyCtxt<'_>, owner: DefId, method: DefId) -> bool {
    use crate::util::name::public_def_path;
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
    if super::json::receiver_snapshot(&public_def_path(tcx, owner), &path) {
        return true;
    }
    let short = format!("{}::{}", tcx.item_name(parent), tcx.item_name(method));
    super::attr::declaration_attrs(tcx, owner)
        .iter()
        .any(|attr| {
            let text = crate::compat::attribute_to_string(attr);
            let Ok(Some((name, attr))) = super::syntax::scoped_attribute(&text, &["traits"]) else {
                return false;
            };
            if name != "ensures" {
                return false;
            }
            match attr.parse_args::<super::syntax::InheritedEnsures>() {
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
