//! Trait-method and foreign-call postcondition lookup.

use rustc_hir::def_id::DefId;
use rustc_middle::ty::{GenericArgs, TyCtxt};

use super::{Property, attr::collect_ensures_from_attrs, place::instantiate_call_property};

/// One `ensures` clause of a callee: `#[rapx::ensures(Q)]`, or
/// `#[rapx::ensures(Q, when = P)]` for a promise that holds only when `P`
/// holds before the call. An unconditional clause has an empty `when`.
///
/// A caller adds `ensures` as facts after the call when `when` is empty or
/// proved on the state before the call; otherwise it adds nothing. An
/// implementation assumes `when` at entry and must establish `ensures` at exit.
#[derive(Clone, Debug)]
pub(crate) struct EnsuresClause<'tcx> {
    /// The premise, checked on the caller's state before the call.
    pub when: Vec<Property<'tcx>>,
    /// The promised properties.
    pub ensures: Vec<Property<'tcx>>,
}

impl EnsuresClause<'_> {
    pub(crate) fn is_conditional(&self) -> bool {
        !self.when.is_empty()
    }
}

fn trait_item_with_contracts(tcx: TyCtxt<'_>, def_id: DefId) -> Option<DefId> {
    let trait_item_def_id = tcx
        .opt_associated_item(def_id)
        .and_then(|item| item.trait_item_def_id())
        .unwrap_or(def_id);
    tcx.trait_of_assoc(trait_item_def_id)
        .is_some()
        .then_some(trait_item_def_id)
}

/// The `ensures` clauses of a trait method, from its attributes or else from
/// the bundled std trait contracts.
pub(crate) fn get_trait_method_ensures<'tcx>(
    tcx: TyCtxt<'tcx>,
    def_id: DefId,
) -> Vec<EnsuresClause<'tcx>> {
    let Some(trait_item_def_id) = trait_item_with_contracts(tcx, def_id) else {
        return Vec::new();
    };
    // The contract is written on the trait method, so its names (such as `T`
    // in `SliceIndex<T>`) are resolved in the trait's generics.
    let mut clauses = if trait_item_def_id.is_local() {
        collect_ensures_from_attrs(
            tcx,
            crate::compat::get_all_attrs(tcx, trait_item_def_id),
            trait_item_def_id,
            "trait ensures",
        )
    } else {
        Vec::new()
    };
    if clauses.is_empty() {
        clauses = super::json::query_trait_method_ensures(tcx, trait_item_def_id);
    }
    // An implementation sees the trait's generics through its trait reference,
    // e.g. `T` is `[U]` in `impl<U> SliceIndex<[U]> for usize`.
    if def_id != trait_item_def_id
        && let Some(impl_id) = tcx.impl_of_assoc(def_id)
        && let Some(trait_ref) = tcx.impl_opt_trait_ref(impl_id)
    {
        let trait_args = trait_ref.instantiate_identity().skip_norm_wip().args;
        let args =
            GenericArgs::identity_for_item(tcx, def_id).rebase_onto(tcx, impl_id, trait_args);
        for clause in &mut clauses {
            for property in clause.when.iter_mut().chain(&mut clause.ensures) {
                instantiate_call_property(tcx, def_id, args, property);
            }
        }
    }
    finish_ensures(clauses)
}

/// The `ensures` clauses that apply at a call to `def_id`.
pub(crate) fn get_call_ensures<'tcx>(tcx: TyCtxt<'tcx>, def_id: DefId) -> Vec<EnsuresClause<'tcx>> {
    if !tcx.is_foreign_item(def_id) {
        return get_trait_method_ensures(tcx, def_id);
    }
    finish_ensures(collect_ensures_from_attrs(
        tcx,
        crate::compat::get_all_attrs(tcx, def_id),
        def_id,
        "foreign function ensures",
    ))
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
            if clause.is_conditional() {
                clause.when = clause
                    .when
                    .iter()
                    .filter_map(Property::strip_hazards)
                    .collect();
                if clause.when.is_empty() {
                    return None;
                }
                clause.ensures = clause
                    .ensures
                    .iter()
                    .filter_map(Property::strip_hazards)
                    .collect();
            }
            for property in &mut clause.ensures {
                property.set_contract_kind(super::ContractKind::Postcond);
            }
            (!clause.ensures.is_empty()).then_some(clause)
        })
        .collect()
}

pub(crate) fn has_slice_offset_ensures(tcx: TyCtxt<'_>, def_id: DefId) -> bool {
    get_trait_method_ensures(tcx, def_id)
        .iter()
        .filter(|clause| !clause.is_conditional())
        .flat_map(|clause| &clause.ensures)
        .any(|property| property.kind() == Some(super::PropertyKind::SliceOffset))
}
