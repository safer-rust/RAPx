//! Trait-method and foreign-call postcondition lookup.

use rustc_hir::def_id::DefId;
use rustc_middle::ty::{GenericArgs, TyCtxt};

use super::{
    Property,
    attr::{collect_conditional_ensures_from_attrs, collect_properties_from_named_attrs},
    place::instantiate_call_property,
};

/// An `ensures` that a callee promises only when `when` holds before the call,
/// written `#[rapx::ensures(Q, when = P)]`.
///
/// A caller adds `ensures` as facts after the call only if it proves `when` on
/// the state before the call; otherwise it adds nothing. An implementation
/// assumes `when` at entry and must establish `ensures` at exit.
#[derive(Clone, Debug)]
pub(crate) struct ConditionalEnsures<'tcx> {
    /// The premise, checked on the caller's state before the call.
    pub when: Vec<Property<'tcx>>,
    /// The promised properties.
    pub ensures: Vec<Property<'tcx>>,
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

pub(crate) fn get_trait_method_ensures<'tcx>(
    tcx: TyCtxt<'tcx>,
    def_id: DefId,
) -> Vec<Property<'tcx>> {
    let Some(trait_item_def_id) = trait_item_with_contracts(tcx, def_id) else {
        return Vec::new();
    };
    let mut ensures = if trait_item_def_id.is_local() {
        collect_properties_from_named_attrs(
            tcx,
            crate::compat::get_all_attrs(tcx, trait_item_def_id),
            def_id,
            "trait ensures",
            "ensures",
        )
    } else {
        Vec::new()
    };
    if ensures.is_empty() {
        ensures = super::json::query_trait_method_ensures(tcx, def_id);
    }
    for property in &mut ensures {
        property.set_contract_kind(super::ContractKind::Postcond);
    }
    ensures
}

pub(crate) fn get_call_ensures<'tcx>(tcx: TyCtxt<'tcx>, def_id: DefId) -> Vec<Property<'tcx>> {
    if !tcx.is_foreign_item(def_id) {
        return get_trait_method_ensures(tcx, def_id);
    }
    let mut ensures = collect_properties_from_named_attrs(
        tcx,
        crate::compat::get_all_attrs(tcx, def_id),
        def_id,
        "foreign function ensures",
        "ensures",
    );
    for property in &mut ensures {
        property.set_contract_kind(super::ContractKind::Postcond);
    }
    ensures
}

/// Conditional `ensures` of a trait method, read from the same source as
/// [`get_trait_method_ensures`].
pub(crate) fn get_trait_method_conditional_ensures<'tcx>(
    tcx: TyCtxt<'tcx>,
    def_id: DefId,
) -> Vec<ConditionalEnsures<'tcx>> {
    let Some(trait_item_def_id) = trait_item_with_contracts(tcx, def_id) else {
        return Vec::new();
    };
    // The contract is written on the trait method, so its names (such as `T`
    // in `SliceIndex<T>`) are resolved in the trait's generics.
    let mut cases = if trait_item_def_id.is_local() {
        collect_conditional_ensures_from_attrs(
            tcx,
            crate::compat::get_all_attrs(tcx, trait_item_def_id),
            trait_item_def_id,
            "trait ensures",
        )
    } else {
        Vec::new()
    };
    if cases.is_empty() {
        cases = super::json::query_trait_method_conditional_ensures(tcx, trait_item_def_id);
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
        for case in &mut cases {
            for property in case.when.iter_mut().chain(&mut case.ensures) {
                instantiate_call_property(tcx, def_id, args, property);
            }
        }
    }
    finish_conditional_ensures(cases)
}

/// Leave hazards, such as the `Alias` in `Ptr2Ref`, out of conditional
/// `ensures`, and mark the conclusions as postconditions. As for entry facts
/// (see [`Property::strip_hazards`]), a hazard is checked where the pointer is
/// used: it is neither checked as a premise nor added as a fact. A case whose
/// premise has nothing else left is dropped, so that it does not become
/// unconditional.
fn finish_conditional_ensures(cases: Vec<ConditionalEnsures<'_>>) -> Vec<ConditionalEnsures<'_>> {
    cases
        .into_iter()
        .filter_map(|case| {
            let when: Vec<_> = case
                .when
                .iter()
                .filter_map(Property::strip_hazards)
                .collect();
            let mut ensures: Vec<_> = case
                .ensures
                .iter()
                .filter_map(Property::strip_hazards)
                .collect();
            for property in &mut ensures {
                property.set_contract_kind(super::ContractKind::Postcond);
            }
            (!when.is_empty() && !ensures.is_empty())
                .then_some(ConditionalEnsures { when, ensures })
        })
        .collect()
}

/// Conditional `ensures` that apply at a call to `def_id`.
pub(crate) fn get_call_conditional_ensures<'tcx>(
    tcx: TyCtxt<'tcx>,
    def_id: DefId,
) -> Vec<ConditionalEnsures<'tcx>> {
    if !tcx.is_foreign_item(def_id) {
        return get_trait_method_conditional_ensures(tcx, def_id);
    }
    finish_conditional_ensures(collect_conditional_ensures_from_attrs(
        tcx,
        crate::compat::get_all_attrs(tcx, def_id),
        def_id,
        "foreign function ensures",
    ))
}

pub(crate) fn has_slice_offset_ensures(tcx: TyCtxt<'_>, def_id: DefId) -> bool {
    get_trait_method_ensures(tcx, def_id)
        .iter()
        .any(|property| property.kind() == Some(super::PropertyKind::SliceOffset))
}
