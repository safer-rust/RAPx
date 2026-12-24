//! Targets and obligations collected from unsafe trait implementations.

use rustc_hir::def_id::DefId;
use rustc_middle::ty::{Ty, TyCtxt};

use crate::contract::{
    Property, PropertyKind,
    attr::{expand_compound, find_compound, get_struct_invariants_from_annotation},
    registry::{EnsuresClause, query_trait_ensures},
};
use safety_tags::json::JsonProperty;

/// Obligations from an unsafe trait implementation.
///
/// `Send` and `Sync` use type-level obligations. Other unsafe traits use
/// method-level `ensures` contracts.
#[derive(Clone)]
pub(crate) struct TraitEnsurance<'tcx> {
    /// The trait being implemented.
    pub def_id: DefId,
    /// Implementation block, including its generic bounds.
    pub impl_def_id: DefId,
    /// Implementing type, when it resolves to an ADT.
    pub self_ty_def_id: Option<DefId>,
    /// Type-level or method-level obligations.
    pub kind: TraitEnsuranceKind<'tcx>,
}

/// What a [`TraitEnsurance`] must verify.
#[derive(Clone)]
pub(crate) enum TraitEnsuranceKind<'tcx> {
    /// `Send` or `Sync` obligations from the bundled trait template.
    Marker(MarkerTraitKind, Vec<Property<'tcx>>),
    /// Unsafe trait `ensures` clauses grouped by method name.
    Unsafe(Vec<(String, Vec<EnsuresClause<'tcx>>)>),
}

/// Which marker trait an `unsafe impl` is claiming safety for.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum MarkerTraitKind {
    Send,
    Sync,
}

/// Resolve whether an `unsafe impl` is implementing the `Send`/`Sync` marker trait.
pub(super) fn marker_trait_kind(tcx: TyCtxt<'_>, trait_def_id: DefId) -> Option<MarkerTraitKind> {
    if tcx.get_diagnostic_item(rustc_span::sym::Send) == Some(trait_def_id) {
        Some(MarkerTraitKind::Send)
    } else if tcx.get_diagnostic_item(rustc_span::sym::Sync) == Some(trait_def_id) {
        Some(MarkerTraitKind::Sync)
    } else {
        None
    }
}

/// Generate the type-level `ensures` obligations for a marker-trait impl from
/// the bundled `std-trait.json` template, substituting `ty:Self` with
/// the implementing type.
pub(super) fn build_marker_trait_obligations<'tcx>(
    tcx: TyCtxt<'tcx>,
    self_ty_def_id: Option<DefId>,
    trait_kind: MarkerTraitKind,
) -> Vec<Property<'tcx>> {
    let Some(self_ty_def_id) = self_ty_def_id else {
        return Vec::new();
    };
    let self_ty = tcx.type_of(self_ty_def_id).skip_binder();

    let trait_def_id = match trait_kind {
        MarkerTraitKind::Send => tcx.get_diagnostic_item(rustc_span::sym::Send),
        MarkerTraitKind::Sync => tcx.get_diagnostic_item(rustc_span::sym::Sync),
    };
    let Some(trait_def_id) = trait_def_id else {
        return Vec::new();
    };

    query_trait_ensures(tcx, trait_def_id)
        .iter()
        .filter_map(|entry| build_type_atom(tcx, self_ty_def_id, entry, self_ty))
        .collect()
}

/// Build a single type-level obligation from a `std-trait.json` entry,
/// substituting `ty:Self` with `self_ty`.  Supports the `any` disjunction and
/// falls back to named compound properties (`expand_compound`) for tags that are
/// not built-in primitives.
fn build_type_atom<'tcx>(
    tcx: TyCtxt<'tcx>,
    def_id: DefId,
    entry: &JsonProperty,
    self_ty: Ty<'tcx>,
) -> Option<Property<'tcx>> {
    entry.trait_property(self_ty, |entry| {
        let mut exprs = entry.parse_args(None).ok()?;
        if let Some(spec) = find_compound(def_id.krate, &entry.tag) {
            for role in spec.param_tys.iter().skip(exprs.len()) {
                if role != "Ptr" {
                    return None;
                }
                let field = extract_tamed_field(tcx, def_id)?;
                exprs.push(syn::parse_str(&field).ok()?);
            }
        }
        expand_compound(tcx, def_id, &entry.tag, &exprs)
    })
}

/// The raw-pointer field name a struct declares via `#[rapx::invariant(Allocated(field))]`
/// or `#[rapx::invariant(Owning(field))]`, used to bind a `TamedRawPtr` compound's
/// `Ptr` parameter.
fn extract_tamed_field<'tcx>(tcx: TyCtxt<'tcx>, def_id: DefId) -> Option<String> {
    let invariants = get_struct_invariants_from_annotation(tcx, def_id);
    invariants
        .iter()
        .find(|p| {
            matches!(
                p.kind(),
                Some(PropertyKind::Allocated | PropertyKind::Owning)
            )
        })
        .and_then(|p| p.args().first())
        .and_then(|a| crate::contract::place::field_name_from_arg(tcx, def_id, a))
}
