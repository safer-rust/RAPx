//! Compiler bindings for the contract IR defined by safety-tags.
//! The host resolves source names and instantiates types, definitions and regions.

pub(crate) mod attr;
pub(crate) mod loop_annotations;
pub(crate) mod place;
pub(crate) mod registry;
pub(crate) mod resolve;
mod rust_predicate;
pub(crate) use rust_predicate::{RustPredicate, generic_tag_matches};
pub(crate) mod type_invariants;

pub(crate) use safety_tags::{ContractKind, PropertyKind, is_static_lifetime_ident, spec};

use crate::analysis::safety_flow::RawPtrAccess;
use rustc_hir::def_id::DefId;
use rustc_middle::{
    mir::Local,
    ty::{Region, Ty, TyCtxt},
};

use safety_tags::ir;
pub(crate) use safety_tags::{
    expression::{BinOp, UnaryOp},
    ir::{ContractPlace, ContractProjection, PlaceBase},
    numeric::RelOp,
};
pub(crate) type ContractClause<'tcx, Site> = ir::ContractClause<Property<'tcx>, Site>;
pub(crate) type ContractExpr<'tcx> = ir::ContractExpr<Ty<'tcx>, DefId>;
pub(crate) type NumericPredicate<'tcx> = ir::NumericPredicate<Ty<'tcx>, DefId>;
pub(crate) type PropertyArg<'tcx> = ir::PropertyArg<Ty<'tcx>, DefId, Region<'tcx>>;
pub(crate) type Property<'tcx> = ir::Property<Ty<'tcx>, DefId, Region<'tcx>>;
pub(crate) type AtomProperty<'tcx> = ir::AtomProperty<Ty<'tcx>, DefId, Region<'tcx>>;
pub(crate) type AndProperty<'tcx> = ir::AndProperty<Ty<'tcx>, DefId, Region<'tcx>>;
pub(crate) type OrProperty<'tcx> = ir::OrProperty<Ty<'tcx>, DefId, Region<'tcx>>;

/// Contracts on a trait method are declared on the trait, even for a resolved impl.
pub(crate) fn trait_method_or_self(tcx: TyCtxt<'_>, id: DefId) -> DefId {
    tcx.opt_associated_item(id)
        .and_then(|item| item.trait_item_def_id())
        .unwrap_or(id)
}

pub(crate) trait MirBase {
    fn to_local(&self) -> Local;
}
impl MirBase for PlaceBase {
    /// The MIR local this base denotes (`Return` ⇔ `Local(0)`, `Arg(n)` ⇔ `Local(n + 1)`).
    fn to_local(&self) -> Local {
        match self {
            PlaceBase::Return => Local::from_usize(0),
            PlaceBase::Arg(n) => Local::from_usize(*n + 1),
            PlaceBase::Local(n) => Local::from_usize(*n),
        }
    }
}

/// Writable used the internal name WriteAccess in safety-tags 0.12.3.
pub(crate) const WRITABLE: PropertyKind = PropertyKind::WriteAccess;

/// Direct stores and call effects share the same write-permission obligation.
pub(crate) fn writable<'tcx>(
    target: PropertyArg<'tcx>,
    count: Option<PropertyArg<'tcx>>,
) -> Property<'tcx> {
    let args = std::iter::once(target).chain(count).collect();
    let mut property = Property::new_atom(WRITABLE, args);
    property.set_contract_kind(ContractKind::Hazard);
    property
}

/// The checkpoint and its induction proof must agree on the accessed range.
pub(crate) fn raw_ptr_deref_requirements<'tcx>(
    place: ContractPlace,
    pointee: Ty<'tcx>,
    access: RawPtrAccess,
) -> Vec<Property<'tcx>> {
    let target = PropertyArg::Expr(ContractExpr::Place(place));
    let ty = PropertyArg::Ty(pointee);
    let count = PropertyArg::Expr(ContractExpr::Const(1));
    let range_args = || vec![target.clone(), ty.clone(), count.clone()];

    let is_ref = matches!(access, RawPtrAccess::SharedRef | RawPtrAccess::MutRef);
    let mut properties = Vec::new();
    if is_ref {
        properties.push(Property::new_atom(PropertyKind::Init, range_args()));
        properties.push(Property::new_atom(
            PropertyKind::NonNull,
            vec![target.clone()],
        ));
    }
    properties.extend([
        Property::new_atom(PropertyKind::Allocated, range_args()),
        Property::new_atom(PropertyKind::InBound, range_args()),
        Property::new_atom(PropertyKind::Align, vec![target.clone(), ty.clone()]),
    ]);
    if access == RawPtrAccess::Write {
        properties.push(writable(target.clone(), None));
    }
    if is_ref {
        let mut alias = Property::new_atom(PropertyKind::Alias, vec![target.clone()]);
        alias.set_contract_kind(ContractKind::Hazard);
        properties.push(alias);
    }
    if access == RawPtrAccess::Read {
        properties.push(Property::new_atom(PropertyKind::Typed, vec![target, ty]));
    }
    properties
}
