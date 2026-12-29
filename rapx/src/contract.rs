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
