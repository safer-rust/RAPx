//! Rust lifetime relationships used to establish VM allocation liveness.

#[cfg(not(rapx_ty_kind_ref))]
use crate::compat::TyKindRef as _;
use crate::util::mir_utils;
use rustc_abi::{FieldIdx, VariantIdx};
use rustc_data_structures::{fx::FxHashSet, smallvec::SmallVec};
use rustc_hir::{def::DefKind, def_id::DefId};
use rustc_infer::infer::outlives::env::OutlivesEnvironment;
use rustc_middle::ty::{
    Region, RegionKind, Ty, TyCtxt, TyKind,
    outlives::{Component, push_outlives_components},
};

/// Whether `src` outlives `ret` (`src: ret`).
///
/// `'static` and reflexivity are handled structurally; declared where-clauses
/// (`'a: 'b`) are resolved via rustc's `FreeRegionMap` (which also computes the
/// transitive closure). Anything else is treated as *not* outlives.
pub(crate) fn region_outlives<'tcx>(
    tcx: TyCtxt<'tcx>,
    def_id: DefId,
    src: Region<'tcx>,
    ret: Region<'tcx>,
) -> bool {
    match (src.kind(), ret.kind()) {
        (RegionKind::ReStatic, _) => true,
        (_, RegionKind::ReStatic) => false,
        _ => {
            if src == ret {
                return true;
            }
            if !src.is_free() || !ret.is_free() {
                return false;
            }
            free_region_outlives(tcx, def_id, src, ret)
        }
    }
}

/// Consult the function's declared outlives constraints (where-clauses) via
/// rustc's `FreeRegionMap`, which records `'a: 'b` bounds and their transitive
/// closure. `sub_free_regions(r_a, r_b)` tests `r_a <= r_b` (i.e. `r_b: r_a`),
/// so `src: ret` is `sub_free_regions(ret, src)`.
fn free_region_outlives<'tcx>(
    tcx: TyCtxt<'tcx>,
    def_id: DefId,
    src: Region<'tcx>,
    ret: Region<'tcx>,
) -> bool {
    let param_env = tcx.param_env(def_id);
    let env = OutlivesEnvironment::from_normalized_bounds(
        param_env,
        Vec::new(),
        std::iter::empty(),
        FxHashSet::default(),
    );
    env.free_region_map().sub_free_regions(tcx, ret, src)
}

/// Whether `src_region` provably outlives `demand` via the well-formedness of a
/// reference parameter `&'r Self<'a>`: the reference requires its pointee's
/// regions to outlive `'r` (`'a: 'r`), which the where-clause-only
/// [`region_outlives`] cannot see.  This holds when `demand` is exactly the
/// reference's own region `'r` and `src_region` is one of the pointee's outlives
/// components.
pub(crate) fn region_outlives_implied<'tcx>(
    tcx: TyCtxt<'tcx>,
    src_region: Region<'tcx>,
    self_ty: Ty<'tcx>,
    demand: Region<'tcx>,
) -> bool {
    let TyKind::Ref(ref_region, pointee, _) = self_ty.kind_ref() else {
        return false;
    };
    if *ref_region != demand {
        return false;
    }
    let mut out: SmallVec<[Component<TyCtxt<'tcx>>; 4]> = SmallVec::new();
    push_outlives_components(tcx, *pointee, &mut out);
    out.iter()
        .any(|c| matches!(c, Component::Region(r) if *r == src_region))
}

/// The function's signature with late-bound regions liberated to free
/// `ReLateParam`s, so reference regions are comparable (MIR erases them to
/// `ReErased`).
fn liberate_fn_sig<'tcx>(
    tcx: TyCtxt<'tcx>,
    def_id: DefId,
) -> Option<rustc_middle::ty::FnSig<'tcx>> {
    if !matches!(tcx.def_kind(def_id), DefKind::Fn | DefKind::AssocFn) {
        return None;
    }
    let fn_sig = tcx.fn_sig(def_id).instantiate_identity();
    let fn_sig = fn_sig.skip_norm_wip();
    Some(tcx.liberate_late_bound_regions(def_id, fn_sig))
}

/// The reference region of `def_id`'s return type (`&'r T` → `Some('r)`).
pub(crate) fn fn_return_region<'tcx>(tcx: TyCtxt<'tcx>, def_id: DefId) -> Option<Region<'tcx>> {
    fn_return_region_at(tcx, def_id, &[])
}

/// The region of the reference stored at `path` in `def_id`'s return value
/// (`(&'a T, &'b U)` with the path to element 1 → `Some('b)`).
pub(crate) fn fn_return_region_at<'tcx>(
    tcx: TyCtxt<'tcx>,
    def_id: DefId,
    path: &[(VariantIdx, FieldIdx)],
) -> Option<Region<'tcx>> {
    let mut ty = liberate_fn_sig(tcx, def_id)?.output();
    for &(variant, field) in path {
        ty = match ty.kind_ref() {
            TyKind::Tuple(fields) => *fields.get(field.as_usize())?,
            TyKind::Array(elem_ty, _) => *elem_ty,
            TyKind::Adt(adt, args) => {
                mir_utils::field_ty(tcx, adt.variants().get(variant)?.fields.get(field)?, args)
            }
            _ => return None,
        };
    }
    match ty.kind_ref() {
        TyKind::Ref(region, _, _) => Some(*region),
        _ => None,
    }
}

/// The type of `def_id`'s argument at `index`.
pub(crate) fn fn_arg_ty<'tcx>(tcx: TyCtxt<'tcx>, def_id: DefId, index: usize) -> Option<Ty<'tcx>> {
    liberate_fn_sig(tcx, def_id)?.inputs().get(index).copied()
}
