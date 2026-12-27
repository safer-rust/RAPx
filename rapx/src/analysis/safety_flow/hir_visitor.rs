use rustc_hir::{
    Block, BlockCheckMode, BodyId, UnsafeSource,
    intravisit::{self, Visitor},
};
use rustc_middle::ty::TyCtxt;

/// Cheap candidate filter before querying optimized MIR.
pub fn hir_contains_unsafe(tcx: TyCtxt<'_>, id: BodyId) -> bool {
    let def_id = tcx.hir_body_owner_def_id(id).to_def_id();
    if matches!(
        tcx.def_kind(def_id),
        rustc_hir::def::DefKind::Fn | rustc_hir::def::DefKind::AssocFn
    ) && super::is_unsafe_fn(tcx, def_id)
    {
        return true;
    }
    let mut visitor = UnsafeBlocks::<true>(0);
    visitor.visit_body(tcx.hir_body(id));
    visitor.0 != 0
}

pub(crate) fn unsafe_block_count(tcx: TyCtxt<'_>, id: BodyId) -> usize {
    let mut visitor = UnsafeBlocks::<false>(0);
    visitor.visit_body(tcx.hir_body(id));
    visitor.0
}

struct UnsafeBlocks<const FIRST_ONLY: bool>(usize);

impl<'tcx, const FIRST_ONLY: bool> Visitor<'tcx> for UnsafeBlocks<FIRST_ONLY> {
    fn visit_block(&mut self, block: &'tcx Block<'tcx>) {
        if matches!(
            block.rules,
            BlockCheckMode::UnsafeBlock(UnsafeSource::UserProvided)
        ) {
            self.0 += 1;
        }
        if !FIRST_ONLY || self.0 == 0 {
            intravisit::walk_block(self, block);
        }
    }
}
