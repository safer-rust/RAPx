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
    let mut visitor = UnsafeBlock(false);
    visitor.visit_body(tcx.hir_body(id));
    visitor.0
}

struct UnsafeBlock(bool);

impl<'tcx> Visitor<'tcx> for UnsafeBlock {
    fn visit_block(&mut self, block: &'tcx Block<'tcx>) {
        if matches!(
            block.rules,
            BlockCheckMode::UnsafeBlock(UnsafeSource::UserProvided)
        ) {
            self.0 = true;
        } else if !self.0 {
            intravisit::walk_block(self, block);
        }
    }
}
