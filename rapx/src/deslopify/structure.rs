//! Track struct references and report unused structs and single-field candidates.

use super::diagnostics::report_source_span;
use crate::compat::FxHashSet;
use crate::def_ids::type_ids;
use crate::target_filter::TargetFilter;
use crate::util::dashboard::Task;
use rustc_hir::def::{CtorOf, DefKind, Res};
use rustc_hir::def_id::DefId;
use rustc_hir::intravisit::{self, Visitor};
use rustc_hir::{HirId, Item, ItemKind, Path as HirPath};
use rustc_middle::hir::nested_filter;
use rustc_middle::ty::{TyCtxt, TyKind};

/// Collect struct references in item signatures and bodies, excluding an impl's own declaration.
struct StructReferences<'tcx> {
    tcx: TyCtxt<'tcx>,
    used: FxHashSet<DefId>,
    impl_self: Option<HirId>,
}

impl<'tcx> Visitor<'tcx> for StructReferences<'tcx> {
    type NestedFilter = nested_filter::OnlyBodies;

    fn maybe_tcx(&mut self) -> TyCtxt<'tcx> {
        self.tcx
    }

    fn visit_item(&mut self, item: &'tcx Item<'tcx>) {
        let previous = self.impl_self;
        self.impl_self = match &item.kind {
            ItemKind::Impl(impl_item) => Some(impl_item.self_ty.hir_id),
            _ => None,
        };
        intravisit::walk_item(self, item);
        self.impl_self = previous;
    }

    fn visit_path(&mut self, path: &HirPath<'tcx>, id: HirId) {
        if Some(id) != self.impl_self {
            match path.res {
                Res::Def(DefKind::Struct, did) => {
                    self.used.insert(did);
                }
                Res::Def(DefKind::Ctor(CtorOf::Struct, _), ctor) => {
                    if let Some(did) = self.tcx.opt_parent(ctor) {
                        self.used.insert(did);
                    }
                }
                Res::Def(DefKind::AssocFn | DefKind::AssocConst, did) => {
                    if let Some(impl_id) = self.tcx.inherent_impl_of_assoc(did)
                        && let TyKind::Adt(adt, _) = self
                            .tcx
                            .type_of(impl_id)
                            .instantiate_identity()
                            .skip_norm_wip()
                            .kind()
                    {
                        self.used.insert(adt.did());
                    }
                }
                _ => {}
            }
        }
        intravisit::walk_path(self, path);
    }
}

pub(super) fn report(tcx: TyCtxt<'_>, filter: TargetFilter<'_>) -> (usize, usize) {
    let mut references = StructReferences {
        tcx,
        used: FxHashSet::default(),
        impl_self: None,
    };
    tcx.hir_visit_all_item_likes_in_crate(&mut references);
    let mut defs: Vec<_> = tcx
        .iter_local_def_id()
        .filter(|&local| tcx.def_kind(local) == DefKind::Struct)
        .map(|local| local.to_def_id())
        .collect();
    defs.sort_by_key(|did| tcx.def_path_str(*did));
    let (mut unused, mut single_field) = (0, 0);
    for did in defs {
        if !filter.matches(tcx, did) || tcx.def_span(did).from_expansion() {
            continue;
        }
        let _task = Task::start(tcx, did, "checking struct");
        let adt = tcx.adt_def(did);
        if !references.used.contains(&did)
            && !tcx
                .effective_visibilities(())
                .is_reachable(did.expect_local())
        {
            let title = format!(
                "[deslopify] {} is an unused struct in this build",
                tcx.def_path_str(did)
            );
            report_source_span(tcx, &title, "unused struct", tcx.def_span(did));
            unused += 1;
            continue;
        }
        let fields = &adt.non_enum_variant().fields;
        let repr = adt.repr();
        if fields.len() != 1 || !repr.rust() || repr.packed() || repr.align.is_some() {
            continue;
        }
        let field = fields.iter().next().unwrap();
        let field_ty = tcx
            .type_of(field.did)
            .instantiate_identity()
            .skip_norm_wip();
        if field_ty
            .ty_adt_def()
            .is_some_and(type_ids::is_phantom_marker)
        {
            continue;
        }
        let title = format!(
            "[deslopify] {} has one field; review the wrapper",
            tcx.def_path_str(did)
        );
        report_source_span(
            tcx,
            &title,
            "single-field struct candidate",
            tcx.def_span(field.did),
        );
        single_field += 1;
    }
    (unused, single_field)
}
