//! Count trait declarations once while retaining local impl bodies for operation counts.
use super::{UnsafeApiKind, VisibilityKind};
use crate::target_filter::module_path_matches;
use rustc_hir::{
    ImplItem, ImplItemKind, Item, ItemKind, Safety, TraitItem, TraitItemKind, def_id::LocalDefId,
    intravisit::Visitor,
};
use rustc_middle::ty::TyCtxt;
use rustc_span::Span;

pub(super) struct Declaration {
    pub id: LocalDefId,
    pub span: Span,
    pub visibility: VisibilityKind,
    pub unsafe_kind: Option<UnsafeApiKind>,
}

#[derive(Default)]
pub(super) struct Inventory {
    pub declarations: Vec<Declaration>,
    pub bodies: Vec<LocalDefId>,
    pub unsafe_impls: usize,
}

pub(super) fn collect(tcx: TyCtxt<'_>, module: Option<&str>, stats: bool) -> Inventory {
    let mut visitor = AuditCollector {
        tcx,
        module,
        stats,
        inventory: Inventory::default(),
    };
    tcx.hir_visit_all_item_likes_in_crate(&mut visitor);
    visitor.inventory
}

struct AuditCollector<'tcx, 'a> {
    tcx: TyCtxt<'tcx>,
    module: Option<&'a str>,
    stats: bool,
    inventory: Inventory,
}

impl AuditCollector<'_, '_> {
    fn selected(&self, id: LocalDefId, span: Span) -> bool {
        !span.in_external_macro(self.tcx.sess.source_map())
            && self
                .module
                .is_none_or(|path| module_path_matches(self.tcx, id.to_def_id(), path))
    }

    fn record(&mut self, id: LocalDefId, span: Span, kind: Option<UnsafeApiKind>) {
        let vis = self.tcx.effective_visibilities(());
        let visibility = if vis.is_directly_public(id) || vis.is_exported(id) {
            VisibilityKind::Public
        } else {
            VisibilityKind::Private
        };
        self.inventory.declarations.push(Declaration {
            id,
            span,
            visibility,
            unsafe_kind: kind,
        });
    }

    fn function(&mut self, id: LocalDefId, span: Span, is_unsafe: bool, kind: UnsafeApiKind) {
        if (!self.stats && !is_unsafe) || !self.selected(id, span) {
            return;
        }
        if self.stats && self.tcx.hir_maybe_body_owned_by(id).is_some() {
            self.inventory.bodies.push(id);
        }
        if kind == UnsafeApiKind::UnsafeMethod
            && self.tcx.trait_impl_of_assoc(id.to_def_id()).is_some()
        {
            return;
        }
        self.record(id, span, is_unsafe.then_some(kind));
    }
}

impl<'tcx> Visitor<'tcx> for AuditCollector<'tcx, '_> {
    fn visit_item(&mut self, item: &'tcx Item<'tcx>) {
        let id = item.owner_id.def_id;
        match &item.kind {
            ItemKind::Fn { sig, .. } => self.function(
                id,
                item.span,
                sig.header.is_unsafe(),
                UnsafeApiKind::UnsafeFn,
            ),
            ItemKind::Trait {
                safety: Safety::Unsafe,
                ..
            } if self.selected(id, item.span) => {
                self.record(id, item.span, Some(UnsafeApiKind::UnsafeTrait));
            }
            ItemKind::Impl(imp)
                if self.stats
                    && imp
                        .of_trait
                        .is_some_and(|header| header.safety == Safety::Unsafe)
                    && self.selected(id, item.span) =>
            {
                self.inventory.unsafe_impls += 1
            }
            _ => {}
        }
    }

    fn visit_trait_item(&mut self, item: &'tcx TraitItem<'tcx>) {
        if let TraitItemKind::Fn(sig, _) = &item.kind {
            self.function(
                item.owner_id.def_id,
                item.span,
                sig.header.is_unsafe(),
                UnsafeApiKind::UnsafeTraitFn,
            );
        }
    }

    fn visit_impl_item(&mut self, item: &'tcx ImplItem<'tcx>) {
        if let ImplItemKind::Fn(sig, _) = &item.kind {
            self.function(
                item.owner_id.def_id,
                item.span,
                sig.header.is_unsafe(),
                UnsafeApiKind::UnsafeMethod,
            );
        }
    }
}
