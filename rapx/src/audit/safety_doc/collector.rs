use crate::audit::safety_doc::model::{DocStatus, UnsafeApiEntry, UnsafeApiKind, VisibilityKind};
use crate::compat;
use crate::target_filter;
use crate::util::dashboard::Task;
use rustc_hir::{
    ImplItem, ImplItemKind, Item, ItemKind, Safety, TraitItem, TraitItemKind,
    def_id::{LOCAL_CRATE, LocalDefId},
    intravisit::{Visitor, walk_impl_item, walk_item, walk_trait_item},
};
use rustc_middle::{hir::nested_filter, ty::TyCtxt};
use rustc_span::Span;

pub struct DocAuditVisitor<'tcx> {
    tcx: TyCtxt<'tcx>,
    crate_name: String,
    module_filter: Option<String>,
    entries: Vec<UnsafeApiEntry>,
}

impl<'tcx> DocAuditVisitor<'tcx> {
    pub fn new(tcx: TyCtxt<'tcx>, module_filter: Option<String>) -> Self {
        let crate_name = tcx.crate_name(LOCAL_CRATE).as_str().to_string();
        Self {
            tcx,
            crate_name,
            module_filter,
            entries: Vec::new(),
        }
    }

    pub fn into_entries(self) -> Vec<UnsafeApiEntry> {
        self.entries
    }

    fn is_external_macro(&self, span: Span) -> bool {
        span.in_external_macro(self.tcx.sess.source_map())
    }

    fn item_visibility(&self, local_id: LocalDefId) -> VisibilityKind {
        let vis = self.tcx.effective_visibilities(());
        if vis.is_directly_public(local_id) || vis.is_exported(local_id) {
            VisibilityKind::Public
        } else {
            VisibilityKind::Private
        }
    }

    fn module_path(&self, local_id: LocalDefId) -> String {
        let mod_id = self.tcx.parent_module_from_def_id(local_id);
        let mod_def_id = mod_id.to_def_id();
        if mod_def_id.is_crate_root() {
            self.crate_name.clone()
        } else {
            let path = self.tcx.def_path_str(mod_def_id);
            if path.is_empty() {
                self.crate_name.clone()
            } else {
                format!("{}::{}", self.crate_name, path)
            }
        }
    }

    fn format_location(&self, span: Span) -> String {
        let sm = self.tcx.sess.source_map();
        let loc = sm.lookup_char_pos(span.source_callsite().lo());
        let file = loc.file.name.prefer_remapped_unconditionally().to_string();
        format!("{}:{}", file, loc.line)
    }

    fn record_doc_item(
        &mut self,
        local_id: LocalDefId,
        span: Span,
        kind: UnsafeApiKind,
        visibility: VisibilityKind,
    ) {
        if self.is_external_macro(span) {
            return;
        }
        let def_id = local_id.to_def_id();
        if self
            .module_filter
            .as_deref()
            .is_some_and(|filter| !target_filter::module_path_matches(self.tcx, def_id, filter))
        {
            return;
        }
        let docs = compat::doc_strings(self.tcx, def_id);
        let status = analyze_safety_doc(&docs);
        let def_path = self.tcx.def_path_str(def_id);
        let module_path = self.module_path(local_id);
        let location = self.format_location(span);

        self.entries.push(UnsafeApiEntry {
            def_path,
            module_path,
            kind,
            visibility,
            status,
            location,
        });
    }
}

impl<'tcx> Visitor<'tcx> for DocAuditVisitor<'tcx> {
    type NestedFilter = nested_filter::OnlyBodies;

    fn maybe_tcx(&mut self) -> Self::MaybeTyCtxt {
        self.tcx
    }

    fn visit_item(&mut self, item: &'tcx Item<'tcx>) {
        let local_id = item.owner_id.def_id;
        let task = Task::start(self.tcx, local_id.to_def_id(), "reviewing item");
        match &item.kind {
            ItemKind::Fn { sig, .. } if sig.header.is_unsafe() => {
                let vis = self.item_visibility(local_id);
                self.record_doc_item(local_id, item.span, UnsafeApiKind::UnsafeFn, vis);
            }
            ItemKind::Trait { safety, .. } if matches!(safety, Safety::Unsafe) => {
                let vis = self.item_visibility(local_id);
                self.record_doc_item(local_id, item.span, UnsafeApiKind::UnsafeTrait, vis);
            }
            _ => {}
        }
        drop(task);
        walk_item(self, item);
    }

    fn visit_trait_item(&mut self, trait_item: &'tcx TraitItem<'tcx>) {
        let task = Task::start(
            self.tcx,
            trait_item.owner_id.def_id.to_def_id(),
            "reviewing trait item",
        );
        if let TraitItemKind::Fn(sig, _) = &trait_item.kind
            && sig.header.is_unsafe()
        {
            let local_id = trait_item.owner_id.def_id;
            let vis = self.item_visibility(local_id);
            self.record_doc_item(local_id, trait_item.span, UnsafeApiKind::UnsafeTraitFn, vis);
        }
        drop(task);
        walk_trait_item(self, trait_item);
    }

    fn visit_impl_item(&mut self, impl_item: &'tcx ImplItem<'tcx>) {
        let task = Task::start(
            self.tcx,
            impl_item.owner_id.def_id.to_def_id(),
            "reviewing impl item",
        );
        if let ImplItemKind::Fn(sig, _) = &impl_item.kind
            && sig.header.is_unsafe()
        {
            let local_id = impl_item.owner_id.def_id;
            let parent_impl_id = self.tcx.local_parent(local_id);
            let parent_item = self.tcx.hir_expect_item(parent_impl_id);
            let is_trait_impl = matches!(
                &parent_item.kind,
                ItemKind::Impl(impl_block) if impl_block.of_trait.is_some()
            );
            if !is_trait_impl {
                let vis = self.item_visibility(local_id);
                self.record_doc_item(local_id, impl_item.span, UnsafeApiKind::UnsafeMethod, vis);
            }
        }
        drop(task);
        walk_impl_item(self, impl_item);
    }
}

/// Analyze doc comment lines for a `# Safety` section with non-empty content.
pub fn analyze_safety_doc(docs: &[String]) -> DocStatus {
    let mut has_any_doc = false;
    let mut in_code_block = false;
    let mut in_safety = false;
    let mut has_safety_body = false;

    for raw_line in docs.iter().flat_map(|s| s.lines()) {
        let trimmed = raw_line.trim();
        if !trimmed.is_empty() {
            has_any_doc = true;
        }

        if trimmed.starts_with("```") || trimmed.starts_with("~~~") {
            in_code_block = !in_code_block;
            if in_safety {
                has_safety_body = true;
            }
            continue;
        }

        if !in_code_block {
            if trimmed == "# Safety" {
                in_safety = true;
                continue;
            } else if in_safety && trimmed.starts_with("# ") {
                in_safety = false;
            }
        }

        if in_safety && !trimmed.is_empty() {
            has_safety_body = true;
        }
    }

    if !has_any_doc {
        DocStatus::NoDoc
    } else if has_safety_body {
        DocStatus::HasSafetyDoc
    } else {
        DocStatus::DocWithoutSafety
    }
}
