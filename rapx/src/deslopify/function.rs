//! Track function references and report unused local functions and methods.

use super::diagnostics::report_source_span;
use crate::compat::{FxHashMap, FxHashSet};
use crate::target_filter::TargetFilter;
use crate::util::dashboard::Task;
use crate::util::span::span_to_filename;
use rustc_hir::def::DefKind;
use rustc_hir::def_id::DefId;
use rustc_hir::intravisit::{self, Visitor};
use rustc_hir::{Expr, ExprKind};
use rustc_middle::middle::codegen_fn_attrs::CodegenFnAttrFlags;
use rustc_middle::ty::{TyCtxt, TypeckResults};
use rustc_span::sym;
use std::path::Path;

/// Collect function references, including calls through method syntax and function values.
struct FunctionReferences<'tcx> {
    typeck: &'tcx TypeckResults<'tcx>,
    used: FxHashSet<DefId>,
}

impl<'tcx> Visitor<'tcx> for FunctionReferences<'tcx> {
    fn visit_expr(&mut self, expr: &'tcx Expr<'tcx>) {
        let callee = match &expr.kind {
            ExprKind::Path(path) => self.typeck.qpath_res(path, expr.hir_id).opt_def_id(),
            ExprKind::MethodCall(..) => self.typeck.type_dependent_def_id(expr.hir_id),
            _ => None,
        };
        if let Some(callee) = callee {
            self.used.insert(callee);
        }
        intravisit::walk_expr(self, expr);
    }
}

/// Map each HIR body to the functions it references.
fn collect_function_references(tcx: TyCtxt<'_>) -> FxHashMap<DefId, FxHashSet<DefId>> {
    let mut references = FxHashMap::default();
    for owner in tcx.hir_body_owners() {
        let _task = Task::start(tcx, owner.to_def_id(), "collecting function references");
        let body = tcx.hir_body_owned_by(owner);
        let mut visitor = FunctionReferences {
            typeck: tcx.typeck_body(body.id()),
            used: FxHashSet::default(),
        };
        visitor.visit_body(body);
        // A nested closure or inline const runs only when its enclosing body runs.
        let mut root = owner.to_def_id();
        while !matches!(
            tcx.def_kind(root),
            DefKind::Fn
                | DefKind::AssocFn
                | DefKind::Const
                | DefKind::AssocConst
                | DefKind::Static { .. }
        ) {
            let Some(parent) = tcx.opt_parent(root) else {
                break;
            };
            root = parent;
        }
        references
            .entry(root)
            .or_insert_with(FxHashSet::default)
            .extend(visitor.used);
    }
    references
}

/// A function may be used by generated code, trait dispatch, or another crate.
fn externally_used_function(tcx: TyCtxt<'_>, def_id: DefId) -> bool {
    let local = def_id.expect_local();
    let entry = tcx.entry_fn(());
    let codegen = tcx.codegen_fn_attrs(def_id);
    #[cfg(rapx_foreign_item_symbol_alias_option)]
    let has_foreign_alias = codegen.foreign_item_symbol_alias.is_some();
    #[cfg(not(rapx_foreign_item_symbol_alias_option))]
    let has_foreign_alias = !codegen.foreign_item_symbol_aliases.is_empty();
    if entry.is_some_and(|(entry, _)| entry == def_id)
        || (entry.is_none() && tcx.effective_visibilities(()).is_reachable(local))
        || tcx.is_reachable_non_generic(def_id)
        || codegen.symbol_name.is_some()
        || codegen.linkage.is_some()
        || has_foreign_alias
        || codegen
            .flags
            .intersects(CodegenFnAttrFlags::USED_COMPILER | CodegenFnAttrFlags::USED_LINKER)
        || tcx.trait_impl_of_assoc(def_id).is_some()
        || tcx
            .opt_associated_item(def_id)
            .is_some_and(|item| item.trait_container(tcx).is_some())
    {
        return true;
    }
    crate::compat::get_all_attrs(tcx, def_id)
        .iter()
        .any(|attr| {
            crate::compat::attribute_path_matches(attr, &[sym::test])
                || crate::compat::attribute_path_matches(attr, &[sym::bench])
        })
}

pub(super) fn report(tcx: TyCtxt<'_>, filter: TargetFilter<'_>) -> usize {
    let references = collect_function_references(tcx);
    let mut reachable = FxHashSet::default();
    let mut pending = Vec::new();
    // Non-function bodies and externally callable functions seed the reference graph.
    for (&owner, callees) in &references {
        if !matches!(tcx.def_kind(owner), DefKind::Fn | DefKind::AssocFn) {
            pending.extend(callees.iter().copied());
        }
    }
    for local in tcx.iter_local_def_id() {
        let did = local.to_def_id();
        if matches!(tcx.def_kind(did), DefKind::Fn | DefKind::AssocFn)
            && externally_used_function(tcx, did)
        {
            pending.push(did);
        }
    }
    while let Some(did) = pending.pop() {
        if reachable.insert(did) {
            pending.extend(references.get(&did).into_iter().flatten().copied());
        }
    }
    let out_dir = std::env::var_os("OUT_DIR");
    let mut candidates: Vec<_> = tcx
        .iter_local_def_id()
        .filter(|&local| matches!(tcx.def_kind(local), DefKind::Fn | DefKind::AssocFn))
        .map(|local| local.to_def_id())
        .filter(|&did| {
            tcx.hir_maybe_body_owned_by(did.expect_local()).is_some()
                && !tcx.def_span(did).is_dummy()
                && !tcx.def_span(did).from_expansion()
                && !out_dir.as_ref().is_some_and(|dir| {
                    Path::new(&span_to_filename(tcx.def_span(did))).starts_with(dir)
                })
                && filter.matches(tcx, did)
                && !reachable.contains(&did)
        })
        .collect();
    candidates.sort_by_key(|&did| tcx.def_path_str(did));
    for did in &candidates {
        let span = tcx.def_span(*did);
        let title = format!(
            "[deslopify] {} is an unused function in this build",
            tcx.def_path_str(*did)
        );
        report_source_span(tcx, &title, "unused function", span);
    }
    candidates.len()
}
