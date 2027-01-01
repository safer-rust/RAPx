//! Whole-body alias queries scoped to one compiler verification run.

use super::AliasTree;
use crate::{compat::MirTerminatorExt as _, util::mir_utils};
use rustc_hash::FxHashMap;
use rustc_hir::{def::DefKind, def_id::DefId};
use rustc_middle::{
    mir::{BasicBlock, TerminatorKind},
    ty::TyCtxt,
};
use std::sync::{Arc, Mutex, OnceLock};

type Sites = Vec<(DefId, BasicBlock)>;
type Callers = FxHashMap<DefId, Sites>;

#[derive(Default)]
pub(crate) struct Cache {
    trees: Mutex<FxHashMap<DefId, Arc<AliasTree>>>,
    callers: OnceLock<Callers>,
}

scoped_tls_hkt::scoped_thread_local!(static CACHE: Cache);

impl Cache {
    pub(crate) fn enter<R>(&self, run: impl FnOnce() -> R) -> R {
        CACHE.set(self, run)
    }
}

pub(super) fn whole_tree(tcx: TyCtxt<'_>, id: DefId) -> Arc<AliasTree> {
    let build = || {
        Arc::new(AliasTree::build_with_return_depth(
            tcx,
            id,
            AliasTree::RETURN_DEPTH,
            None,
        ))
    };
    if !CACHE.is_set() {
        return build();
    }
    CACHE.with(|cache| {
        if let Some(tree) = cache.trees.lock().unwrap().get(&id).cloned() {
            return tree;
        }
        // Compiler queries must run outside the lock.
        let tree = build();
        if !crate::limit::verify_budget_expired() {
            cache.trees.lock().unwrap().insert(id, tree.clone());
        }
        tree
    })
}

/// Direct calls from local functions and methods, excluding self-recursion.
/// Retain only MIR coordinates so argument types never escape the caller's context.
pub(crate) fn local_callsites(tcx: TyCtxt<'_>, callee: DefId) -> Sites {
    if !CACHE.is_set() {
        return direct_calls(tcx).remove(&callee).unwrap_or_default();
    }
    CACHE.with(|cache| {
        cache
            .callers
            .get_or_init(|| direct_calls(tcx))
            .get(&callee)
            .cloned()
            .unwrap_or_default()
    })
}

fn direct_calls(tcx: TyCtxt<'_>) -> Callers {
    let mut index = Callers::default();
    for id in tcx.mir_keys(()) {
        let caller = id.to_def_id();
        if !matches!(tcx.def_kind(caller), DefKind::Fn | DefKind::AssocFn)
            || !tcx.is_mir_available(caller)
        {
            continue;
        }
        for (block, data) in tcx.optimized_mir(caller).basic_blocks.iter_enumerated() {
            if let TerminatorKind::Call { func, .. } = &data.rapx_terminator().kind
                && let Some(target) = mir_utils::dep_callee_def_id(func)
                && target != caller
            {
                index.entry(target).or_default().push((caller, block));
            }
        }
    }
    index
}
