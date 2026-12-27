use rustc_hir::def_id::DefId;

use std::collections::HashSet;

use crate::analysis::path::{PathNode, PathTree};
use crate::limit::ALIAS_VISIT_LIMIT;
use rustc_middle::ty::TyCtxt;

use super::{AliasGraph, FnAliasMap};

impl<'tcx> AliasGraph<'tcx> {
    pub fn process_function_paths(
        &mut self,
        fn_map: &mut FnAliasMap,
        recursion_set: &mut HashSet<DefId>,
    ) {
        self.process_function_paths_opt(None, fn_map, recursion_set)
    }

    pub fn process_function_paths_opt(
        &mut self,
        precomputed_paths: Option<PathTree>,
        fn_map: &mut FnAliasMap,
        recursion_set: &mut HashSet<DefId>,
    ) {
        let paths = precomputed_paths.unwrap_or_else(|| self.enumerate_paths());
        let Some(root) = paths.root() else {
            return;
        };

        let _ = self.dfs_mop(root, fn_map, recursion_set);
    }

    fn dfs_mop(
        &mut self,
        node: &PathNode,
        fn_map: &mut FnAliasMap,
        rec_set: &mut HashSet<DefId>,
    ) -> Result<(), ()> {
        self.alias_bb(node.block, fn_map, rec_set);

        if node.is_path_end {
            self.increment_visit_times();
            if self.visit_times() > ALIAS_VISIT_LIMIT {
                return Err(());
            }
            super::summary::collect_aliases(&self.pts_graph, &mut self.ret_alias);
        }

        let mut children = node.children.iter().peekable();
        while let Some(child) = children.next() {
            let saved = children.peek().map(|_| self.pts_graph.clone());
            self.dfs_mop(child, fn_map, rec_set)?;
            if let Some(graph) = saved {
                self.pts_graph = graph;
            }
        }
        Ok(())
    }
}

pub(super) fn ensure_fn_aliases_cached<'tcx>(
    tcx: TyCtxt<'tcx>,
    target_id: DefId,
    fn_map: &mut FnAliasMap,
    recursion_set: &mut HashSet<DefId>,
) {
    if fn_map.contains_key(&target_id) || recursion_set.contains(&target_id) {
        return;
    }
    if !tcx.is_mir_available(target_id) {
        return;
    }
    recursion_set.insert(target_id);
    let mut alias_graph = AliasGraph::new(tcx, target_id);
    alias_graph.path_graph.find_scc();
    alias_graph.process_function_paths(fn_map, recursion_set);
    let ret_alias = alias_graph.ret_alias;
    rap_debug!("Find aliases of {:?}: {:?}", target_id, ret_alias);
    fn_map.insert(target_id, ret_alias);
    recursion_set.remove(&target_id);
}
