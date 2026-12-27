//! Path-sensitive alias analysis over the points-to graph.
mod graph;
mod stmt;
mod summary;
mod traversal;

use super::{AliasAnalysis, FnAliasMap, FnAliasPairs};
use crate::compat::FxHashMap;
use crate::{
    analysis::{Analysis, path::default::PathAnalyzer},
    limit::ALIAS_VISIT_LIMIT,
    util::source::*,
};
use graph::AliasGraph;
use rustc_hir::def_id::DefId;
use rustc_middle::ty::TyCtxt;
use std::collections::HashSet;

pub struct AliasAnalyzer<'tcx> {
    pub tcx: TyCtxt<'tcx>,
    pub fn_map: FnAliasMap,
    path_analyzer: PathAnalyzer<'tcx>,
}

impl<'tcx> Analysis for AliasAnalyzer<'tcx> {
    fn run(&mut self) {
        rap_debug!("Start alias analysis via MoP.");
        let mir_keys = self.tcx.mir_keys(());
        for local_def_id in mir_keys {
            self.query_alias_graph(local_def_id.to_def_id());
        }
        for (fn_id, fn_alias) in &mut self.fn_map {
            let fn_name = get_fn_name(self.tcx, *fn_id);
            fn_alias.sort_alias_index();
            if !fn_alias.is_empty() {
                rap_debug!("Alias found in {:?}: {}", fn_name, fn_alias);
            }
        }
    }
}

impl<'tcx> AliasAnalysis for AliasAnalyzer<'tcx> {
    fn get_fn_alias(&self, def_id: DefId) -> Option<FnAliasPairs> {
        self.fn_map.get(&def_id).cloned()
    }
    fn get_all_fn_alias(&self) -> FnAliasMap {
        self.fn_map.clone()
    }
}

impl<'tcx> AliasAnalyzer<'tcx> {
    pub fn new(tcx: TyCtxt<'tcx>) -> Self {
        Self {
            tcx,
            fn_map: FxHashMap::default(),
            path_analyzer: PathAnalyzer::new(tcx, false),
        }
    }

    fn query_alias_graph(&mut self, def_id: DefId) {
        let fn_name = get_fn_name(self.tcx, def_id);
        if fn_name
            .as_ref()
            .is_some_and(|s| s.contains("__raw_ptr_deref_dummy"))
        {
            return;
        }
        if let Some(_other) = self.tcx.hir_body_const_context(def_id.expect_local()) {
            return;
        }
        if self.tcx.is_mir_available(def_id) {
            let paths = self.path_analyzer.analyze(def_id);
            let path_graph = self
                .path_analyzer
                .graphs
                .get(&def_id)
                .cloned()
                .unwrap_or_else(|| {
                    let mut g = crate::analysis::path::graph::PathGraph::new(self.tcx, def_id);
                    g.find_scc();
                    g
                });
            let mut alias_graph = AliasGraph::from_path_graph(self.tcx, def_id, path_graph);
            alias_graph.path_graph.find_scc();
            let mut recursion_set = HashSet::default();
            alias_graph.process_function_paths_opt(paths, &mut self.fn_map, &mut recursion_set);
            if alias_graph.visit_times() > ALIAS_VISIT_LIMIT {
                rap_trace!("Over visited: {:?}", def_id);
            }
            self.fn_map.insert(def_id, alias_graph.ret_alias);
        }
    }

    pub fn take_path_analyzer(&mut self) -> PathAnalyzer<'tcx> {
        std::mem::replace(&mut self.path_analyzer, PathAnalyzer::new(self.tcx, false))
    }
}
