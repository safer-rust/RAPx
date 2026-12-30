//! Traversal and reachability over caller-to-callee edges.
use super::CallGraph;
use rustc_hir::def_id::DefId;
use std::collections::HashSet;

impl<'tcx> CallGraph<'tcx> {
    /// Caller before callee on acyclic edges.
    pub fn get_reverse_post_order(&self) -> Vec<DefId> {
        let mut result = self.get_post_order();
        result.reverse();
        result
    }

    /// Callee before caller on acyclic edges. Each node is visited once.
    pub fn get_post_order(&self) -> Vec<DefId> {
        let mut visited = HashSet::new();
        let mut post_order_ids = Vec::new();

        // Iterate over all functions defined in the graph to handle disconnected components
        for &func_def_id in self.functions() {
            if !visited.contains(&func_def_id) {
                self.dfs_post_order(func_def_id, &mut visited, &mut post_order_ids);
            }
        }

        post_order_ids
    }

    /// Helper function to perform a recursive depth-first search.
    fn dfs_post_order(
        &self,
        func_def_id: DefId,
        visited: &mut HashSet<DefId>,
        post_order_ids: &mut Vec<DefId>,
    ) {
        // Mark the current node as visited
        visited.insert(func_def_id);

        // Visit all callees (children) of the current node
        if let Some(callees) = self.calls().get(&func_def_id) {
            for (callee_id, _terminator) in callees {
                if !visited.contains(callee_id) {
                    self.dfs_post_order(*callee_id, visited, post_order_ids);
                }
            }
        }

        // After visiting all children, add the current node to the post-order list
        post_order_ids.push(func_def_id);
    }

    /// Reachable functions in DFS postorder, including the starting function last.
    pub fn get_callees_recursive(&self, caller: DefId) -> Vec<DefId> {
        let mut result = Vec::new();
        self.dfs_post_order(caller, &mut HashSet::new(), &mut result);
        result
    }
}

/// Query just the static edges reachable from one function. The caller selects
/// the MIR flavor (runtime or CTFE) and which bodies are available for replay.
/// A cycle must traverse at least one edge. A cycle below the root is not enough.
pub(crate) fn has_static_cycle<'tcx>(
    root: DefId,
    mut body_of: impl FnMut(DefId) -> Option<&'tcx rustc_middle::mir::Body<'tcx>>,
) -> bool {
    use crate::compat::{FxHashSet, MirTerminatorExt as _};
    use rustc_middle::mir::TerminatorKind;

    let mut seen = FxHashSet::default();
    let mut work = vec![root];
    seen.insert(root);
    while let Some(id) = work.pop() {
        let Some(body) = body_of(id) else { continue };
        for block in body.basic_blocks.iter() {
            let (TerminatorKind::Call { func, .. } | TerminatorKind::TailCall { func, .. }) =
                &block.rapx_terminator().kind
            else {
                continue;
            };
            let Some((callee, _)) = func.const_fn_def() else {
                continue;
            };
            if callee == root {
                return true;
            }
            if seen.insert(callee) {
                work.push(callee);
            }
        }
    }
    false
}
