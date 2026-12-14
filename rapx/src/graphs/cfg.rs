use crate::compat::FxHashSet;
use crate::compat::MirTerminatorExt as _;
use crate::graphs::scc::{Scc, SccExit, SccInfo};
use rustc_data_structures::graph::{
    Successors,
    iterate::{post_order_from, post_order_from_to},
};
use rustc_index::IndexVec;
use rustc_middle::{
    mir::{BasicBlock, Body, Terminator},
    ty::TyCtxt,
};
use rustc_span::def_id::DefId;

/// Return the nodes reachable from `entry` before `cut` and those reachable
/// from `cut`, provided removing incoming edges to `cut` breaks every
/// reachable cycle. Each list is in DFS postorder and the two may overlap.
/// The caller supplies a cut node reachable from the entry.
pub(crate) fn acyclic_cut_regions<G: Successors>(
    graph: &G,
    entry: G::Node,
    cut: G::Node,
) -> Option<(Vec<G::Node>, Vec<G::Node>)> {
    let before = post_order_from_to(graph, entry, Some(cut));
    // DFS marks its root visited on entry, so edges back to it cannot
    // affect this postorder. Both orders therefore also hold after the cut.
    let after = post_order_from(graph, cut);
    for order in [&before, &after] {
        let mut finished = IndexVec::from_elem_n(false, graph.num_nodes());
        for &node in order {
            // In a DAG, all successors precede the node in DFS postorder.
            if graph.successors(node).any(|to| to != cut && !finished[to]) {
                return None;
            }
            finished[node] = true;
        }
    }
    Some((before, after))
}

/// Reusable CFG block structure shared by analyses built over MIR.
///
/// Each `CfgBlock` corresponds to a MIR basic block and stores:
/// - whether it is a cleanup block,
/// - its outgoing CFG edges,
/// - and SCC metadata for loop/cycle-aware traversal.
///
/// Terminator data is intentionally not cached here; use
/// [`ControlFlowGraph::terminator`] to retrieve it on demand from MIR.
#[derive(Debug, Clone)]
pub struct CfgBlock {
    /// Whether this block belongs to MIR cleanup/unwind control flow.
    pub is_cleanup: bool,
    /// Outgoing successor block indices.
    pub next: FxHashSet<usize>,
    /// SCC information for this block.
    ///
    /// For non-root blocks inside an SCC, `enter` points to the SCC root.
    /// For SCC roots, this field also stores member nodes, exits, and back edges.
    pub scc: SccInfo,
}

impl CfgBlock {
    /// Create a new CFG block at MIR basic block `index`.
    pub fn new(index: usize, is_cleanup: bool) -> Self {
        Self {
            is_cleanup,
            next: FxHashSet::default(),
            scc: SccInfo::new(index),
        }
    }

    /// Add a successor edge from this block to `index`.
    pub fn add_next(&mut self, index: usize) {
        self.next.insert(index);
    }
}

/// Generic MIR control-flow graph container.
///
/// This structure intentionally keeps only generic CFG shape and SCC metadata.
#[derive(Clone)]
pub struct ControlFlowGraph<'tcx> {
    /// Definition being analyzed.
    pub def_id: DefId,
    /// Type context from the Rust compiler.
    pub tcx: TyCtxt<'tcx>,
    /// All CFG blocks for the current body.
    pub blocks: Vec<CfgBlock>,
    /// MIR body supplied for a monomorphized instance.
    body_override: Option<Body<'tcx>>,
}

impl<'tcx> ControlFlowGraph<'tcx> {
    /// Construct a control-flow graph wrapper from prebuilt blocks.
    pub fn new(def_id: DefId, tcx: TyCtxt<'tcx>, blocks: Vec<CfgBlock>) -> Self {
        Self {
            def_id,
            tcx,
            blocks,
            body_override: None,
        }
    }

    /// Use a monomorphized body for this function's blocks.
    pub fn set_body_override(&mut self, body: Body<'tcx>) {
        self.body_override = Some(body);
    }

    pub fn body(&self) -> &Body<'tcx> {
        self.body_override
            .as_ref()
            .unwrap_or_else(|| self.tcx.optimized_mir(self.def_id))
    }

    /// Get an immutable reference to a block by index.
    pub fn block(&self, index: usize) -> &CfgBlock {
        &self.blocks[index]
    }

    /// Get a mutable reference to a block by index.
    pub fn block_mut(&mut self, index: usize) -> &mut CfgBlock {
        &mut self.blocks[index]
    }

    /// Retrieve the MIR terminator for the block at `index` on demand.
    ///
    /// Returns `None` only for blocks whose terminator has not yet been
    /// elaborated (which is unusual for optimized MIR).
    pub fn terminator(&self, index: usize) -> Option<&Terminator<'tcx>> {
        self.blocks.get(index)?;
        let body = self.body();
        body.basic_blocks
            .get(BasicBlock::from(index))
            .map(|bb| bb.rapx_terminator())
    }
}

/// Record exits from the SCC root to blocks outside the SCC.
fn record_root_exits<'tcx>(
    graph: &mut ControlFlowGraph<'tcx>,
    root: usize,
    scc_components: &[usize],
) {
    let nexts = graph.block(root).next.clone();
    for next in nexts {
        if !scc_components.contains(&next) {
            graph
                .block_mut(root)
                .scc
                .exits
                .insert(SccExit::new(root, next));
        }
    }
}

/// Record membership, exit edges, and back edges for all non-root SCC members.
fn record_member_nodes<'tcx>(
    graph: &mut ControlFlowGraph<'tcx>,
    root: usize,
    scc_components: &[usize],
) {
    for &node in &scc_components[1..] {
        // Record membership under the root SCC.
        graph.block_mut(root).scc.nodes.insert(node);
        // Make each member point to the SCC root.
        graph.block_mut(node).scc.enter = root;

        let nexts = graph.block(node).next.clone();
        for next in nexts {
            // Any edge leaving the SCC is an SCC exit.
            if !scc_components.contains(&next) {
                graph
                    .block_mut(root)
                    .scc
                    .exits
                    .insert(SccExit::new(node, next));
            }
            // Any edge back to the root is tracked as a back edge.
            if next == root && !graph.block(root).scc.backedges.contains(&(node, root)) {
                graph.block_mut(root).scc.backedges.push((node, root));
            }
        }
    }
}

/// Re-run SCC discovery with a temporarily reduced graph to discover nested SCCs.
///
/// Isolates the SCC rooted at `root` by:
/// 1. Redirecting block 0 to point only to `root`.
/// 2. Removing back edges to `root`.
/// 3. Cutting all outgoing edges from SCC exit targets.
///
/// After re-running SCC discovery, all edges are restored.
fn rerun_scc_in_isolation<'tcx>(graph: &mut ControlFlowGraph<'tcx>, root: usize) {
    let scc_exits = graph.block(root).scc.exits.clone();
    let backedges = graph.block(root).scc.backedges.clone();
    let mut backups: Vec<(usize, FxHashSet<usize>)> = Vec::new();

    // Temporarily redirect entry block 0 to this SCC root only.
    // This helps isolate SCC structure for the recursive `find_scc()` call.
    let block0 = graph.block_mut(0);
    backups.push((0, block0.next.clone()));
    block0.next.clear();
    block0.next.insert(root);

    // Temporarily remove back edges to the root.
    for &(node, target) in &backedges {
        if target != root {
            continue;
        }
        let block = graph.block_mut(node);
        backups.push((node, block.next.clone()));
        block.next.remove(&root);
    }

    // Temporarily cut all outgoing edges from SCC exit targets.
    for exit in &scc_exits {
        let block_to = graph.block_mut(exit.to);
        backups.push((exit.to, block_to.next.clone()));
        block_to.next.clear();
    }

    // Re-run SCC discovery on the transformed graph.
    graph.find_scc();

    // Restore all modified edges.
    for (idx, saved_next) in backups {
        graph.block_mut(idx).next = saved_next;
    }
}

/// Handle a newly discovered SCC: mark the root, collect membership and edge metadata,
/// then re-run SCC discovery on an isolated subgraph to populate nested SCC structure.
fn scc_handler<'tcx>(graph: &mut ControlFlowGraph<'tcx>, root: usize, scc_components: &[usize]) {
    rap_debug!(
        "Scc found: root = {}, components = {:?}",
        root,
        scc_components
    );

    // The SCC root always points to itself.
    graph.block_mut(root).scc.enter = root;

    // A single-node SCC is trivial; nothing else needs to be recorded.
    if scc_components.len() <= 1 {
        return;
    }

    record_root_exits(graph, root, scc_components);
    record_member_nodes(graph, root, scc_components);

    rap_debug!("Scc Info: {:?}", graph.block(root).scc);
    rerun_scc_in_isolation(graph, root);
}

impl<'tcx> Scc for ControlFlowGraph<'tcx> {
    /// Callback invoked when an SCC is discovered.
    fn on_scc_found(&mut self, root: usize, scc_components: &[usize]) {
        scc_handler(self, root, scc_components);
    }

    /// Return the outgoing successors of a node.
    fn get_next(&mut self, root: usize) -> FxHashSet<usize> {
        self.block(root).next.clone()
    }

    /// Return the total number of CFG blocks.
    fn get_size(&mut self) -> usize {
        self.blocks.len()
    }
}

#[cfg(test)]
mod tests {
    use super::acyclic_cut_regions;
    use rustc_data_structures::graph::vec_graph::VecGraph;

    #[test]
    fn cutting_header_handles_self_edges_and_multiple_latches() {
        let graph = VecGraph::<usize>::new(
            6,
            vec![
                (0, 1),
                (1, 1),
                (1, 2),
                (1, 3),
                (2, 1),
                (3, 1),
                (3, 4),
                (5, 5),
            ],
        );
        let (before, mut after) = acyclic_cut_regions(&graph, 0, 1).unwrap();
        assert_eq!(before, [0]);
        after.sort_unstable();
        assert_eq!(after, [1, 2, 3, 4]);
        assert!(acyclic_cut_regions(&graph, 1, 1).unwrap().0.is_empty());
    }

    #[test]
    fn cut_rejects_remaining_cycles_on_either_side() {
        let edges = [(0, 1), (1, 2), (1, 3), (2, 1), (3, 1)];
        for extra in [vec![(2, 2)], vec![(2, 3), (3, 2)], vec![(0, 4), (4, 4)]] {
            let graph = VecGraph::<usize>::new(5, edges.into_iter().chain(extra).collect());
            assert!(acyclic_cut_regions(&graph, 0, 1).is_none());
        }
    }
}
