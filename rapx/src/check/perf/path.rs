//! Perf needs every visit to a candidate and any missing edge that could reach it.

use crate::analysis::path::graph::{PathEnumerator, PathGraph};
use crate::compat::{FxHashMap, FxHashSet};
use crate::limit::{self, TargetTimeBudget};
use crate::proof::loops::LoopPlan;
use rustc_middle::mir::{BasicBlock, Body, START_BLOCK};

pub(super) struct TargetPrefix {
    pub blocks: Vec<BasicBlock>,
    /// The last edge was not enumerated. Replay only up to entry to its destination.
    pub cutoff: bool,
}

pub(super) fn target_prefixes(
    graph: &PathGraph<'_>,
    target: BasicBlock,
    plan: Option<&LoopPlan<'_>>,
) -> Option<Vec<TargetPrefix>> {
    let edges = edges_to(graph.cfg.body(), target, plan);
    // A target inside a loop may be visited again.
    let terminal = edges[&target].is_empty().then_some(target.as_usize());
    let repeat = repeat_budget(graph);
    let mut enumerator = PathEnumerator::new(graph, plan.is_some())
        .with_coverage_targets([target.as_usize()])
        .with_time_budget(Some(TargetTimeBudget::new(limit::PERF_PATH_TIMEOUT_SECS)))
        .stop_on_truncation();
    let tree = match terminal {
        Some(target) => enumerator.search_paths_from(0, target, repeat, |_| false),
        None => enumerator.enumerate_paths_repeat(repeat),
    };
    if tree.is_truncated() {
        return None;
    }

    // Walk the tree once. Siblings share the first `depth` blocks.
    let mut paths = Vec::new();
    let mut blocks = Vec::new();
    let mut stack = vec![(START_BLOCK, Some(tree.root()?), 0)];
    while let Some((bb, node, depth)) = stack.pop() {
        blocks.truncate(depth);
        blocks.push(bb);
        let cutoff = node.is_none();
        if bb == target || cutoff {
            if paths.len() >= limit::PATH_LIMIT {
                return None;
            }
            paths.push(TargetPrefix {
                blocks: blocks.clone(),
                cutoff,
            });
        }

        // Missing children are cutoffs even when the tree was not marked truncated.
        let Some(node) = node else { continue };
        for &next in edges.get(&bb)? {
            let child = node.children.iter().find(|c| c.block == next.as_usize());
            stack.push((next, child, depth + 1));
        }
    }
    Some(paths)
}

/// Follow predecessors backwards, retaining the forward edges that can reach `target`.
fn edges_to(
    body: &Body<'_>,
    target: BasicBlock,
    plan: Option<&LoopPlan<'_>>,
) -> FxHashMap<BasicBlock, FxHashSet<BasicBlock>> {
    let mut summarized = FxHashSet::default();
    let mut exit_preds: FxHashMap<_, Vec<_>> = FxHashMap::default();
    for (header, exit) in plan.into_iter().flat_map(LoopPlan::exit_edges) {
        summarized.insert(header);
        exit_preds.entry(exit).or_default().push(header);
    }
    let mut edges = FxHashMap::default();
    edges.insert(target, FxHashSet::default());
    let mut pending = vec![target];
    while let Some(bb) = pending.pop() {
        // Mirror the replacement of summarized headers and retain the raw MIR
        // predecessors elsewhere so omitted edges still count as cutoffs.
        let predecessors = body.basic_blocks.predecessors()[bb]
            .iter()
            .filter(|pred| !summarized.contains(pred))
            .chain(exit_preds.get(&bb).into_iter().flatten());
        for &pred in predecessors {
            let successors = edges.entry(pred).or_insert_with(|| {
                pending.push(pred);
                FxHashSet::default()
            });
            successors.insert(bb);
        }
    }
    edges
}

/// Only raise the budget for a single loop with one route around it.
fn repeat_budget(graph: &PathGraph<'_>) -> usize {
    let mut loops = graph.cfg.blocks.iter().filter(|b| !b.scc.is_trivial());
    let Some(header) = loops.next() else { return 0 };
    let scc = &header.scc;
    if loops.next().is_some() || !scc.child_sccs.is_empty() {
        return limit::MAX_AUTO_REPEAT;
    }
    let inside = |bb| bb == scc.enter || scc.nodes.contains(&bb);
    for &bb in scc.nodes.iter().chain([&scc.enter]) {
        let next = &graph.cfg_block(bb).next;
        if next.iter().filter(|&&to| inside(to)).count() != 1 {
            return limit::MAX_AUTO_REPEAT;
        }
    }
    limit::PERF_SIMPLE_LOOP_REPEAT
}
