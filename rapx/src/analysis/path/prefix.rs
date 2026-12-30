//! Exhaustive acyclic prefixes for proofs that must cover every incoming path.
use super::graph::PathGraph;
use crate::{
    compat::FxHashSet,
    limit::{TargetTimeBudget, WHOLE_CFG_PATH_DEPTH_LIMIT},
};

/// Enumerate paths from function entry, pruning blocks that cannot reach the target.
pub(crate) fn entry_paths_to(
    graph: &PathGraph<'_>,
    target: usize,
    limit: usize,
    budget: TargetTimeBudget,
) -> Option<Vec<Vec<usize>>> {
    let mut incoming = vec![Vec::new(); graph.cfg.blocks.len()];
    for (from, block) in graph.cfg.blocks.iter().enumerate() {
        for &to in &block.next {
            incoming[to].push(from);
        }
    }
    let mut reachable = FxHashSet::default();
    let mut pending = vec![target];
    while let Some(block) = pending.pop() {
        if reachable.insert(block) {
            pending.extend(&incoming[block]);
        }
    }
    enumerate(
        graph,
        0,
        limit,
        budget,
        |path| path.last() == Some(&target),
        &reachable,
    )
}

/// Enumerate every acyclic prefix ending at the given boundary. Edges into
/// the boundary remain in the path so replay can assert their branch guards.
pub(crate) fn enumerate(
    graph: &PathGraph<'_>,
    start: usize,
    limit: usize,
    budget: TargetTimeBudget,
    at_boundary: impl Fn(&[usize]) -> bool,
    allowed: &FxHashSet<usize>,
) -> Option<Vec<Vec<usize>>> {
    if !allowed.contains(&start) {
        return Some(Vec::new());
    }
    let mut pending = vec![vec![start]];
    let mut paths = Vec::new();
    while let Some(path) = pending.pop() {
        if budget.expired() || path.len() > WHOLE_CFG_PATH_DEPTH_LIMIT {
            return None;
        }
        if at_boundary(&path) {
            if paths.len() == limit {
                return None;
            }
            paths.push(path);
            continue;
        }
        let (&block, previous) = path.split_last()?;
        if previous.contains(&block) {
            return None;
        }
        let mut successors: Vec<_> = graph
            .cfg_block(block)
            .next
            .iter()
            .copied()
            .filter(|next| allowed.contains(next))
            .collect();
        if successors.is_empty() {
            return None;
        }
        successors.sort_unstable_by(|left, right| right.cmp(left));
        for next in successors {
            let mut next_path = path.clone();
            next_path.push(next);
            pending.push(next_path);
        }
    }
    Some(paths)
}
