//! Complete structural prefixes for proofs that do not yet summarize loops.
//!
//! Unlike bounded SCC exploration, this collector rejects any relevant cycle,
//! including a backedge reached after the target. It performs no value-based
//! path pruning; feasibility belongs to the symbolic VM.

use crate::compat::MirTerminatorExt as _;
use rustc_middle::mir::{BasicBlock, Body};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum PrefixLimit {
    Cycle,
    PathLimit,
}

/// Enumerate every entry-to-target prefix or return a coverage limitation.
/// `Ok([])` means the target is structurally unreachable.
pub(crate) fn acyclic_prefixes(
    body: &Body<'_>,
    target: BasicBlock,
    path_limit: usize,
) -> Result<Vec<Vec<BasicBlock>>, PrefixLimit> {
    let successors: Vec<Vec<usize>> = body
        .basic_blocks
        .iter()
        .map(|block| {
            block
                .rapx_terminator()
                .successors()
                .map(BasicBlock::as_usize)
                .collect()
        })
        .collect();
    collect_prefixes(&successors, target.as_usize(), path_limit).map(|paths| {
        paths
            .into_iter()
            .map(|path| path.into_iter().map(BasicBlock::from_usize).collect())
            .collect()
    })
}

fn collect_prefixes(
    successors: &[Vec<usize>],
    target: usize,
    limit: usize,
) -> Result<Vec<Vec<usize>>, PrefixLimit> {
    let count = successors.len();
    let mut predecessors = vec![Vec::new(); count];
    for (from, next) in successors.iter().enumerate() {
        for &to in next {
            predecessors[to].push(from);
        }
    }
    let closure = |edges: &[Vec<usize>], start: usize| {
        let mut seen = vec![false; count];
        let mut pending = vec![start];
        while let Some(block) = pending.pop() {
            if !std::mem::replace(&mut seen[block], true) {
                pending.extend(edges[block].iter().copied());
            }
        }
        seen
    };
    let from_entry = closure(successors, 0);
    let to_target = closure(&predecessors, target);
    if !from_entry[target] {
        return Ok(Vec::new());
    }
    let relevant: Vec<_> = from_entry
        .iter()
        .zip(&to_target)
        .map(|(a, b)| *a && *b)
        .collect();
    // Retain the target's outgoing edges for cycle detection. Stopping DFS at
    // the first visit would incorrectly certify later loop iterations.
    let mut indegree = vec![0usize; count];
    for (_, next) in successors
        .iter()
        .enumerate()
        .filter(|(from, _)| relevant[*from])
    {
        for &to in next.iter().filter(|&&to| relevant[to]) {
            indegree[to] += 1;
        }
    }
    let mut pending: Vec<_> = (0..count)
        .filter(|&i| relevant[i] && indegree[i] == 0)
        .collect();
    let mut visited = 0;
    while let Some(block) = pending.pop() {
        visited += 1;
        for &next in successors[block].iter().filter(|&&to| relevant[to]) {
            indegree[next] -= 1;
            if indegree[next] == 0 {
                pending.push(next);
            }
        }
    }
    if visited != relevant.iter().filter(|&&value| value).count() {
        return Err(PrefixLimit::Cycle);
    }
    if limit == 0 {
        return Err(PrefixLimit::PathLimit);
    }

    let mut pending = vec![vec![0]];
    let mut paths = Vec::new();
    while let Some(path) = pending.pop() {
        let last = *path.last().unwrap();
        if last == target {
            paths.push(path);
            continue;
        }
        let mut next: Vec<_> = successors[last]
            .iter()
            .copied()
            .filter(|&to| relevant[to])
            .collect();
        next.sort_unstable();
        next.dedup();
        for next in next {
            let mut branch = path.clone();
            branch.push(next);
            pending.push(branch);
            if pending.len() + paths.len() > limit {
                return Err(PrefixLimit::PathLimit);
            }
        }
    }
    Ok(paths)
}
