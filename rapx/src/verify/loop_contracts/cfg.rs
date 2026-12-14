//! Identify one source loop in the exact MIR body used for induction.
//!
//! Removing all edges back to the header must leave an acyclic CFG. The
//! natural loop alone is too small: an assignment on a `break` arm can be
//! outside its SCC, but must execute *before* the exit postcondition.

use crate::compat::{FxHashMap, FxHashSet, MirTerminatorExt as _};
use rustc_middle::mir::{
    BasicBlock, BasicBlockData, Body, Operand, Rvalue, START_BLOCK, StatementKind, TerminatorKind,
};
use rustc_span::Span;

pub(super) struct LoopCfg {
    pub header: BasicBlock,
    /// Includes exit-only arms. Leaving this set is a source loop exit.
    pub members: FxHashSet<BasicBlock>,
}

fn reachable(
    body: &Body<'_>,
    start: BasicBlock,
    stop: Option<BasicBlock>,
) -> FxHashSet<BasicBlock> {
    let mut visited = FxHashSet::default();
    let mut pending = vec![start];
    while let Some(bb) = pending.pop() {
        if Some(bb) != stop && visited.insert(bb) {
            pending.extend(body.basic_blocks[bb].rapx_terminator().successors());
        }
    }
    visited
}

/// Kahn's algorithm on reachable blocks after cutting incoming header edges.
/// This also detects irreducible cycles without a dominator backedge.
fn acyclic_after_cut(
    blocks: &FxHashSet<BasicBlock>,
    edges: &[(BasicBlock, BasicBlock)],
    header: BasicBlock,
) -> bool {
    let mut indegree: FxHashMap<_, usize> = blocks.iter().map(|&bb| (bb, 0)).collect();
    let mut successors: FxHashMap<_, Vec<_>> = FxHashMap::default();
    for &(from, to) in edges {
        if to != header {
            *indegree.get_mut(&to).unwrap() += 1;
            successors.entry(from).or_default().push(to);
        }
    }
    let mut ready: Vec<_> = blocks
        .iter()
        .copied()
        .filter(|bb| indegree[bb] == 0)
        .collect();
    let mut removed = 0;
    while let Some(bb) = ready.pop() {
        removed += 1;
        for &next in successors.get(&bb).into_iter().flatten() {
            let count = indegree.get_mut(&next).unwrap();
            *count -= 1;
            if *count == 0 {
                ready.push(next);
            }
        }
    }
    removed == blocks.len()
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Region {
    Inside,
    Outside,
    Empty,
}

fn effect_spans(block: &BasicBlockData<'_>) -> impl Iterator<Item = Span> {
    let term = block.rapx_terminator();
    block
        .statements
        .iter()
        .filter_map(|stmt| match &stmt.kind {
            StatementKind::StorageLive(_) | StatementKind::StorageDead(_) | StatementKind::Nop => {
                None
            }
            // rustc gives the implicit `return ()` assignment a span covering
            // the entire function. A literal unit stored in a plain local
            // changes neither control flow nor a scalar observed by a clause.
            StatementKind::Assign(pair)
                if pair.0.projection.is_empty()
                    && matches!(&pair.1, Rvalue::Use(Operand::Constant(c), ..) if c.const_.ty().is_unit()) => None,
            _ => Some(stmt.source_info.span),
        })
        .chain((!matches!(term.kind, TerminatorKind::Goto { .. })).then_some(term.source_info.span))
}

/// A block containing effects on both sides of the source boundary would
/// require a cut *between statements*. Reject it until we support such cuts.
fn region(body: &Body<'_>, bb: BasicBlock, loop_span: Span) -> Result<Region, String> {
    let mut result = Region::Empty;
    for span in effect_spans(&body.basic_blocks[bb]) {
        if span.is_dummy() {
            return Err(format!(
                "missing source location for loop boundary in {bb:?}"
            ));
        }
        let here = if loop_span.contains(span) {
            Region::Inside
        } else if span.lo() < loop_span.hi() && loop_span.lo() < span.hi() {
            return Err(format!("ambiguous loop source location in {bb:?}"));
        } else {
            Region::Outside
        };
        if result != Region::Empty && result != here {
            return Err(format!("loop exit lies inside MIR block {bb:?}"));
        }
        result = here;
    }
    Ok(result)
}

pub(super) fn identify(
    body: &Body<'_>,
    loop_span: Span,
    guard_span: Option<Span>,
) -> Result<LoopCfg, String> {
    if loop_span.is_dummy() || loop_span.from_expansion() {
        return Err("loop source location is unavailable or macro-generated".into());
    }
    let blocks = reachable(body, START_BLOCK, None);
    let edges: Vec<_> = blocks
        .iter()
        .flat_map(|&from| {
            body.basic_blocks[from]
                .rapx_terminator()
                .successors()
                .map(move |to| (from, to))
        })
        .collect();
    let dominators = body.basic_blocks.dominators();
    let headers: FxHashSet<_> = edges
        .iter()
        .filter(|&&(from, to)| dominators.dominates(to, from))
        .map(|&(_, to)| to)
        .collect();
    if headers.len() != 1 {
        return Err(format!(
            "expected one reachable natural loop header, found {}",
            headers.len()
        ));
    }
    let header = *headers.iter().next().unwrap();
    let header_block = &body.basic_blocks[header];
    let first = effect_spans(header_block)
        .next()
        .unwrap_or(header_block.rapx_terminator().source_info.span);
    if first.is_dummy() || !guard_span.unwrap_or(loop_span).contains(first) {
        return Err(format!(
            "annotated loop does not match MIR header {header:?}"
        ));
    }
    if !acyclic_after_cut(&blocks, &edges, header) {
        return Err("the annotated header does not cut every reachable cycle".into());
    }
    // A peeled/rotated loop can execute a source guard or a body statement
    // before entering the MIR cycle. Such a header is not our source cutpoint.
    for bb in reachable(body, START_BLOCK, Some(header)) {
        // A bypass may be an optimized zero-iteration path. Without another
        // source cutpoint we could silently omit its entry and exit checks.
        if body.basic_blocks[bb]
            .rapx_terminator()
            .successors()
            .next()
            .is_none()
        {
            return Err(format!(
                "a path ending at {bb:?} bypasses the annotated header"
            ));
        }
        if region(body, bb, loop_span)? == Region::Inside {
            return Err(format!(
                "loop effect executes before the MIR header in {bb:?}"
            ));
        }
    }

    let after_header = reachable(body, header, None);
    let preds = body.basic_blocks.predecessors();
    // Walk back from the header, limited to nodes also reachable from it.
    let mut members = FxHashSet::default();
    let mut pending = vec![header];
    while let Some(bb) = pending.pop() {
        if members.insert(bb) {
            pending.extend(
                preds[bb]
                    .iter()
                    .copied()
                    .filter(|p| after_header.contains(p)),
            );
        }
    }
    // Include exit-only statements originating in the loop and any empty
    // routing blocks leading to them. Keep each exit edge separate in the VM.
    let mut empty = FxHashSet::default();
    for &bb in &after_header {
        match region(body, bb, loop_span)? {
            Region::Inside => {
                members.insert(bb);
            }
            Region::Outside if members.contains(&bb) => {
                return Err(format!(
                    "MIR cycle crosses the annotated source loop in {bb:?}"
                ));
            }
            Region::Outside => {}
            Region::Empty => {
                empty.insert(bb);
            }
        }
    }
    pending.extend(members.iter().copied());
    while let Some(bb) = pending.pop() {
        for &p in &preds[bb] {
            if empty.contains(&p) && members.insert(p) {
                pending.push(p);
            }
        }
    }
    for &(from, to) in &edges {
        if to != header && members.contains(&to) && !members.contains(&from) {
            return Err(format!("loop has a secondary entry at {to:?}"));
        }
    }
    if members.iter().any(|&bb| {
        matches!(
            body.basic_blocks[bb].rapx_terminator().kind,
            TerminatorKind::Return
        )
    }) {
        return Err("a return inside this annotated loop is unsupported".into());
    }
    Ok(LoopCfg { header, members })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn cutting_two_latches_makes_a_dag() {
        let [entry, h, a, b, exit] = [0, 1, 2, 3, 4].map(BasicBlock::from_usize);
        let blocks = [entry, h, a, b, exit].into_iter().collect();
        let mut edges = vec![(entry, h), (h, a), (h, b), (b, h), (a, h), (a, exit)];
        assert!(acyclic_after_cut(&blocks, &edges, h));
        edges.extend([(a, b), (b, a)]);
        assert!(!acyclic_after_cut(&blocks, &edges, h));
    }
}
