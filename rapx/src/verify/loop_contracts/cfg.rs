//! Identify one source loop in the exact MIR body used for induction.
//!
//! Removing all edges back to the header must leave an acyclic CFG. The
//! natural loop alone is too small: an assignment on a `break` arm can be
//! outside its SCC, but must execute *before* the exit postcondition.

use crate::compat::{FxHashSet, MirTerminatorExt as _};
use crate::graphs::cfg::acyclic_cut_regions;
use rustc_data_structures::graph::{Successors, scc::Sccs};
use rustc_middle::mir::{
    BasicBlock, BasicBlockData, Body, Operand, Rvalue, START_BLOCK, StatementKind, TerminatorKind,
};
use rustc_span::Span;

pub(super) struct LoopCfg {
    pub header: BasicBlock,
    /// Includes exit-only arms. Leaving this set is a source loop exit.
    pub members: FxHashSet<BasicBlock>,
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
    let blocks = &body.basic_blocks;
    let edges = || {
        blocks
            .reverse_postorder()
            .iter()
            .flat_map(|&from| blocks.successors(from).map(move |to| (from, to)))
    };
    let dominators = blocks.dominators();
    let headers: FxHashSet<_> = edges()
        .filter(|&(from, to)| dominators.dominates(to, from))
        .map(|(_, to)| to)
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
    let (before_header, after_header) = acyclic_cut_regions(blocks, START_BLOCK, header)
        .ok_or("the annotated header does not cut every reachable cycle")?;
    // A peeled/rotated loop can execute a source guard or a body statement
    // before entering the MIR cycle. Such a header is not our source cutpoint.
    for bb in before_header {
        // A bypass may be an optimized zero-iteration path. Without another
        // source cutpoint we could silently omit its entry and exit checks.
        if blocks.successors(bb).next().is_none() {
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

    let sccs = Sccs::<_, usize>::new(blocks);
    let header_scc = sccs.scc(header);
    let mut members = FxHashSet::default();
    // Postorder visits exit-only effects before the empty routing blocks
    // that lead to them. The header SCC already accounts for backedges.
    for bb in after_header {
        let in_cycle = sccs.scc(bb) == header_scc;
        let inside = match region(body, bb, loop_span)? {
            Region::Inside => true,
            Region::Empty => in_cycle || blocks.successors(bb).any(|to| members.contains(&to)),
            Region::Outside if in_cycle => {
                return Err(format!(
                    "MIR cycle crosses the annotated source loop in {bb:?}"
                ));
            }
            Region::Outside => false,
        };
        if inside {
            members.insert(bb);
        }
    }
    for (from, to) in edges() {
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
