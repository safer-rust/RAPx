use crate::analysis::{
    alias::{AliasPair, FnAliasPairs},
    points_to::PtsGraph,
};
use crate::compat::FxHashSet;

/// Compare complete slots on this path, then keep only the first projection
/// on each side of the exported pair.
pub(super) fn collect_aliases(graph: &PtsGraph, summary: &mut FnAliasPairs) {
    let slots: Vec<_> = graph
        .slots()
        .iter()
        .enumerate()
        .filter(|(_, slot)| slot.local <= summary.arg_size())
        .collect();
    for (i, &(a, left)) in slots.iter().enumerate() {
        for &(b, right) in &slots[i + 1..] {
            if left.local == right.local || !graph.may_alias(a, b) {
                continue;
            }
            let mut pair = AliasPair::new(left.local, right.local);
            pair.lhs_fields.extend(left.fields.first().copied());
            pair.rhs_fields.extend(right.fields.first().copied());
            if left.local > right.local {
                pair.swap();
            }
            summary.add_alias(pair);
        }
    }
}

fn project(graph: &mut PtsGraph, mut idx: usize, fields: &[usize]) -> usize {
    for &field in fields {
        let slot = graph.slots()[idx].project(field);
        idx = graph.ensure_slot(slot, graph.may_drop(idx), graph.need_drop(idx));
    }
    idx
}

/// Map position zero to the destination and subsequent positions to actual arguments.
pub(super) fn apply_callee_summary(graph: &mut PtsGraph, summary: &FnAliasPairs, slots: &[usize]) {
    let sources: FxHashSet<_> = summary
        .aliases()
        .iter()
        .filter(|pair| pair.left_local() == 0)
        .map(AliasPair::right_local)
        .collect();
    for pair in summary.aliases() {
        let (Some(&left), Some(&right)) =
            (slots.get(pair.left_local()), slots.get(pair.right_local()))
        else {
            continue;
        };
        let lhs = project(graph, left, pair.lhs_fields());
        let rhs = project(graph, right, pair.rhs_fields());
        if !graph.may_drop(lhs) || !graph.may_drop(rhs) {
            continue;
        }
        if pair.left_local() == 0 && sources.len() > 1 {
            graph.hold(lhs, rhs);
        } else {
            graph.merge_equivalence(lhs, rhs);
        }
    }
}
