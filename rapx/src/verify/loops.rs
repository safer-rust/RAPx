//! Bind verification targets to loop proofs and report the resulting obligations.
mod unrolling;
use super::{
    checkpoint::{CheckpointKind, CheckpointLocation},
    display::fmt_contract_call,
    report::{CheckResult, ExitKind, LoopContract, Obligation, PropertyCheckResult, UnknownReason},
    target::FunctionTarget,
};
use crate::{
    analysis::path::graph::PathGraph,
    compat::FxHashSet,
    contract::{
        Property, PropertyKind, loop_annotations::LoopAnnotationKind,
        type_invariants::build_type_invariants_for_fn_params,
    },
    limit::TargetTimeBudget,
    proof::loops::{
        LoopProofMode, LoopProofStatuses, direct_return, prove_accesses, prove_with_return,
    },
};
use rustc_middle::{mir::BasicBlock, ty::TyCtxt};
pub(super) use unrolling::repeat_for_target;

pub(super) fn verify_loop_contracts<'tcx>(
    tcx: TyCtxt<'tcx>,
    graph: &PathGraph<'tcx>,
    target: &FunctionTarget<'tcx>,
    annotation_errors: &[(rustc_span::Span, LoopAnnotationKind, String)],
    path_limit: usize,
    budget: TargetTimeBudget,
) -> (
    Vec<PropertyCheckResult<'tcx>>,
    LoopProofStatuses,
    Option<Vec<PropertyCheckResult<'tcx>>>,
) {
    let mut results = annotation_errors
        .iter()
        .map(|(span, kind, message)| PropertyCheckResult {
            checkpoint: CheckpointLocation {
                caller: target.def_id,
                block: BasicBlock::from(0_usize),
            },
            checkpoint_index: 0,
            obligation: Obligation::Loop(LoopContract::Annotation(kind.to_string())),
            path_desc: tcx.sess.source_map().span_to_diagnostic_string(*span),
            property: Property::new_simple(crate::contract::PropertyKind::Unknown),
            result: CheckResult::Unknown(UnknownReason::UnsupportedEffect(vec![format!(
                "could not bind loop {kind}: {message}"
            )])),
        })
        .collect::<Vec<_>>();
    if target.loop_annotations.is_empty() {
        return (results, LoopProofStatuses::default(), None);
    }
    let (proofs, mut statuses, returned) = prove_with_return(
        graph,
        target.body,
        &target.loop_annotations,
        &target.caller_requires,
        path_limit,
        budget,
        LoopProofMode::Reachable,
    );
    results.extend(proofs.into_iter().map(|check| {
        let clause = fmt_contract_call(tcx, &check.property, None, Some(target.def_id));
        PropertyCheckResult {
            checkpoint: CheckpointLocation {
                caller: target.def_id,
                block: check.header,
            },
            checkpoint_index: check.header.as_usize(),
            obligation: Obligation::Loop(LoopContract::Clause {
                phase: check.phase,
                clause,
            }),
            path_desc: check.path_desc,
            property: check.property,
            result: check.result,
        }
    }));
    // Unbound source clauses may belong to any of this function's loops.
    if !annotation_errors.is_empty() {
        for status in statuses.values_mut() {
            status.discard_unbound_facts();
        }
    }
    let exit = returned.and_then(|proof| {
        if !annotation_errors.is_empty() || target.loop_annotations.len() != 1 {
            return None;
        }
        let status = statuses.get_mut(&proof.header)?;
        let header = proof.header;
        let block = direct_return(graph, &target.invariants, proof)?;
        let exit = target
            .invariants
            .iter()
            .cloned()
            .map(|property| PropertyCheckResult {
                checkpoint: CheckpointLocation {
                    caller: target.def_id,
                    block,
                },
                checkpoint_index: block.as_usize(),
                obligation: Obligation::Exit(ExitKind::Invariant),
                path_desc: format!("loop {header:?} exhausted, accumulator moved to return"),
                property,
                result: CheckResult::ProvedByRule,
            })
            .collect();
        status.invariant = true;
        Some(exit)
    });
    if target.loop_annotations.len() == 1
        && annotation_errors.is_empty()
        && let Some((&header, status)) = statuses.iter_mut().next()
        && status.invariant
        && !status.refuted
        && check_slice_accesses(graph, target, header).is_some()
    {
        status.certify_slice_walk();
    }
    (results, statuses, exit)
}

fn check_slice_accesses<'tcx>(
    graph: &PathGraph<'tcx>,
    target: &FunctionTarget<'tcx>,
    header: BasicBlock,
) -> Option<()> {
    let tcx = graph.tcx();
    // An element's old value cannot be used as an entry assumption on
    // later visits. Restrict this plan to the built-in type obligations.
    let builtins = build_type_invariants_for_fn_params(tcx, target.def_id, target.body);
    if target
        .caller_requires
        .iter()
        .chain(&target.invariants)
        .any(|p| !builtins.contains(p))
    {
        return None;
    }
    let mut offsets = FxHashSet::default();
    let mut borrows = FxHashSet::default();
    for cp in target.all_checkpoints() {
        let props = target.properties_for_callsite(cp);
        match cp.kind {
            CheckpointKind::UnsafeCall if matches!(props, [p] if p.kind()==Some(PropertyKind::InBound)) =>
            {
                offsets.insert(cp.block);
            }
            CheckpointKind::RawPtrDeref
                if cp.is_mut_ref
                    && [
                        PropertyKind::InBound,
                        PropertyKind::Alias,
                        PropertyKind::Init,
                        PropertyKind::Align,
                        PropertyKind::NonNull,
                        PropertyKind::Allocated,
                    ]
                    .iter()
                    .all(|kind| props.iter().any(|p| p.kind() == Some(*kind))) =>
            {
                borrows.insert((cp.block, cp.stmt_index));
            }
            _ => return None,
        }
    }
    prove_accesses(graph, &target.loop_annotations, header, offsets, borrows)
}
