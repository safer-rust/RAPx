//! Bind verification targets to loop proofs and report the resulting obligations.
mod unrolling;
use super::{
    checkpoint::{CheckpointKind, CheckpointLocation},
    display::fmt_loop_contract,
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
use rustc_hir::def_id::DefId;
use rustc_middle::{mir::BasicBlock, ty::TyCtxt};
pub(super) use unrolling::{array_exit_repeat, repeat_for_target};

pub(super) fn verify_loop_contracts<'tcx>(
    tcx: TyCtxt<'tcx>,
    graph: &PathGraph<'tcx>,
    target: &FunctionTarget<'tcx>,
    annotation_errors: &[(rustc_span::Span, LoopAnnotationKind, String)],
    path_limit: usize,
    budget: TargetTimeBudget,
    prove_methods: impl FnOnce(DefId, DefId) -> bool,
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
            is_cleanup: false,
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
        let clause = fmt_loop_contract(tcx, target.def_id, &check.property);
        PropertyCheckResult {
            checkpoint: CheckpointLocation {
                caller: target.def_id,
                block: check.header,
            },
            is_cleanup: false,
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
        let block = direct_return(graph, &target.invariants, proof, prove_methods)?;
        let exit = target
            .invariants
            .iter()
            .cloned()
            .map(|property| PropertyCheckResult {
                checkpoint: CheckpointLocation {
                    caller: target.def_id,
                    block,
                },
                is_cleanup: false,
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

impl<'tcx> super::VerifyDriver<'tcx> {
    /// Check the base case and induction step in the same generic environment.
    /// Recheck loop-free bodies on demand so proof availability never depends
    /// on target selection, scheduling, or a recursive assumption.
    pub(super) fn prove_builder_methods(
        &self,
        target: &FunctionTarget<'tcx>,
        init: DefId,
        step: DefId,
        budget: TargetTimeBudget,
        progress: &super::progress::VerifyProgress,
    ) -> bool {
        use super::{ExitVerification, target::VerifyTargetCollector};
        use crate::{
            analysis::safety_flow::is_unsafe_fn, contract::MirBase as _,
            util::mir_utils::collect_return_block_indices,
        };
        use rustc_middle::mir::{Local, RETURN_PLACE};
        if target.invariants.is_empty()
            || target.body.is_some()
            || target.owner_struct_def_id.is_none()
            || target.all_checkpoints().next().is_some()
            || !matches!(
                self.config.postfix_repeat,
                super::config::PostfixRepeat::Auto
            )
        {
            return false;
        }
        let mut collector = VerifyTargetCollector::new(self.tcx, self.config.clone());
        let mut expected = target.invariants.clone();
        for invariant in &mut expected {
            let mut returned = true;
            safety_tags::ir::map_property_places(invariant, &mut |place| {
                returned &= place.base.to_local() == RETURN_PLACE;
            });
            if !returned {
                return false;
            }
        }
        for id in [init, step] {
            if budget.expired()
                || is_unsafe_fn(self.tcx, id)
                || !collector.declared_requires(id).is_empty()
                || !collector.collected_loops(id).errors.is_empty()
            {
                return false;
            }
            let callee = collector.build_function_target(id, None);
            if callee.owner_struct_def_id != target.owner_struct_def_id
                || !callee.loop_annotations.is_empty()
            {
                return false;
            }
            if id == step {
                for fact in &mut expected {
                    crate::contract::place::rebind_property_place_at(
                        fact,
                        Local::from_usize(1),
                        &[],
                    );
                    crate::contract::place::strip_origin(fact);
                    let Some(original) = callee.invariants.iter().find(|candidate| {
                        let mut bound = (*candidate).clone();
                        crate::contract::place::strip_origin(&mut bound);
                        &bound == fact
                    }) else {
                        return false;
                    };
                    if !callee.caller_requires.contains(original) {
                        return false;
                    }
                    *fact = original.clone();
                }
            }
            let proof =
                self.verify_function_target(&callee, &[], budget, progress, ExitVerification::Full);
            let returns = collect_return_block_indices(self.tcx, id);
            if returns.is_empty()
                || proof.limits.timed_out
                || proof.limits.has_coverage_limit()
                || proof.limits.assumed_loop_contract
                || !proof.all_required_proved()
                || !expected.iter().all(|fact| {
                    returns.iter().all(|&block| {
                        proof.results.iter().any(|r| {
                            r.obligation == Obligation::Exit(ExitKind::Invariant)
                                && r.checkpoint.block == block
                                && &r.property == fact
                                && r.result.is_proved()
                        })
                    })
                })
            {
                return false;
            }
        }
        !budget.expired()
    }
}
