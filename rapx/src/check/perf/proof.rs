//! Complete candidate-prefix coverage shared by performance proof rules.

use super::path::{TargetPrefix, target_prefixes};
use crate::{
    analysis::path::graph::PathGraph,
    compat::MirTerminatorExt as _,
    contract::loop_annotations::{self, LoopAnnotations},
    limit::{self, TargetTimeBudget},
    proof::{
        cache::PropertyCache,
        query::PredicateProof,
        replay::{ProofGoal, VmCache},
    },
    verify::loops::contract::{LoopPlan, LoopProofStatuses, prove_loop_contracts},
    vm::{RelevantItem, VmExecutor, outcome::ExecutionStatus},
};
use rustc_hir::def_id::DefId;
use rustc_middle::{
    mir::{BasicBlock, Body, TerminatorKind},
    ty::TyCtxt,
};
mod supported;
use supported::body_supported;

pub(super) struct PerfProof<'tcx> {
    body: &'tcx Body<'tcx>,
    graph: PathGraph<'tcx>,
    cache: VmCache<'tcx>,
    summaries: Option<(LoopAnnotations<'tcx>, LoopProofStatuses)>,
}

impl<'tcx> PerfProof<'tcx> {
    pub(super) fn new(tcx: TyCtxt<'tcx>, def_id: DefId, body: &'tcx Body<'tcx>) -> Option<Self> {
        if !body_supported(body) {
            return None;
        }
        let mut graph = PathGraph::new_with_body(tcx, def_id, body);
        graph.find_scc();
        Some(Self {
            body,
            graph,
            cache: VmCache::new(tcx, def_id, None),
            summaries: None,
        })
    }

    pub(super) fn prove_at(
        &mut self,
        block: BasicBlock,
        mut check: impl FnMut(&VmExecutor<'tcx>, &PropertyCache) -> PredicateProof,
    ) -> bool {
        let original = target_prefixes(&self.graph, block, None);
        if let Some(paths) = original.as_deref()
            && check_prefixes(
                &mut self.cache,
                self.graph.def_id(),
                self.body,
                paths,
                None,
                &mut check,
            ) == Some(true)
        {
            return true;
        }
        let (annotations, proofs) = self.summaries.get_or_insert_with(|| {
            let loops = loop_annotations::collect(self.graph.tcx(), self.graph.def_id());
            if loops.by_header.is_empty() || !loops.errors.is_empty() {
                return Default::default();
            }
            // Perf's replay starts with no function contract assumptions.
            let (_, proofs) = prove_loop_contracts(
                &self.graph,
                None,
                &loops.by_header,
                &[],
                limit::PATH_LIMIT,
                TargetTimeBudget::new(limit::PERF_PATH_TIMEOUT_SECS),
            );
            (loops.by_header, proofs)
        });
        let Some((graph, plan)) =
            LoopPlan::prepare_proved_exits(&self.graph, annotations, proofs, block)
        else {
            return false;
        };
        let Some(paths) = target_prefixes(&graph, block, Some(&plan)) else {
            return false;
        };
        let Some(reachable) = check_prefixes(
            &mut self.cache,
            self.graph.def_id(),
            self.body,
            &paths,
            Some(&plan),
            &mut check,
        ) else {
            return false;
        };
        // A satisfiable summary can include states that no concrete run
        // reaches. Require a reachable candidate from ordinary replay.
        reachable || self.has_reachable_prefix(original.as_deref().unwrap_or_default(), &mut check)
    }

    fn has_reachable_prefix(
        &mut self,
        paths: &[TargetPrefix],
        check: &mut impl FnMut(&VmExecutor<'tcx>, &PropertyCache) -> PredicateProof,
    ) -> bool {
        paths.iter().filter(|path| !path.cutoff).any(|path| {
            self.cache
                .states_for(ProofGoal {
                    items: prefix_items(self.graph.def_id(), self.body, path, None),
                    entry_facts: Vec::new(),
                })
                .iter()
                .any(|(state, checks)| {
                    matches!(check(state, checks), PredicateProof::Checked(result) if result.is_proved())
                })
        })
    }
}

/// Returns whether a concrete prefix witnesses reachability if coverage succeeds.
fn check_prefixes<'tcx>(
    cache: &mut VmCache<'tcx>,
    def_id: DefId,
    body: &Body<'tcx>,
    paths: &[TargetPrefix],
    plan: Option<&LoopPlan<'tcx>>,
    check: &mut impl FnMut(&VmExecutor<'tcx>, &PropertyCache) -> PredicateProof,
) -> Option<bool> {
    let mut reachable = false;
    let can_have_pruned_paths = plan.is_some() || paths.iter().any(|path| path.cutoff);
    let proved = paths.iter().all(|path| {
        let items = prefix_items(def_id, body, path, plan);
        let concrete = !items
            .iter()
            .any(|item| matches!(item, RelevantItem::LoopContract(_)));
        let cached = cache.states_for(ProofGoal {
            items,
            entry_facts: Vec::new(),
        });
        if cached.is_empty() {
            return can_have_pruned_paths && can_prune_on_switch(body, &path.blocks, plan);
        }
        if path.cutoff {
            return cached.iter().all(|(state, _)| {
                state.execution_status() == ExecutionStatus::Complete
                    && state.path_implies(&z3::ast::Bool::from_bool(false))
            });
        }
        cached
            .iter()
            .all(|(state, checks)| match check(state, checks) {
                PredicateProof::Unreachable => true,
                PredicateProof::Checked(result) => {
                    reachable |= concrete;
                    result.is_proved()
                }
            })
    });
    proved.then_some(reachable)
}

// An empty replay can reflect a non-returning call. Accept it only when
// the VM could have pruned the path at a SwitchInt and no call was replayed.
fn can_prune_on_switch(body: &Body<'_>, path: &[BasicBlock], plan: Option<&LoopPlan<'_>>) -> bool {
    let mut has_switch = false;
    for edge in path.windows(2) {
        if plan.is_some_and(|plan| {
            plan.forwards(edge[0].as_usize()) || plan.exit_step(edge[0], edge[1]).is_some()
        }) {
            continue;
        }
        match body.basic_blocks[edge[0]].rapx_terminator().kind {
            TerminatorKind::SwitchInt { .. } => has_switch = true,
            TerminatorKind::Goto { .. } | TerminatorKind::Assert { .. } => {}
            _ => return false,
        }
    }
    has_switch
}

fn prefix_items<'tcx>(
    def_id: rustc_hir::def_id::DefId,
    body: &Body<'tcx>,
    prefix: &TargetPrefix,
    plan: Option<&LoopPlan<'tcx>>,
) -> Vec<RelevantItem<'tcx>> {
    let path = &prefix.blocks;
    let mut items = Vec::new();
    for (position, &block) in path.iter().enumerate() {
        // A cutoff includes the incoming edge only, before any new statements.
        if prefix.cutoff && position + 1 == path.len() {
            break;
        }
        if let Some(&next) = path.get(position + 1)
            && let Some(step) = plan.and_then(|plan| plan.exit_step(block, next))
        {
            items.push(RelevantItem::LoopContract(step.clone()));
            continue;
        }
        if plan.is_some_and(|plan| plan.forwards(block.as_usize())) {
            continue;
        }
        for stmt_index in 0..body.basic_blocks[block].statements.len() {
            items.push(RelevantItem::Statement {
                def_id,
                block,
                global_block: None,
                stmt_index,
            });
        }
        // The last block contains the candidate operation. Its statements
        // compute the operands; its terminator must never enter this prefix.
        if let Some(&next) = path.get(position + 1) {
            items.push(RelevantItem::Terminator {
                def_id,
                block,
                global_block: None,
                switch_succ: Some(next),
            });
        }
    }
    items
}
