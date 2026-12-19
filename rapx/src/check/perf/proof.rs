//! Complete candidate-prefix coverage shared by performance proof rules.

use super::path::{TargetPrefix, target_prefixes};
use crate::{
    compat::MirTerminatorExt as _,
    proof::{
        cache::PropertyCache,
        query::PredicateProof,
        replay::{ProofGoal, VmCache},
    },
    vm::{RelevantItem, VmExecutor, outcome::ExecutionStatus},
};
use rustc_hir::def_id::DefId;
use rustc_middle::{
    mir::{BasicBlock, Body, TerminatorKind},
    ty::TyCtxt,
};
mod supported;
use supported::body_supported;

pub(in crate::check::perf) fn prove_all_prefixes<'tcx>(
    tcx: TyCtxt<'tcx>,
    def_id: DefId,
    body: &Body<'tcx>,
    block: BasicBlock,
    cache: &mut VmCache<'tcx>,
    mut check: impl FnMut(&VmExecutor<'tcx>, &PropertyCache) -> PredicateProof,
) -> bool {
    if !body_supported(body) {
        return false;
    }
    let Some(paths) = target_prefixes(tcx, def_id, body, block) else {
        return false;
    };
    let mut reachable = false;
    let has_cutoffs = paths.iter().any(|path| path.cutoff);
    let proved = paths.iter().all(|path| {
        let cached = cache.states_for(ProofGoal {
            items: prefix_items(def_id, body, path),
            entry_facts: Vec::new(),
        });
        if cached.is_empty() {
            return has_cutoffs && can_prune_on_switch(body, &path.blocks);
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
                    reachable = true;
                    result.is_proved()
                }
            })
    });
    proved && reachable
}

// An empty replay can reflect a non-returning call. Accept it only when
// the VM could have pruned the path at a SwitchInt and no call was replayed.
fn can_prune_on_switch(body: &Body<'_>, path: &[BasicBlock]) -> bool {
    let mut has_switch = false;
    for edge in path.windows(2) {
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
) -> Vec<RelevantItem<'tcx>> {
    let path = &prefix.blocks;
    let mut items = Vec::new();
    for (position, &block) in path.iter().enumerate() {
        // A cutoff includes the incoming edge only, before any new statements.
        if prefix.cutoff && position + 1 == path.len() {
            break;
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
