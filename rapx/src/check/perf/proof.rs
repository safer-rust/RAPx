//! Complete candidate-prefix coverage shared by performance proof rules.

use crate::{
    analysis::path::prefix::acyclic_prefixes,
    proof::{
        cache::PropertyCache,
        query::PredicateProof,
        replay::{ProofGoal, VmCache},
    },
    vm::{RelevantItem, VmExecutor},
};
use rustc_hir::def_id::DefId;
use rustc_middle::{
    mir::{BasicBlock, Body},
    ty::TyCtxt,
};
mod supported;
use supported::{body_supported, prefix_supported};

#[derive(Clone, Copy, PartialEq, Eq)]
pub(in crate::check::perf) enum PrefixKind {
    ReadOnly,
    ByteVec,
}

pub(in crate::check::perf) fn prove_all_prefixes<'tcx>(
    tcx: TyCtxt<'tcx>,
    def_id: DefId,
    body: &Body<'tcx>,
    block: BasicBlock,
    kind: PrefixKind,
    cache: &mut VmCache<'tcx>,
    mut check: impl FnMut(&VmExecutor<'tcx>, &PropertyCache) -> PredicateProof,
) -> bool {
    let Ok(paths) = acyclic_prefixes(body, block, crate::limit::PATH_LIMIT) else {
        return false;
    };
    if paths.is_empty() || !body_supported(body) {
        return false;
    }
    // UTF-8 validation requires complete VM replay and a ValidString proof on each reachable state.
    if kind != PrefixKind::ByteVec
        && !paths
            .iter()
            .all(|path| prefix_supported(tcx, def_id, body, path, kind))
    {
        return false;
    }
    let mut reachable = false;
    let proved = paths.iter().all(|path| {
        let cached = cache.states_for(ProofGoal {
            items: prefix_items(def_id, body, path),
            entry_facts: Vec::new(),
        });
        // Absence can also mean a non-returning call, not an unsatisfiable path.
        !cached.is_empty()
            && cached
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

fn prefix_items<'tcx>(
    def_id: rustc_hir::def_id::DefId,
    body: &Body<'tcx>,
    path: &[BasicBlock],
) -> Vec<RelevantItem<'tcx>> {
    let mut items = Vec::new();
    for (position, &block) in path.iter().enumerate() {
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
