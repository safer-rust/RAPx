//! Extract checkpoint paths for UTF-8 validation. Replay belongs to the caller.
use super::*;
use crate::proof::replay::ProofGoal;
use crate::verify::{VerifyDriver, VerifyTargetCollector};

use crate::analysis::path::prefix::acyclic_prefixes;
use crate::limit::PATH_LIMIT;
use rustc_middle::mir::Body;

pub(crate) struct CallPaths<'tcx> {
    pub goals: Vec<ProofGoal<'tcx>>,
    pub complete: bool,
}

/// Slice the paths to a call argument using verify's checkpoint traversal.
pub(crate) fn call_paths<'tcx>(
    tcx: TyCtxt<'tcx>,
    caller: DefId,
    callee: DefId,
    location: rustc_middle::mir::Location,
    input: &Operand<'tcx>,
    kind: PropertyKind,
) -> CallPaths<'tcx> {
    let config = Rc::new(VerifyConfig::default());
    let mut target =
        VerifyTargetCollector::new(tcx, Rc::clone(&config)).build_function_target(caller, None);
    // A standalone call-site query assumes no preconditions on the caller.
    target.caller_requires.clear();
    let argument = ContractExpr::Place(crate::contract::ContractPlace::arg(0));
    let property = Property::new_atom(kind, vec![PropertyArg::Expr(argument)]);
    target.checkpoints.push(Checkpoint {
        caller,
        callee: Some(callee),
        args: vec![input.clone()],
        block: location.block,
        stmt_index: location.statement_index,
        destination: None,
        is_mut_ref: false,
        requires: vec![property.clone()],
        kind: CheckpointKind::UnsafeCall,
    });
    let checkpoint = target.checkpoints.last().unwrap();
    let mut paths = IndexMap::new();
    let mut limits = VerificationLimits::default();
    let mut coverage = Coverage::default();
    let max_repeat = VerifyDriver::new(tcx, Rc::clone(&config)).max_repeat_for_target(&target);
    for repeat in 0..=max_repeat {
        let mut extractor = PathExtractor::new_with_body(
            tcx,
            Rc::clone(&config),
            target.def_id,
            repeat,
            target.body,
            target.callee_bodies.clone(),
        );
        let verifier =
            FunctionVerifier::from_extractor(tcx, &target, Some(checkpoint), &mut extractor);
        limits.merge(verifier.limits());
        let tree = &verifier.path_tree;
        for slice in verifier
            .slicer
            .visit_path_tree_batch(tree, checkpoint, &[&property])
        {
            let key = slice.path.blocks.clone();
            paths.entry(key).or_insert_with_key(|blocks| {
                coverage.record(&verifier, blocks);
                verifier.prepare_goal(tree, slice, &[])
            });
        }
    }

    let complete = !limits.path_limited
        && !limits.mono_limited
        && !limits.array_length_limited
        && !coverage.incomplete
        && acyclic_prefixes(tcx.optimized_mir(caller), location.block, PATH_LIMIT).is_ok_and(
            |paths| !paths.is_empty() && paths.iter().all(|p| coverage.prefixes.contains(p)),
        );
    CallPaths {
        goals: paths.into_values().collect(),
        complete,
    }
}

#[derive(Default)]
struct Coverage {
    prefixes: FxHashSet<Vec<BasicBlock>>,
    callees: FxHashSet<usize>,
    incomplete: bool,
}

impl Coverage {
    fn record(&mut self, verifier: &FunctionVerifier<'_, '_>, blocks: &[usize]) {
        let mut prefix = Vec::new();
        for (i, &global) in blocks.iter().enumerate() {
            let (owner, local) = verifier
                .path_tree
                .block_fn_of(global)
                .unwrap_or((verifier.target.def_id, global));
            let frame = global - local;
            let block = BasicBlock::from_usize(local);
            let body = verifier
                .slicer
                .body_for_entry(frame, owner)
                .unwrap_or_else(|| verifier.tcx.optimized_mir(owner));
            if frame == 0 {
                prefix.push(block);
            } else if self.callees.insert(frame) && !single_return_path(body) {
                self.incomplete = true;
            }

            // A block sequence cannot distinguish switch labels with the same target.
            if let TerminatorKind::SwitchInt { targets, .. } =
                &body.basic_blocks[block].rapx_terminator().kind
                && let Some(&next) = blocks.get(i + 1)
                && targets
                    .all_targets()
                    .iter()
                    .filter(|b| frame + b.as_usize() == next)
                    .count()
                    > 1
            {
                self.incomplete = true;
            }
        }
        self.prefixes.insert(prefix);
    }
}

// Caller prefixes alone cannot certify combinations of branches inside callees.
fn single_return_path(body: &Body<'_>) -> bool {
    let mut returns = 0;
    for (block, data) in body.basic_blocks.iter_enumerated() {
        if matches!(data.rapx_terminator().kind, TerminatorKind::Return) {
            let Ok(paths) = acyclic_prefixes(body, block, PATH_LIMIT) else {
                return false;
            };
            returns += paths.len();
            if returns > 1 {
                return false;
            }
        }
    }
    returns == 1
}
