//! Induction for methods whose only live input at the loop head is &mut self.
//! Replay from an arbitrary valid receiver and check the same obligations at
//! every backedge, normal return and unwind exit.
use super::*;
use crate::contract::loop_annotations::LoopAnnotationKind;
use rustc_middle::mir::{
    Place, ProjectionElem, START_BLOCK,
    visit::{PlaceContext, Visitor},
};

struct HeaderInputs {
    receiver: Local,
    snapshots: FxHashSet<Local>,
    invalid: bool,
}

impl<'tcx> Visitor<'tcx> for HeaderInputs {
    fn visit_place(&mut self, place: &Place<'tcx>, context: PlaceContext, location: Location) {
        // Reborrowing *self is permitted. The reference local itself must
        // remain unchanged. Still visit indices in more complex projections.
        if place.local == self.receiver
            && matches!(
                &place.projection[..],
                [ProjectionElem::Deref] | [ProjectionElem::Deref, ProjectionElem::Field(..)]
            )
        {
            return;
        }
        self.super_place(place, context, location);
    }

    fn visit_local(&mut self, local: Local, context: PlaceContext, _: Location) {
        // Replacing the receiver would change which object the exit facts describe.
        if (local == self.receiver && (context.is_mutating_use() || context.may_observe_address()))
            || (self.snapshots.contains(&local)
                && context.is_use()
                && !context.is_place_assignment())
        {
            self.invalid = true;
        }
    }
}

impl<'target, 'tcx> FunctionVerifier<'target, 'tcx> {
    pub(in crate::verify) fn receiver_induction(
        tcx: TyCtxt<'tcx>,
        target: &'target FunctionTarget<'tcx>,
        config: Rc<VerifyConfig>,
        budget: TargetTimeBudget,
        proofs: &LoopProofStatuses,
    ) -> Option<Vec<PropertyCheckResult<'tcx>>> {
        let body = target
            .body
            .unwrap_or_else(|| tcx.optimized_mir(target.def_id));
        let receiver = Local::from_usize(1);
        if body.arg_count != 1
            || !matches!(
                body.local_decls[receiver].ty.kind(),
                TyKind::Ref(_, _, rustc_middle::ty::Mutability::Mut)
            )
            || !body.return_ty().is_unit()
            || target.loop_annotations.len() != 1
            || target.invariants.is_empty()
            || target.caller_requires != target.invariants
            || target
                .invariants
                .iter()
                .any(|p| property_roots(p) != FxHashSet::from_iter([receiver]))
            || target.all_checkpoints().next().is_some()
        {
            return None;
        }
        let entry = &body.basic_blocks[START_BLOCK];
        let TerminatorKind::Goto { target: header, .. } = entry.rapx_terminator().kind else {
            return None;
        };
        let proof = proofs.get(&header)?;
        let clauses = target.loop_annotations.get(&header)?;
        let infer = matches!(clauses.as_slice(), [clause]
            if clause.site.name == LoopAnnotationKind::Invariant && clause.properties.is_empty());
        if proof.refuted
            || !(proof.invariant || infer)
            || !body.basic_blocks.predecessors()[START_BLOCK].is_empty()
        {
            return None;
        }
        // Only ghost scalar snapshots may distinguish the initial visit.
        // They must not affect control, stores or calls in later iterations.
        let mut reads = HeaderInputs {
            receiver,
            snapshots: FxHashSet::default(),
            invalid: false,
        };
        for stmt in &entry.statements {
            match &stmt.kind {
                StatementKind::StorageLive(_)
                | StatementKind::StorageDead(_)
                | StatementKind::Nop => {}
                StatementKind::Assign(a) => {
                    let dest = a.0.as_local()?;
                    let Rvalue::Use(Operand::Copy(p), ..) = &a.1 else {
                        return None;
                    };
                    if dest.as_usize() <= body.arg_count
                        || !body.local_decls[dest].ty.is_integral()
                        || !(p.local == receiver
                            && matches!(
                                &p.projection[..],
                                [ProjectionElem::Deref, ProjectionElem::Field(..)]
                            )
                            || p.as_local().is_some_and(|l| reads.snapshots.contains(&l)))
                    {
                        return None;
                    }
                    reads.snapshots.insert(dest);
                }
                _ => return None,
            }
        }
        for (bb, data) in body.basic_blocks.iter_enumerated().skip(1) {
            reads.visit_basic_block_data(bb, data);
        }
        if reads.invalid {
            return None;
        }
        // The first block cannot be re-entered. All other incoming edges must
        // be unconditional so cutting them leaves every exit path intact.
        let mut latches = Vec::new();
        for &bb in &body.basic_blocks.predecessors()[header] {
            if bb == START_BLOCK {
                continue;
            }
            let data = &body.basic_blocks[bb];
            if !matches!(data.rapx_terminator().kind, TerminatorKind::Goto { .. })
                || data.is_cleanup
            {
                return None;
            }
            latches.push(bb);
        }
        if latches.is_empty() {
            return None;
        }
        let mut inliner = PathInliner::new_with_body(
            tcx,
            config,
            target.def_id,
            0,
            target.body,
            target.callee_bodies.clone(),
            Some(budget),
        );
        inliner.stop_at_backedges(&latches);
        let verifier = Self::from_inliner(
            tcx,
            target,
            None,
            &mut inliner,
            &LoopProofStatuses::default(),
        );
        let limits = verifier.limits();
        if limits.has_coverage_limit() || limits.assumed_loop_contract || budget.expired() {
            return None;
        }
        // A partial replay (including an omitted exit) proves nothing here.
        let mut results = verifier.verify_invariants(budget)?;
        if budget.expired()
            || results.iter().any(|r| !r.result.is_proved())
            || results.len() != verifier.path_tree.to_vecs().len() * target.invariants.len()
            || latches
                .iter()
                .any(|bb| !results.iter().any(|r| r.checkpoint.block == *bb))
        {
            return None;
        }
        for result in &mut results {
            if latches.contains(&result.checkpoint.block) {
                result.path_desc = format!("receiver invariant on backedge {}", result.path_desc);
            }
        }
        Some(results)
    }
}
