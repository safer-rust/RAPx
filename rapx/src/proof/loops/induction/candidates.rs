//! Auxiliary loop hypotheses. Only facts proved on all incoming paths and
//! backedges under the final set of hypotheses may escape this module.

use super::*;
use crate::analysis::dataflow::loop_sensitivity::header_bounds;
use crate::proof::houdini;

impl<'tcx> LoopVerifier<'_, 'tcx> {
    fn bound_checks(
        &mut self,
        target: &LoopProofTarget,
        paths: &[LoopProofPath<'tcx>],
        goals: &[&Property<'tcx>],
        head: Option<&LoopContractStep<'tcx>>,
    ) -> Vec<PathEvidence> {
        self.check_paths(
            target,
            Some(paths),
            goals,
            head,
            &[],
            Some(&[LoopProofPath::default()]),
            true,
        )
        .0
    }

    pub(super) fn infer_bounds(
        &mut self,
        target: &LoopProofTarget,
        clauses: &[LoopAnnotation<'tcx>],
        status: &mut LoopProofStatus,
    ) {
        let header = target.header;
        let mut bounds = header_bounds(self.graph, header);
        let mut declared: Vec<_> = clauses
            .iter()
            .flat_map(|c| &c.properties)
            .cloned()
            .collect();
        bounds.retain(|bound| !declared.contains(&bound.property()));
        if bounds.is_empty() || reentered_from_outside(self.graph, header) {
            return;
        }
        let Some(incoming) = self.entry_paths(header) else {
            return;
        };
        let Some(iterations) = self.iteration_paths(header, &[], None) else {
            return;
        };
        if incoming.is_empty() || iterations.is_empty() {
            return;
        }
        let incoming = self.plan_paths(incoming, &[], &FxHashSet::default());
        let iterations = self.plan_paths(iterations, &[], &FxHashSet::default());
        let havoc: Vec<_> = self
            .graph
            .cfg
            .body()
            .local_decls
            .iter_enumerated()
            .filter_map(|(local, decl)| scalar_value(decl.ty).then_some(local))
            .collect();
        // Initiation has no hypotheses and only needs to be checked once.
        // Already certified clauses can be assumed. Otherwise the declared
        // properties must survive the same fixed point as the auxiliary ones.
        let mut properties = if status.invariant {
            Vec::new()
        } else {
            std::mem::take(&mut declared)
        };
        let required = properties.len();
        properties.extend(bounds.iter().map(|bound| bound.property()));
        let goals: Vec<_> = properties.iter().collect();
        let entries = self.bound_checks(target, &incoming, &goals, None);
        if !entries[..required].iter().all(PathEvidence::proved) {
            return;
        }
        let candidates = entries
            .into_iter()
            .enumerate()
            .filter(|(_, entry)| entry.proved())
            .collect();
        let budget = self.cache.budget;
        let proved = houdini::infer(
            candidates,
            || budget.expired(),
            |candidates| {
                let goals: Vec<_> = candidates.iter().map(|(i, _)| &properties[*i]).collect();
                let head = LoopContractStep {
                    target: target.clone(),
                    frame_entry: 0,
                    kind: LoopAnnotationKind::Invariant,
                    proved: false,
                    effect: LoopStepEffect::Facts {
                        havoc: havoc.clone(),
                        buffers: Vec::new(),
                        facts: declared
                            .iter()
                            .chain(goals.iter().copied())
                            .cloned()
                            .collect(),
                        range_start: None,
                        valued_exits: Vec::new(),
                    },
                };
                self.bound_checks(target, &iterations, &goals, Some(&head))
            },
            PathEvidence::proved,
        );
        let Some((candidates, backedges)) = proved else {
            return;
        };
        // Filtering preserves the original order. Never replace a failed
        // obligation with a proof of a weaker subset of user clauses.
        if required > 0 {
            if !candidates
                .iter()
                .take(required)
                .map(|(i, _)| *i)
                .eq(0..required)
                || self
                    .evidence
                    .get(&header)
                    .is_some_and(|goals| goals.values().any(ClauseEvidence::refuted))
            {
                return;
            }
            self.evidence.remove(&header);
            status.invariant = true;
        }
        for ((i, entry), backedge) in candidates.into_iter().zip(backedges) {
            let phases = if i < required {
                ["first entry", "backedge"]
            } else {
                status.inferred_bounds.push(bounds[i - required].clone());
                ["inferred first entry", "inferred backedge"]
            };
            self.record_evidence(target, phases[0], &properties[i], entry);
            self.record_evidence(target, phases[1], &properties[i], backedge);
        }
    }
}
