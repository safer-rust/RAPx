//! Auxiliary loop hypotheses. Only facts proved on all incoming paths and
//! backedges under the final set of hypotheses may escape this module.

use super::*;
use crate::analysis::dataflow::loop_sensitivity::{ScalarBound, header_bounds};
use crate::proof::houdini;

impl<'tcx> LoopVerifier<'_, 'tcx> {
    pub(super) fn infer_links(&mut self, target: &LoopProofTarget) {
        let Some(goals) = self.link_candidates(target.header) else {
            return;
        };
        let incoming = self.entry_paths(target.header);
        let budget = self.cache.budget;
        // Private heap replay depends on the entire candidate set.
        let proved = houdini::infer(
            goals,
            || budget.expired(),
            |facts| self.pointer_checks(target, facts, incoming.as_deref()).0,
            pointer::PointerCheck::proved,
        );
        if let Some((facts, checks)) = proved {
            self.record_pointer_checks(target, &facts, checks, true);
        }
    }

    fn bound_checks(
        &mut self,
        target: &LoopProofTarget,
        paths: &[LoopProofPath<'tcx>],
        goals: &[&Property<'tcx>],
        head: Option<&LoopContractStep<'tcx>>,
    ) -> Vec<PathEvidence> {
        let mut checks: Vec<_> = goals.iter().map(|_| PathEvidence::default()).collect();
        self.check_paths(
            target,
            PathOutput::Candidates(&mut checks),
            Some(paths),
            goals,
            head,
            &[],
            Some(&[LoopProofPath::default()]),
            true,
        );
        checks
    }

    pub(super) fn infer_bounds(
        &mut self,
        target: &LoopProofTarget,
        clauses: &[LoopAnnotation<'tcx>],
    ) -> Vec<ScalarBound> {
        let header = target.header;
        let mut bounds = header_bounds(self.graph, header);
        let declared: Vec<_> = clauses
            .iter()
            .flat_map(|c| &c.properties)
            .cloned()
            .collect();
        bounds.retain(|bound| !declared.contains(&bound.property()));
        if bounds.is_empty() || reentered_from_outside(self.graph, header) {
            return Vec::new();
        }
        let Some(incoming) = self.entry_paths(header) else {
            return Vec::new();
        };
        let Some(iterations) = self.iteration_paths(header, &[], None) else {
            return Vec::new();
        };
        if incoming.is_empty() || iterations.is_empty() {
            return Vec::new();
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
        let properties: Vec<_> = bounds.iter().map(ScalarBound::property).collect();
        let goals: Vec<_> = properties.iter().collect();
        let entries = self.bound_checks(target, &incoming, &goals, None);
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
            return Vec::new();
        };
        let mut result = Vec::new();
        for ((i, entry), backedge) in candidates.into_iter().zip(backedges) {
            for (phase, evidence) in [
                ("inferred first entry", entry),
                ("inferred backedge", backedge),
            ] {
                for (path, check) in evidence.0 {
                    self.record(target, phase, path, &properties[i], check);
                }
            }
            result.push(bounds[i].clone());
        }
        result
    }
}
