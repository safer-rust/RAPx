//! Auxiliary loop hypotheses. Only facts proved on all incoming paths and
//! backedges under the final set of hypotheses may escape this module.

use super::*;
use crate::analysis::dataflow::loop_sensitivity::{ScalarBound, header_bounds};

pub(super) const ENTRY: &str = "first entry";
pub(super) const BACKEDGE: &str = "backedge";

impl<'tcx> LoopVerifier<'_, 'tcx> {
    /// Speculative checks are kept out of the user's proof obligations.
    /// If one hypothesis is dropped, recheck even the surviving facts:
    /// their previous proofs could have depended on that hypothesis.
    pub(super) fn prove_candidates(
        &mut self,
        mut facts: Vec<Property<'tcx>>,
        mut check: impl FnMut(&mut Self, &[Property<'tcx>]),
    ) -> Vec<Property<'tcx>> {
        while !facts.is_empty() && !self.cache.budget.expired() {
            let first = self.results.len();
            check(self, &facts);
            let mut checks = self.results.split_off(first);
            if self.cache.budget.expired() {
                break;
            }
            let previous = facts.len();
            facts.retain(|fact| {
                let mut entry = false;
                let mut backedge = false;
                for row in checks.iter().filter(|row| row.property == *fact) {
                    if !row.result.is_proved() {
                        return false;
                    }
                    match row.phase {
                        ENTRY => entry = true,
                        BACKEDGE => backedge = true,
                        _ => return false,
                    }
                }
                entry && backedge
            });
            if previous == facts.len() {
                for row in &mut checks {
                    row.phase = match row.phase {
                        ENTRY => "inferred first entry",
                        BACKEDGE => "inferred backedge",
                        _ => return Vec::new(),
                    };
                }
                self.results.extend(checks);
                return facts;
            }
        }
        Vec::new()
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
        let prefixes = [LoopProofPath::default()];
        let havoc: Vec<_> = self
            .graph
            .cfg
            .body()
            .local_decls
            .iter_enumerated()
            .filter_map(|(local, decl)| scalar_value(decl.ty).then_some(local))
            .collect();
        let candidates = bounds.iter().map(|bound| bound.property()).collect();
        let proved = self.prove_candidates(candidates, |verifier, facts| {
            let goals: Vec<_> = facts.iter().collect();
            let start = verifier.results.len();
            verifier.check_paths(
                target,
                ENTRY,
                Some(&incoming),
                &goals,
                None,
                &[],
                Some(&prefixes),
                true,
            );
            let established = facts.iter().filter(|fact| {
                verifier.results[start..]
                    .iter()
                    .filter(|row| row.property == **fact)
                    .all(|row| row.result.is_proved())
            });
            let head = LoopContractStep {
                target: target.clone(),
                frame_entry: 0,
                kind: LoopAnnotationKind::Invariant,
                proved: false,
                effect: LoopStepEffect::Facts {
                    havoc: havoc.clone(),
                    buffers: Vec::new(),
                    facts: declared.iter().chain(established).cloned().collect(),
                    range_start: None,
                    valued_exits: Vec::new(),
                },
            };
            verifier.check_paths(
                target,
                BACKEDGE,
                Some(&iterations),
                &goals,
                Some(&head),
                &[],
                Some(&prefixes),
                true,
            );
        });
        bounds.retain(|bound| proved.contains(&bound.property()));
        bounds
    }
}
