//! Induction across sequential and nested loops over private scalar locals.
//! Follow the actual exits of an arbitrary iteration. No heap effects or
//! loop exits are exported from this scalar projection.

use super::super::slice_bounds::loop_scalar_writes;
use super::{
    FxHashMap, FxHashSet, LoopAnnotationKind, LoopAnnotations, LoopContractStep, LoopProofStatus,
    LoopProofStatuses, LoopProofTarget, LoopRegion, LoopStepEffect, LoopVerifier, PathGraph,
    ProofGoal, RelevantItem, TargetTimeBudget, WHOLE_CFG_PATH_DEPTH_LIMIT, check_contract_state,
    numeric_fact, scalar,
};
use crate::compat::MirTerminatorExt as _;
use crate::proof::replay::CachedGoal;
use crate::vm::{VmExecutor, outcome::ExecutionStatus, session::CleanupPolicy};
use rustc_middle::mir::{BasicBlock, START_BLOCK};

impl<'tcx> LoopVerifier<'_, 'tcx> {
    pub(super) fn prove_nested_scalars(
        &mut self,
        annotations: &LoopAnnotations<'tcx>,
    ) -> Option<LoopProofStatuses> {
        if annotations.len() < 2 {
            return None;
        }
        let graph = self.graph;
        let proof = induct(
            graph,
            annotations,
            self.path_limit,
            self.cache.budget,
            |step, items| {
                let states = self.cache.states_for(ProofGoal {
                    items: items.to_vec(),
                    entry_facts: self.entry_facts.clone(),
                });
                holds(graph, step, states)
            },
        )?;
        for (block, repeated, path) in &proof.checked {
            let step = &proof.steps[block];
            for fact in step.facts() {
                self.record(
                    &step.target,
                    if *repeated { "backedge" } else { "first entry" },
                    format!("scalar induction {path:?}"),
                    fact,
                    super::CheckResult::ProvedByRule,
                );
            }
        }
        Some(proof.statuses())
    }
}

/// Use the same induction as standalone verification, starting in the
/// callee frame of each feasible caller state. Only numeric invariants
/// are exported. This proof cannot remove any memory operations.
pub(in crate::verify) fn prove_in_context<'tcx>(
    graph: &PathGraph<'tcx>,
    annotations: &LoopAnnotations<'tcx>,
    incoming: &[VmExecutor<'tcx>],
    limit: usize,
    budget: TargetTimeBudget,
) -> Option<LoopProofStatuses> {
    if incoming.is_empty() {
        return None;
    }
    let proof = induct(graph, annotations, limit, budget, |step, items| {
        let outcome = VmExecutor::execute_items_with_budget(
            incoming.to_vec(),
            items,
            CleanupPolicy::NormalOnly,
            Some(budget),
        );
        !budget.expired() && holds(graph, step, &CachedGoal::new(outcome.into()))
    })?;
    Some(proof.statuses())
}

fn holds<'tcx>(
    graph: &PathGraph<'tcx>,
    step: &LoopContractStep<'tcx>,
    states: &CachedGoal<'tcx>,
) -> bool {
    states.iter().all(|(state, cache)| {
        state.execution_status() == ExecutionStatus::Complete
            && state.current_def_id() == graph.def_id()
            && step.facts().iter().all(|fact| {
                check_contract_state(Some(graph), state, cache, fact, true, true).is_proved()
            })
    })
}

struct Induction<'tcx> {
    steps: FxHashMap<BasicBlock, LoopContractStep<'tcx>>,
    checked: Vec<(BasicBlock, bool, Vec<BasicBlock>)>,
}

impl Induction<'_> {
    fn statuses(self) -> LoopProofStatuses {
        self.steps
            .into_keys()
            .map(|header| {
                (
                    header,
                    LoopProofStatus {
                        invariant: true,
                        ..LoopProofStatus::default()
                    },
                )
            })
            .collect()
    }
}

fn induct<'tcx>(
    graph: &PathGraph<'tcx>,
    annotations: &LoopAnnotations<'tcx>,
    path_limit: usize,
    budget: TargetTimeBudget,
    mut check: impl FnMut(&LoopContractStep<'tcx>, &[RelevantItem<'tcx>]) -> bool,
) -> Option<Induction<'tcx>> {
    let body = graph.cfg.body();
    let dominators = body.basic_blocks.dominators();
    let (steps, relevant) = induction_steps(graph, annotations)?;
    let mut pending = vec![(START_BLOCK, Vec::new(), Vec::new())];
    let mut checked = Vec::new();
    let mut closed = FxHashSet::default();
    let mut visits = 0usize;
    while let Some((block, mut path, mut items)) = pending.pop() {
        if budget.expired() || path.len() >= WHOLE_CFG_PATH_DEPTH_LIMIT {
            return None;
        }
        let repeated = path.contains(&block);
        // Only close natural backedges. An irreducible cycle could
        // have writes outside the region generalized at this head.
        if repeated && !dominators.dominates(block, *path.last()?) {
            return None;
        }
        path.push(block);
        if let Some(step) = steps.get(&block) {
            visits += 1;
            if visits > path_limit {
                return None;
            }
            // Check the incoming state BEFORE introducing this head's
            // hypotheses. A failed branch invalidates the whole proof.
            if !check(step, &items) {
                return None;
            }
            checked.push((block, repeated, path.clone()));
            if repeated {
                closed.insert(block);
                continue;
            }
            items.push(RelevantItem::LoopContract(step.clone()));
        } else if repeated {
            return None;
        }
        for next in body.basic_blocks[block].rapx_terminator().successors() {
            if !relevant.contains(&next) {
                continue;
            }
            let mut branch = items.clone();
            branch.extend(scalar::items(
                graph,
                &[block.as_usize(), next.as_usize()],
                None,
            )?);
            pending.push((next, path.clone(), branch));
        }
    }
    if closed.len() != steps.len() || budget.expired() {
        return None;
    }
    Some(Induction { steps, checked })
}

/// Use the same natural-loop write sets for numeric and memory induction.
pub(super) fn induction_steps<'tcx>(
    graph: &PathGraph<'tcx>,
    annotations: &LoopAnnotations<'tcx>,
) -> Option<(
    FxHashMap<BasicBlock, LoopContractStep<'tcx>>,
    FxHashSet<BasicBlock>,
)> {
    let body = graph.cfg.body();
    let preds = body.basic_blocks.predecessors();
    let dominators = body.basic_blocks.dominators();
    let mut steps = FxHashMap::default();
    let mut relevant = FxHashSet::default();
    for (&header, clauses) in annotations {
        if clauses
            .iter()
            .any(|c| c.site.name != LoopAnnotationKind::Invariant)
        {
            return None;
        }
        let facts: Vec<_> = clauses
            .iter()
            .flat_map(|c| c.properties.iter().cloned())
            .collect();
        if facts.is_empty() || !facts.iter().all(|f| numeric_fact(graph, f)) {
            return None;
        }
        // Collect every path that can return to this head without
        // crossing it. A nested SCC need not be a maximal SCC.
        let mut work: Vec<_> = preds[header]
            .iter()
            .copied()
            .filter(|&b| dominators.dominates(header, b))
            .collect();
        if work.is_empty() {
            return None;
        }
        let mut blocks = FxHashSet::default();
        blocks.insert(header.as_usize());
        while let Some(b) = work.pop() {
            if !dominators.dominates(header, b) {
                return None;
            }
            if blocks.insert(b.as_usize()) {
                work.extend(preds[b].iter().copied());
            }
        }
        let region = LoopRegion {
            blocks,
            header: header.as_usize(),
        };
        let havoc = loop_scalar_writes(graph, &region)?;
        steps.insert(
            header,
            LoopContractStep {
                target: LoopProofTarget {
                    def_id: graph.def_id(),
                    header,
                },
                frame_entry: 0,
                kind: LoopAnnotationKind::Invariant,
                proved: false,
                effect: LoopStepEffect::Facts {
                    havoc,
                    buffers: Vec::new(),
                    facts,
                    range_start: None,
                    valued_exits: Vec::new(),
                },
            },
        );
        work.push(header);
        while let Some(b) = work.pop() {
            if relevant.insert(b) {
                work.extend(preds[b].iter().copied());
            }
        }
    }

    Some((steps, relevant))
}
