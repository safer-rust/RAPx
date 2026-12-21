//! Prove invariants by concrete replay or by induction over slice cursors.

use rustc_middle::mir::{BasicBlock, START_BLOCK, TerminatorKind};
use z3::{SatResult, Solver};

#[cfg(not(rapx_ty_kind_ref))]
use crate::compat::TyKindRef as _;
use crate::compat::{FxHashMap, FxHashSet, MirTerminatorExt as _};
use crate::contract::{
    ContractExpr, Property, PropertyArg, PropertyKind,
    loop_annotations::{LoopAnnotationKind, LoopAnnotations},
};
use crate::proof::{cache::PropertyCache, replay::ProofGoal};
use crate::util::mir_utils::eval_array_len;
use crate::vm::{
    CursorStorage, VmExecutor, outcome::ExecutionStatus, session::CleanupPolicy, state::VmValue,
};

use super::{
    CheckResult, LoopProofStatus, LoopProofStatuses, LoopProofTarget, LoopVerifier,
    check_contract_state, index_fact, init_buffer, loop_proof_predicate,
};

use super::super::{CursorExits, cursor_exit_candidates};

struct ExitProof<'tcx> {
    candidates: Vec<Property<'tcx>>,
    summary: CursorExits,
}

impl<'tcx> LoopVerifier<'_, 'tcx> {
    /// Replay entries and backedges, lifting each supported symbolic cursor at its entry.
    pub(super) fn prove_reachable_loop_invariants(
        &mut self,
        annotations: &LoopAnnotations<'tcx>,
        export_cursor_exits: bool,
    ) -> Option<LoopProofStatuses> {
        self.prove_reachable_invariants(annotations, true, export_cursor_exits)
            .or_else(|| self.prove_reachable_invariants(annotations, false, false))
    }

    fn prove_reachable_invariants(
        &mut self,
        annotations: &LoopAnnotations<'tcx>,
        inductive: bool,
        export_cursor_exits: bool,
    ) -> Option<LoopProofStatuses> {
        let body = self.graph.cfg.body();
        let mut obligations = FxHashMap::default();
        let mut relevant = FxHashSet::default();
        let mut arrays = FxHashSet::default();
        let mut has_index_fact = false;
        for (&header, clauses) in annotations {
            let mut facts = Vec::new();
            for clause in clauses {
                if clause.name != LoopAnnotationKind::Invariant {
                    return None;
                }
                for fact in &clause.properties {
                    if index_fact(fact) {
                        has_index_fact = true;
                        let PropertyArg::Expr(ContractExpr::Place(array)) = fact.args().first()?
                        else {
                            return None;
                        };
                        let local = array.base.to_local();
                        let ty = body.local_decls[local].ty.peel_refs();
                        let rustc_middle::ty::TyKind::Array(_, length) = ty.kind_ref() else {
                            return None;
                        };
                        if let Some(length) = eval_array_len(self.graph.tcx(), length) {
                            if length <= self.path_limit as u64 {
                                arrays.insert(local);
                            } else if !inductive {
                                return None;
                            }
                        } else if !inductive {
                            return None;
                        }
                    } else if fact.kind() != Some(PropertyKind::ValidNum)
                        && init_buffer(fact, body).is_none()
                    {
                        return None;
                    }
                    facts.push(fact);
                }
            }
            obligations.insert(header, facts);
            let mut pending = vec![header];
            let predecessors = body.basic_blocks.predecessors();
            while let Some(block) = pending.pop() {
                if relevant.insert(block) {
                    pending.extend(predecessors[block].iter().copied());
                }
            }
        }
        let cursors = if inductive {
            self.slice_cursor_loops(obligations.keys().copied())?
        } else if has_index_fact {
            FxHashMap::default()
        } else {
            return None;
        };
        let mut exit_proofs = FxHashMap::default();
        for (&header, cursor) in cursors.iter().filter(|_| export_cursor_exits) {
            // Only collapse outer loops. Their exact replay already visits each
            // possible nested exit with the enclosing loop's abstract state.
            if cursors
                .iter()
                .any(|(&outer, entry)| outer != header && entry.blocks.contains(&header.as_usize()))
            {
                continue;
            }
            let candidates = cursor_exit_candidates(&annotations[&header]);
            if !candidates.is_empty()
                && let Some(havoc) = cursor.exit_havoc(body)
            {
                exit_proofs.insert(
                    header,
                    ExitProof {
                        candidates,
                        summary: CursorExits {
                            havoc,
                            facts: FxHashMap::default(),
                        },
                    },
                );
            }
        }
        let initial = self.cache.states_for(ProofGoal {
            items: Vec::new(),
            entry_facts: self.entry_facts.clone(),
        });
        let mut pending = Vec::new();
        for (state, _) in initial.iter() {
            let mut state = state.clone();
            for fact in &self.entry_init {
                if !state.assume_loop_initialized_prefix(fact) {
                    return None;
                }
            }
            for &local in &arrays {
                if (1..=body.arg_count).contains(&local.as_usize()) {
                    state.materialize_index_array_parameter(local);
                }
            }
            pending.push((
                START_BLOCK,
                state,
                Vec::<(BasicBlock, CursorStorage)>::new(),
                false,
            ));
        }
        if pending.is_empty() {
            return None;
        }

        let mut counts = FxHashMap::<BasicBlock, usize>::default();
        while let Some((block, mut state, mut active, mut generalized)) = pending.pop() {
            if self.cache.budget.expired() || state.execution_status() != ExecutionStatus::Complete
            {
                return None;
            }
            let solver = Solver::new();
            state.assert_path_constraints(&solver);
            match crate::vm::solver::check(&solver) {
                SatResult::Unsat => continue,
                SatResult::Unknown => return None,
                SatResult::Sat => {}
            }
            drop(solver);
            let count = counts.entry(block).or_default();
            *count += 1;
            if *count > self.path_limit {
                return None;
            }
            if let Some(facts) = obligations.get(&block) {
                let cache = PropertyCache::default();
                cache.reachability.set(Some(SatResult::Sat));
                for fact in facts {
                    let result =
                        check_contract_state(None, &state, &cache, fact, generalized, false);
                    if result == CheckResult::Failed && !generalized && !self.cache.budget.expired()
                    {
                        let target = LoopProofTarget {
                            def_id: self.graph.def_id(),
                            header: block,
                        };
                        self.record(
                            &target,
                            "reachable states",
                            "reachable loop header".into(),
                            fact,
                            result,
                        );
                        let mut statuses = LoopProofStatuses::default();
                        statuses.insert(
                            block,
                            LoopProofStatus {
                                refuted: true,
                                ..LoopProofStatus::default()
                            },
                        );
                        return Some(statuses);
                    }
                    if !result.is_proved() {
                        if inductive {
                            log::debug!(
                                "cursor predicate {:?} failed at {block:?}: {result:?}",
                                fact.kind()
                            );
                        }
                        return None;
                    }
                }
            }

            if let Some(entry) = cursors.get(&block) {
                if let Some((_, storage)) = active.iter().find(|(header, _)| *header == block) {
                    if !state.preserves_slice_cursor(&entry.cursor, storage) {
                        log::debug!("cursor shape was not preserved at {block:?}");
                        return None;
                    }
                    continue;
                }
                for &local in &entry.locals {
                    let ty = body.local_decls[local].ty;
                    let term = state.fresh_integer_input("loop_local", ty);
                    state.write_local_path(local, Vec::new(), VmValue::new(term, ty));
                }
                let Some(storage) = state.generalize_slice_cursor(&entry.cursor) else {
                    log::debug!("cannot generalize cursor at {block:?}");
                    return None;
                };
                let (initialized, predicates) = obligations
                    .get(&block)?
                    .iter()
                    .partition::<Vec<_>, _>(|fact| fact.kind() == Some(PropertyKind::Init));
                for fact in predicates {
                    let condition = loop_proof_predicate(None, &state, fact)?;
                    state.push_path_constraint(condition);
                }
                for fact in initialized {
                    if !state.assume_loop_initialized_prefix(fact) {
                        return None;
                    }
                }
                active.push((block, storage));
                generalized = true;
            }

            let term = body.basic_blocks[block].rapx_terminator();
            for next in term.successors() {
                let export = active.iter().find_map(|(header, _)| {
                    (!cursors[header].blocks.contains(&next.as_usize())
                        && exit_proofs.contains_key(header))
                    .then_some(*header)
                });
                let replay = relevant.contains(&next);
                if !replay && export.is_none() {
                    continue;
                }
                let Some(items) = self.entry_items(&[block.as_usize(), next.as_usize()]) else {
                    if replay {
                        return None;
                    }
                    exit_proofs.remove(&export?);
                    continue;
                };
                let states = VmExecutor::execute_items_with_budget(
                    vec![state.clone()],
                    &items,
                    CleanupPolicy::NormalOnly,
                    Some(self.cache.budget),
                )
                .into_states();
                // Empty outcomes establish coverage only when the selected
                // switch outcome was pruned by a known discriminant.
                if states.is_empty() && !matches!(term.kind, TerminatorKind::SwitchInt { .. }) {
                    if replay {
                        return None;
                    }
                    exit_proofs.remove(&export?);
                    continue;
                }
                if let Some(header) = export
                    && !states.is_empty()
                {
                    let proof = exit_proofs.get_mut(&header)?;
                    let facts = proof
                        .summary
                        .facts
                        .entry(next.as_usize())
                        .or_insert_with(|| (0..proof.candidates.len()).collect());
                    for state in &states {
                        let cache = PropertyCache::default();
                        facts.retain(|&index| {
                            state.execution_status() == ExecutionStatus::Complete
                                && check_contract_state(
                                    None,
                                    state,
                                    &cache,
                                    &proof.candidates[index],
                                    true,
                                    false,
                                )
                                .is_proved()
                        });
                    }
                }
                if replay {
                    let mut parent = active.clone();
                    parent.retain(|(header, _)| cursors[header].blocks.contains(&next.as_usize()));
                    pending.extend(
                        states
                            .into_iter()
                            .map(|state| (next, state, parent.clone(), generalized)),
                    );
                }
            }
        }
        if self.cache.budget.expired() {
            return None;
        }

        for (&header, proof) in &mut exit_proofs {
            let cursor = &cursors[&header];
            for &block in &cursor.blocks {
                for &next in &self.graph.cfg_block(block).next {
                    if !cursor.blocks.contains(&next) {
                        proof.summary.facts.entry(next).or_default();
                    }
                }
            }
        }
        let mut statuses = LoopProofStatuses::default();
        let mut headers: Vec<_> = obligations.into_iter().collect();
        headers.sort_by_key(|(header, _)| *header);
        for (header, facts) in headers {
            let target = LoopProofTarget {
                def_id: self.graph.def_id(),
                header,
            };
            for fact in facts {
                self.record(
                    &target,
                    if inductive {
                        "induction"
                    } else {
                        "reachable states"
                    },
                    if inductive {
                        "symbolic iterator induction"
                    } else {
                        "complete concrete replay"
                    }
                    .into(),
                    fact,
                    CheckResult::ProvedByRule,
                );
            }
            statuses.insert(
                header,
                LoopProofStatus {
                    invariant: true,
                    cursor_exits: exit_proofs
                        .remove(&header)
                        .filter(|proof| proof.summary.facts.values().any(|facts| !facts.is_empty()))
                        .map(|proof| proof.summary),
                    ..LoopProofStatus::default()
                },
            );
        }
        Some(statuses)
    }
}
