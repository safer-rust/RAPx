//! Prove numeric facts at a specific call entry, independently of the
//! bounded paths used for checkpoint replay.

use super::{DefId, PathComposer, PathGraph};
use crate::analysis::dataflow::mir_effects::call_preserves_storage_on_return;
use crate::{
    compat::MirTerminatorExt as _,
    limit::{TargetTimeBudget, WHOLE_CFG_PATH_DEPTH_LIMIT},
    proof::replay::ProofGoal,
    verify::replay::VmCache,
    vm::{RelevantItem, VmExecutor, outcome::ExecutionStatus},
};
use rustc_middle::mir::{BasicBlock, START_BLOCK, TerminatorKind};

impl<'tcx> PathComposer<'_, 'tcx> {
    // Give each direct instance its own proof before bounded path expansion
    // can exhaust the budget on one branch. Plans are consumed only at the
    // corresponding entry, never as evidence that the caller covered it.
    pub(super) fn plan_other_entries(&mut self, entry: usize, id: DefId, budget: TargetTimeBudget) {
        let index = self.call_index;
        let mut others: Vec<_> = index
            .bindings
            .keys()
            .copied()
            .filter(|&e| {
                e != entry && index.blocks()[e].0 == id && !self.cache.contains_key(&(e, true))
            })
            .collect();
        others.sort_unstable();
        for other in others {
            if budget.expired() {
                break;
            }
            let mut graph = PathGraph::new_with_body(index.tcx(), id, index.body(other));
            graph.find_scc();
            if let Some(plan) = self.prove_callee_exits(other, &graph, true) {
                self.pending_plans.insert(other, plan);
            }
        }
    }

    /// Retain the actual argument bindings and path conditions, including
    /// relations between arguments. Do not join disjoint incoming states.
    /// An empty vector certifies that every prefix was refuted. None
    /// means incomplete coverage and must retain bounded expansion.
    pub(super) fn incoming_states(
        &self,
        entry: usize,
        budget: TargetTimeBudget,
    ) -> Option<Vec<VmExecutor<'tcx>>> {
        let index = self.call_index;
        let tcx = index.tcx();
        let prefixes = self.call_prefixes(entry, budget)?;
        let root = index.blocks()[0].0;
        let root_body = index
            .has_body_override(0)
            .then(|| &*tcx.arena.alloc(index.body(0).clone()));
        let mut vm = VmCache::new(tcx, root, root_body, budget);
        let mut incoming = Vec::new();
        for items in prefixes {
            if budget.expired() {
                return None;
            }
            let states = vm.states_for(ProofGoal {
                items,
                entry_facts: vec![],
            });
            // Normal-only replay prunes impossible SwitchInt successors
            // and diverging calls. An expired budget can also yield no
            // states, so it must never certify an unreachable entry.
            if budget.expired() {
                return None;
            }
            for (state, _) in states.iter() {
                if state.execution_status() != ExecutionStatus::Complete
                    || state.current_def_id() != index.blocks()[entry].0
                {
                    return None;
                }
                let solver = z3::Solver::new();
                state.assert_path_constraints(&solver);
                match crate::solver::check(&solver) {
                    z3::SatResult::Sat => {
                        if incoming.len() >= self.limit {
                            return None;
                        }
                        incoming.push(state.clone());
                    }
                    z3::SatResult::Unsat => continue,
                    z3::SatResult::Unknown => return None,
                }
            }
        }
        (!budget.expired()).then_some(incoming)
    }

    // Enumerate raw MIR predecessors up to the root. Never learn a bound
    // from only a sampled, truncated or cyclic subset of caller paths.
    fn call_prefixes(
        &self,
        entry: usize,
        budget: TargetTimeBudget,
    ) -> Option<Vec<Vec<RelevantItem<'tcx>>>> {
        let index = self.call_index;
        let mut chain = Vec::new();
        let mut frame = entry;
        while frame != 0 {
            let call = index.bindings.get(&frame)?.call_block;
            let parent = call - index.blocks()[call].1;
            if parent >= frame {
                return None;
            }
            chain.push((parent, call, frame));
            frame = parent;
        }
        let mut prefixes = vec![Vec::new()];
        for (parent, call, child) in chain.into_iter().rev() {
            let caller = index.blocks()[parent].0;
            let callee = index.blocks()[child].0;
            let mir = index.body(parent);
            let site = BasicBlock::from_usize(call - parent);
            let TerminatorKind::Call { func, args, .. } =
                &mir.basic_blocks[site].rapx_terminator().kind
            else {
                return None;
            };
            if func.const_fn_def()?.0 != callee
                || args.len() != index.body(child).arg_count
                || args
                    .iter()
                    .any(|a| a.node.place().is_some_and(|p| p.as_local().is_none()))
            {
                return None;
            }
            let preds = mir.basic_blocks.predecessors();
            let mut pending = vec![vec![site]];
            let mut next = Vec::new();
            while let Some(mut path) = pending.pop() {
                if budget.expired() || path.len() > WHOLE_CFG_PATH_DEPTH_LIMIT {
                    return None;
                }
                let &block = path.last()?;
                if block != START_BLOCK {
                    for &pred in &preds[block] {
                        if path.contains(&pred) {
                            return None;
                        }
                        let mut branch = path.clone();
                        branch.push(pred);
                        pending.push(branch);
                    }
                    continue;
                }
                if !preds[block].is_empty() {
                    return None;
                }
                path.reverse();
                let mut segment = Vec::new();
                for (i, &block) in path.iter().enumerate() {
                    let data = &mir.basic_blocks[block];
                    if data.is_cleanup {
                        return None;
                    }
                    let global_block = Some(parent + block.as_usize());
                    segment.extend((0..data.statements.len()).map(|stmt_index| {
                        RelevantItem::Statement {
                            def_id: caller,
                            block,
                            global_block,
                            stmt_index,
                        }
                    }));
                    if let Some(&succ) = path.get(i + 1) {
                        match &data.rapx_terminator().kind {
                            TerminatorKind::Goto { .. } | TerminatorKind::SwitchInt { .. } => {}
                            TerminatorKind::Call {
                                target: Some(t),
                                func,
                                ..
                            } if *t == succ
                                && call_preserves_storage_on_return(index.tcx(), caller, func) => {}
                            TerminatorKind::Assert { target: t, .. } if *t == succ => {}
                            _ => return None,
                        }
                        segment.push(RelevantItem::Terminator {
                            def_id: caller,
                            block,
                            global_block,
                            switch_succ: Some(succ),
                        });
                    }
                }
                segment.push(RelevantItem::CalleeEntry {
                    callee,
                    body: self.entry_bodies.get(&child).copied(),
                    args: index.bindings[&child].args.clone(),
                });
                for prefix in &prefixes {
                    if next.len() >= self.limit {
                        return None;
                    }
                    let mut full = prefix.clone();
                    full.extend(segment.clone());
                    next.push(full);
                }
            }
            if next.is_empty() {
                return None;
            }
            prefixes = next;
        }
        Some(prefixes)
    }
}
