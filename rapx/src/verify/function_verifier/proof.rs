//! Proof checking methods for [`FunctionVerifier`].
//!
//! Slice paths, replay retained MIR through the symbolic VM, and check properties.

use crate::compat::MirTerminatorExt as _;

use rustc_hir::def_id::DefId;
use rustc_middle::{
    mir::{BasicBlock, Local, Operand, Rvalue, StatementKind, TerminatorKind},
    ty::TyCtxt,
};

use crate::analysis::dataflow::call_read;
use crate::analysis::path::{
    PathTree,
    graph::{PathEnumerator, PathGraph},
};
use crate::analysis::recursive::traversal::{self, links};
use crate::contract::{self, AndProperty, AtomProperty, OrProperty, Property, PropertyKind};
use crate::def_ids;
use crate::proof::alias::slice::{self, SliceUse, SliceWriteOverlap};
use crate::proof::{
    checker::PropertyChecker,
    replay::{CachedGoal, ProofGoal},
};
use crate::util::mir_utils;
use crate::verify::{
    checkpoint::{Checkpoint, CheckpointKind, CheckpointLocation},
    conditional_ensures,
    replay::VmCache,
    report::{CheckResult, UnknownReason},
    slicer::{RelevantItem, SlicedPath},
};

use super::FunctionVerifier;
use crate::vm::{VmExecutor, query_context::QueryContext, session::CleanupPolicy};

fn query_binding<'a, 'tcx>(
    tcx: TyCtxt<'tcx>,
    property: &'a Property<'tcx>,
) -> Option<(DefId, Vec<&'a contract::ContractPlace>)> {
    let args = safety_tags::spec::ValidNumArgs::from_property(property)?;
    let [condition] = args.condition else {
        return None;
    };
    let contract::ContractExpr::MethodCall {
        method,
        receiver,
        args,
    } = &condition.lhs
    else {
        return None;
    };
    if condition.op != contract::RelOp::Eq
        || !matches!(condition.rhs, contract::ContractExpr::Const(1))
        || !crate::vm::inline::pointer_query(tcx, *method)
    {
        return None;
    }
    let places = std::iter::once(receiver.as_ref())
        .chain(args)
        .map(|arg| match arg {
            contract::ContractExpr::Place(place) if place.base == contract::PlaceBase::Local(1) => {
                Some(place)
            }
            _ => None,
        })
        .collect::<Option<Vec<_>>>()?;
    Some((*method, places))
}

/// Map the predicate's MIR endpoints to the caller's fields in argument order.
fn bound_links(
    tcx: TyCtxt<'_>,
    method: DefId,
    places: &[&contract::ContractPlace],
) -> Option<links::Links<usize>> {
    let shape = links::infer(tcx, method)?;
    let [head, tail] = shape.ends.map(|p| {
        if let [receiver] = places
            && receiver.projections.is_empty()
        {
            return links::field(p);
        }
        let arg = p.as_local()?.as_usize().checked_sub(1)?;
        match places.get(arg)?.projections.as_slice() {
            [contract::ContractProjection::Field { index }] => Some(*index),
            _ => None,
        }
    });
    Some(links::Links {
        ends: [head?, tail?],
        edges: shape.edges,
    })
}

/// This rule is only used for an identical fact established at entry.
pub(super) fn preserves_pointer_query<'tcx>(
    tcx: TyCtxt<'tcx>,
    target: DefId,
    property: &Property<'tcx>,
    entry: &[Property<'tcx>],
    budget: crate::limit::TargetTimeBudget,
) -> bool {
    let Some((method, places)) = query_binding(tcx, property) else {
        return false;
    };
    if crate::analysis::dataflow::mir_effects::reads_receiver_without_writing(tcx, target) {
        return true;
    }
    if let Some(shape) = bound_links(tcx, method, &places) {
        return crate::proof::loops::preserves_links(tcx, target, shape, budget);
    }
    let [place] = places.as_slice() else {
        return false;
    };
    match place.projections.as_slice() {
        [contract::ContractProjection::Field { index }] => traversal::infer(tcx, method)
            .is_some_and(|summary| {
                crate::proof::loops::preserves_traversal(tcx, target, *index, summary, budget)
                    || (summary.on_null
                        && !summary.on_repeat
                        && entry.iter().any(|fact| {
                            let Some((id, receiver)) = query_binding(tcx, fact) else {
                                return false;
                            };
                            bound_links(tcx, id, &receiver).is_some_and(|shape| {
                                shape.ends[0] == *index
                                    && shape.edges[1] == summary.field
                                    && crate::proof::loops::preserves_links(
                                        tcx, target, shape, budget,
                                    )
                            })
                        }))
            }),
        _ => false,
    }
}

/// First observed use of a local after a manual drop.
enum LocalAccess {
    None,
    Read,
    Reinitialized,
}

impl<'target, 'tcx> FunctionVerifier<'target, 'tcx> {
    /// Check a checkpoint's properties in path order.
    pub(super) fn check_checkpoint_properties(
        &self,
        cache: &mut VmCache<'tcx>,
        checkpoint: &Checkpoint<'tcx>,
        properties: &[Property<'tcx>],
        induction_header: Option<BasicBlock>,
    ) -> Vec<(String, usize, CheckResult)> {
        let conjuncts = Self::collect_conjuncts(properties);
        let path_results =
            self.check_flattened_conjuncts(cache, checkpoint, &conjuncts, induction_header);
        let mut results = Vec::new();
        for mut conjunct_results in path_results {
            let mut next_conjunct = 0;
            for (property_index, property) in properties.iter().enumerate() {
                if let Some((result, path_desc)) = Self::combine_conjuncts_on_path(
                    property,
                    &mut conjunct_results,
                    &mut next_conjunct,
                ) {
                    results.push((path_desc, property_index, result));
                }
            }
        }
        results
    }

    /// Flatten conjunctions so each child can use the shared path replay.
    fn collect_conjuncts<'a>(properties: &'a [Property<'tcx>]) -> Vec<&'a Property<'tcx>> {
        /// Append non-conjunction leaves in source order.
        fn append<'a, 'tcx>(property: &'a Property<'tcx>, conjuncts: &mut Vec<&'a Property<'tcx>>) {
            if let Property::And(and) = property {
                for child in &and.conjuncts {
                    append(child, conjuncts);
                }
            } else {
                conjuncts.push(property);
            }
        }

        let mut conjuncts = Vec::new();
        for property in properties {
            append(property, &mut conjuncts);
        }
        conjuncts
    }

    /// Rebuild one property's result from its flattened conjuncts on a path.
    fn combine_conjuncts_on_path(
        property: &Property<'tcx>,
        conjunct_results: &mut [Option<(CheckResult, String)>],
        next_conjunct: &mut usize,
    ) -> Option<(CheckResult, String)> {
        if let Property::And(and) = property {
            let children: Vec<_> = and
                .conjuncts
                .iter()
                .map(|child| {
                    Self::combine_conjuncts_on_path(child, conjunct_results, next_conjunct)
                })
                .collect();
            let description = children
                .iter()
                .find_map(|child| child.as_ref().map(|(_, path)| path.clone()))?;
            if children.iter().any(Option::is_none) {
                // An unfinished conjunction can still have a completed counterexample.
                return children
                    .into_iter()
                    .flatten()
                    .find(|(result, _)| *result == CheckResult::Failed);
            }
            let result = children
                .into_iter()
                .map(|child| child.expect("each path checks every conjunct"))
                .fold(CheckResult::ProvedByRule, |acc, (result, _)| {
                    acc.and(result)
                });
            return Some((result, description));
        }
        let result = conjunct_results[*next_conjunct].take();
        *next_conjunct += 1;
        result
    }

    /// Replay one combined slice per path, then check its properties.
    fn check_flattened_conjuncts(
        &self,
        cache: &mut VmCache<'tcx>,
        checkpoint: &Checkpoint<'tcx>,
        properties: &[&Property<'tcx>],
        induction_header: Option<BasicBlock>,
    ) -> Vec<Vec<Option<(CheckResult, String)>>> {
        let manual_drop = def_ids::is_manually_drop_drop(self.tcx, checkpoint.callee);
        let drop_alias = manual_drop
            && properties
                .iter()
                .any(|property| property.kind() == Some(PropertyKind::Alias));
        let selected: Vec<_> = properties
            .iter()
            .enumerate()
            .filter(|(_, property)| !(manual_drop && property.kind() == Some(PropertyKind::Alias)))
            .collect();
        let mut results = Vec::new();
        if !selected.is_empty() || drop_alias {
            let tree = &self.path_tree;
            let selected_properties: Vec<_> =
                selected.iter().map(|(_, property)| **property).collect();
            let bound: Vec<_> = selected_properties
                .iter()
                .map(|property| Self::bind_property_to_checkpoint(property, checkpoint))
                .collect();
            let entry_facts: Vec<_> = self
                .target
                .caller_requires
                .iter()
                .filter(|property| property.kind() != Some(PropertyKind::Unknown))
                .cloned()
                .collect();
            let needs_post_deref = checkpoint.kind == CheckpointKind::RawPtrDeref
                && selected_properties
                    .iter()
                    .any(|property| property.kind() == Some(PropertyKind::Alias));
            let slice_properties = if selected_properties.is_empty() {
                properties.to_vec()
            } else {
                selected_properties
            };
            for goal in self
                .slicer
                .visit_path_tree_batch(tree, checkpoint, &slice_properties, cache.budget)
                .into_iter()
                .rev()
            {
                if cache.budget.expired() {
                    break;
                }
                let mut path_results = vec![None; properties.len()];
                let contract_steps: Vec<_> = goal
                    .items
                    .iter()
                    .filter_map(|item| {
                        if let RelevantItem::LoopContract(step) = item {
                            let evidence = if step.proved { "proved" } else { "assumed" };
                            let index = if step.range_start().is_some() {
                                "symbolic index, "
                            } else {
                                ""
                            };
                            Some(format!(
                                "{index}{evidence} {} at {:?}",
                                step.kind, step.target.header
                            ))
                        } else {
                            None
                        }
                    })
                    .collect();
                let abstract_path = !contract_steps.is_empty();
                let mut description = crate::verify::path::describe_caller_path(
                    tree,
                    goal.path.target.caller,
                    self.slicer.body_for(goal.path.target.caller),
                    &goal.path.blocks,
                    induction_header,
                );
                if abstract_path {
                    description.push_str(&format!(" ({})", contract_steps.join(", ")));
                }
                if drop_alias {
                    let result = self.check_drop_on_prefix(checkpoint, &goal.path.blocks);
                    for (index, property) in properties.iter().enumerate() {
                        if property.kind() == Some(PropertyKind::Alias) {
                            path_results[index] = Some((result.clone(), description.clone()));
                        }
                    }
                }
                if selected.is_empty() {
                    results.push(path_results);
                    continue;
                }
                let header = self.range_header(checkpoint, &goal.path);
                let prefix = goal.path.blocks.clone();
                let goal = self.prepare_goal(tree, goal, &entry_facts);
                if let Some(header) = header
                    && !cache
                        .loop_proofs
                        .get(&header)
                        .is_some_and(|proof| proof.refuted)
                    && !abstract_path
                    && !drop_alias
                    && let Some(checks) =
                        self.check_range_goal(cache, checkpoint, &goal, header, &bound)
                {
                    let proved = cache
                        .loop_proofs
                        .get(&header)
                        .is_some_and(|proof| proof.invariant);
                    cache.assumed_range_invariant |= !proved;
                    let evidence = if proved { "proved" } else { "assumed" };
                    let label = format!(
                        "{description} (symbolic index, {evidence} invariant at {header:?})"
                    );
                    for ((index, _), result) in selected.iter().zip(checks) {
                        path_results[*index] = Some((result, label.clone()));
                    }
                    results.push(path_results);
                    continue;
                }
                let deref_position = needs_post_deref
                    .then(|| {
                        goal.items.iter().rposition(|item| {
                            matches!(item, RelevantItem::Statement { def_id, block, stmt_index, .. }
                        if *def_id == checkpoint.caller && *block == checkpoint.block
                            && *stmt_index == checkpoint.stmt_index)
                        })
                    })
                    .flatten();
                // Conditional `ensures` are only needed when a property is left
                // unproved, and checking their premises is costly.
                let mut checked = self.check_goal_properties(
                    cache,
                    checkpoint,
                    &goal,
                    &prefix,
                    deref_position,
                    &selected,
                    &bound,
                    needs_post_deref,
                    false,
                );
                if !cache.budget.expired()
                    && checked.iter().any(|(_, result)| !result.is_proved())
                    && conditional_ensures::has_conditional_call(self.tcx, &goal.items)
                {
                    // A proof stands with more facts, but the solver may not
                    // find it again, so recheck only what is left.
                    let (unproved, unproved_bound): (Vec<_>, Vec<_>) = selected
                        .iter()
                        .zip(&bound)
                        .zip(&checked)
                        .filter(|(_, (_, result))| !result.is_proved())
                        .map(|((property, bound), _)| (*property, bound.clone()))
                        .unzip();
                    let rechecked = self.check_goal_properties(
                        cache,
                        checkpoint,
                        &goal,
                        &prefix,
                        deref_position,
                        &unproved,
                        &unproved_bound,
                        needs_post_deref,
                        true,
                    );
                    if !cache.budget.expired() {
                        checked.retain(|(_, result)| result.is_proved());
                        checked.extend(rechecked);
                    }
                }
                for (index, result) in checked {
                    let result = Self::loop_summary_result(result, abstract_path);
                    path_results[index] = Some((result, description.clone()));
                }
                results.push(path_results);
            }
        }
        results
    }

    /// Replay one goal and check the selected properties on it. A deref's
    /// `Alias` is checked after the deref; the rest are checked before it.
    /// `conditional` also adds the conditional `ensures` of calls whose
    /// premise is proved.
    #[allow(clippy::too_many_arguments)]
    fn check_goal_properties(
        &self,
        cache: &mut VmCache<'tcx>,
        checkpoint: &Checkpoint<'tcx>,
        goal: &ProofGoal<'tcx>,
        prefix: &[usize],
        deref_position: Option<usize>,
        selected: &[(usize, &&Property<'tcx>)],
        bound: &[Property<'tcx>],
        needs_post_deref: bool,
        conditional: bool,
    ) -> Vec<(usize, CheckResult)> {
        let budget = cache.budget;
        if budget.expired() {
            return Vec::new();
        }
        let slice_alias = if selected
            .iter()
            .any(|(_, property)| property.kind() == Some(PropertyKind::Alias))
        {
            self.check_slice_continuations(
                cache,
                checkpoint,
                prefix,
                &goal.entry_facts,
                conditional,
            )
        } else {
            CheckResult::ProvedByRule
        };
        let query = checkpoint.query_context(self.tcx);
        let split = deref_position.unwrap_or(goal.items.len());
        let pre_goal = ProofGoal {
            items: goal.items[..split].to_vec(),
            entry_facts: goal.entry_facts.clone(),
        };
        let tcx = self.tcx;
        let cached = if conditional {
            cache.conditional_states_for(pre_goal)
        } else {
            cache.states_for(pre_goal)
        };
        if budget.expired() {
            return Vec::new();
        }
        let post_states = deref_position.map(|_| {
            let states = cached.iter().map(|(state, _)| state.clone()).collect();
            let items = &goal.items[split..];
            let outcome = if conditional {
                conditional_ensures::execute_items(
                    tcx,
                    states,
                    items,
                    CleanupPolicy::NormalOnly,
                    budget,
                )
            } else {
                VmExecutor::execute_items_with_budget(
                    states,
                    items,
                    CleanupPolicy::NormalOnly,
                    Some(budget),
                )
            };
            CachedGoal::new(outcome.into())
        });
        if budget.expired() {
            return Vec::new();
        }
        selected
            .iter()
            .zip(bound)
            .map_while(|((index, property), bound_property)| {
                if budget.expired() {
                    return None;
                }
                let post_deref = needs_post_deref && property.kind() == Some(PropertyKind::Alias);
                if post_deref && post_states.is_none() {
                    return Some((*index, CheckResult::Unknown(UnknownReason::Unimplemented)));
                }
                let states = match &post_states {
                    Some(states) if post_deref => states,
                    _ => cached,
                };
                let result = Self::check_cached_states(states, &query, bound_property, budget)?;
                // A wrapper can inherit ptr::read's disjunction. A proved
                // element cycle returns every moved value exactly once.
                if matches!(result, CheckResult::Unknown(UnknownReason::Unimplemented))
                    && let (Some(&site), Some(callee)) = (prefix.last(), checkpoint.callee)
                    && bound_property.disjuncts().iter().any(|branch| {
                        let [contract::PropertyArg::Expr(contract::ContractExpr::Place(place))] =
                            branch.args() else { return false };
                        branch.kind() == Some(PropertyKind::Alias)
                            && place.projections.is_empty()
                            && matches!(place.base, contract::PlaceBase::Arg(arg)
                                if self.slicer.restores_argument(&self.path_tree, site, callee, arg))
                    })
                {
                    return Some((*index, CheckResult::ProvedByRule));
                }
                let result = if property.kind() == Some(PropertyKind::Alias) {
                    result.and(slice_alias.clone())
                } else {
                    result
                };
                Some((*index, result))
            })
            .collect()
    }

    /// Validate slice write candidates on continuations of the current proof prefix.
    fn check_slice_continuations(
        &self,
        cache: &mut VmCache<'tcx>,
        checkpoint: &Checkpoint<'tcx>,
        prefix: &[usize],
        entry_facts: &[Property<'tcx>],
        conditional: bool,
    ) -> CheckResult {
        let budget = cache.budget;
        let caller = checkpoint.caller;
        let body = self.tcx.optimized_mir(caller);
        let Some(destination) = checkpoint.destination.filter(|_| {
            checkpoint.kind == CheckpointKind::UnsafeCall
                && checkpoint.stmt_index == body.basic_blocks[checkpoint.block].statements.len()
                && slice::is_raw_slice_call(self.tcx, body, checkpoint.block)
        }) else {
            return CheckResult::ProvedByRule;
        };
        let Some(&site) = prefix.last() else {
            return CheckResult::ProvedByRule;
        };
        let tree = &self.path_tree;
        let frame = site - checkpoint.block.as_usize();
        let unknown = || {
            CheckResult::Unknown(UnknownReason::UnsupportedEffect(vec![
                "could not confirm a possible write while the slice is live".into(),
            ]))
        };
        let frame_block = |&id: &usize| {
            let (def_id, block) = tree.block_fn_of(id).unwrap_or((caller, id));
            (def_id == caller && id - block == frame).then(|| BasicBlock::from_usize(block))
        };
        let Some(call_index) = prefix.iter().filter_map(frame_block).count().checked_sub(1) else {
            return unknown();
        };
        let mut replayed = crate::compat::FxHashSet::default();
        let mut checked_calls = crate::compat::FxHashSet::default();
        let mut result = CheckResult::ProvedByRule;
        for path in tree.iter().filter(|path| path.starts_with(prefix)) {
            if budget.expired() {
                return unknown();
            }
            let caller_path: Vec<_> = path
                .iter()
                .enumerate()
                .filter_map(|(position, id)| Some((position, frame_block(id)?)))
                .collect();
            if caller_path
                .iter()
                .any(|&(_, block)| body.basic_blocks.get(block).is_none())
            {
                result = unknown();
                continue;
            }
            let mut uses = Vec::new();
            for (site, overlap) in slice::slice_write_candidates(
                self.tcx,
                caller,
                body,
                &caller_path,
                call_index,
                destination,
            ) {
                match site {
                    SliceUse::Local(position, statement) => {
                        uses.push((path[..=position].to_vec(), statement, overlap));
                    }
                    SliceUse::Call {
                        position,
                        callee,
                        view_args,
                    } => {
                        let caller_prefix = &path[..=position];
                        if !checked_calls.insert((
                            caller_prefix.to_vec(),
                            overlap,
                            view_args.clone(),
                        )) {
                            continue;
                        }
                        let (reads, covered) =
                            self.slice_read_prefixes(caller_prefix, callee, &view_args, budget);
                        uses.extend(reads.into_iter().map(|(path, stmt)| (path, stmt, overlap)));
                        if !covered {
                            let block = frame_block(&path[position]).unwrap();
                            uses.push((
                                caller_prefix.to_vec(),
                                body.basic_blocks[block].statements.len(),
                                SliceWriteOverlap::Unresolved,
                            ));
                        }
                    }
                }
            }
            for (path, use_statement, overlap) in uses {
                if !replayed.insert((path.clone(), use_statement, overlap)) {
                    continue;
                }
                let end = path.len() - 1;
                let mut items = Vec::new();
                for index in 0..=end {
                    let global = path[index];
                    let (def_id, local) = tree.block_fn_of(global).unwrap_or((caller, global));
                    let block = BasicBlock::from_usize(local);
                    let body = self
                        .slicer
                        .body_for_entry(global - local)
                        .map(|entry| entry.body)
                        .unwrap_or_else(|| self.slicer.body_for(def_id));
                    let statements = if index == end {
                        use_statement
                    } else {
                        body.basic_blocks[block].statements.len()
                    };
                    items.extend((0..statements).map(|stmt_index| RelevantItem::Statement {
                        def_id,
                        block,
                        global_block: Some(global),
                        stmt_index,
                    }));
                    if index < end && !tree.is_inlined_call_edge(global, path[index + 1]) {
                        let next = path[index + 1];
                        let (next_fn, next_block) =
                            tree.block_fn_of(next).unwrap_or((caller, next));
                        let switch_succ = (next_fn == def_id
                            && next - next_block == global - local)
                            .then(|| BasicBlock::from_usize(next_block));
                        items.push(RelevantItem::Terminator {
                            def_id,
                            block,
                            global_block: Some(global),
                            switch_succ,
                        });
                    }
                }
                let goal = ProofGoal {
                    items: self.inject_inline_boundaries(items, tree),
                    entry_facts: entry_facts.to_vec(),
                };
                let cached = if conditional {
                    cache.conditional_states_for(goal)
                } else {
                    cache.states_for(goal)
                };
                if budget.expired() {
                    return unknown();
                }
                for (state, _) in cached.iter() {
                    let solver = z3::Solver::new();
                    state.assert_query_constraints(&solver);
                    let confirmed = match overlap {
                        SliceWriteOverlap::Confirmed => true,
                        SliceWriteOverlap::Unresolved => false,
                        SliceWriteOverlap::NonEmptySlice => state
                            .local_value(destination)
                            .and_then(|view| view.slice_metadata_len())
                            .is_some_and(|len| {
                                solver.assert(len.gt(0));
                                true
                            }),
                    };
                    match crate::solver::check_linear_first(&solver) {
                        z3::SatResult::Unsat => {}
                        z3::SatResult::Sat
                            if state.execution_status()
                                == crate::vm::outcome::ExecutionStatus::Complete =>
                        {
                            if confirmed {
                                return CheckResult::Failed;
                            }
                            result = CheckResult::Unknown(UnknownReason::UnsupportedProperty);
                        }
                        z3::SatResult::Unknown => {
                            result = CheckResult::Unknown(UnknownReason::from_solver(&solver));
                        }
                        z3::SatResult::Sat => {
                            let diagnostics = state.diagnostics();
                            let mut effects: Vec<_> =
                                diagnostics.unsupported_effects().iter().cloned().collect();
                            effects.extend(diagnostics.unsupported_details().iter().cloned());
                            effects.sort();
                            effects.dedup();
                            result = if effects.is_empty() {
                                CheckResult::Unknown(UnknownReason::IncompleteInline)
                            } else {
                                CheckResult::Unknown(UnknownReason::UnsupportedEffect(effects))
                            };
                        }
                    }
                }
            }
        }
        result
    }

    /// Enumerate callee prefixes independently of whether the call returns.
    fn slice_read_prefixes(
        &self,
        caller_prefix: &[usize],
        callee: DefId,
        view_args: &[usize],
        budget: crate::limit::TargetTimeBudget,
    ) -> (Vec<(Vec<usize>, usize)>, bool) {
        let tree = &self.path_tree;
        let call = *caller_prefix.last().unwrap();
        let Some(entry) = tree
            .block_fns()
            .iter()
            .enumerate()
            .find_map(|(entry, &owner)| {
                (owner == (callee, 0) && tree.is_inlined_call_edge(call, entry)).then_some(entry)
            })
        else {
            return (Vec::new(), false);
        };
        let body = self
            .slicer
            .body_for_entry(entry)
            .map(|body| body.body)
            .unwrap_or_else(|| self.slicer.body_for(callee));
        let (read_blocks, covered) =
            call_read::slice_read_blocks(self.tcx, callee, body, view_args);
        if read_blocks.is_empty() {
            return (Vec::new(), covered);
        }

        let mut graph = PathGraph::new_with_body(self.tcx, callee, body);
        graph.find_scc();
        let paths = PathEnumerator::new(&graph, true)
            .with_time_budget(Some(budget))
            .with_coverage_targets(read_blocks.keys().copied())
            .enumerate_paths();
        let mut seen = crate::compat::FxHashSet::default();
        let mut reads = Vec::new();
        let mut unique = crate::compat::FxHashSet::default();
        for path in paths.iter() {
            for (index, block) in path.iter().enumerate() {
                let Some(&statement) = read_blocks.get(block) else {
                    continue;
                };
                seen.insert(*block);
                if unique.insert(path[..=index].to_vec()) {
                    let mut prefix = caller_prefix.to_vec();
                    prefix.extend(path[..=index].iter().map(|block| entry + block));
                    reads.push((prefix, statement));
                }
            }
        }
        let complete =
            !paths.is_truncated() && !paths.is_loop_bounded() && seen.len() == read_blocks.len();
        (reads, covered && complete)
    }

    /// Use the abstract index only when it proves every numeric obligation.
    /// Otherwise retain the original path and its diagnostics.
    fn check_range_goal(
        &self,
        cache: &mut VmCache<'tcx>,
        checkpoint: &Checkpoint<'tcx>,
        goal: &ProofGoal<'tcx>,
        header: BasicBlock,
        bound: &[Property<'tcx>],
    ) -> Option<Vec<CheckResult>> {
        if !bound.iter().all(|p| {
            matches!(
                p.kind(),
                Some(PropertyKind::InBound | PropertyKind::ValidNum)
            )
        }) {
            return None;
        }
        let budget = cache.budget;
        let states =
            cache.range_states_for(header, goal, |cache| self.range_states(cache, goal, header))?;
        let query = checkpoint.query_context(self.tcx);
        bound
            .iter()
            .map(|property| {
                Self::check_cached_states(states, &query, property, budget)
                    .filter(CheckResult::is_proved)
            })
            .collect()
    }

    fn check_cached_states(
        cached: &CachedGoal<'tcx>,
        query: &QueryContext<'tcx>,
        property: &Property<'tcx>,
        budget: crate::limit::TargetTimeBudget,
    ) -> Option<CheckResult> {
        let mut result = CheckResult::ProvedByRule;
        for (state, checks) in cached.iter() {
            if budget.expired() {
                return (result == CheckResult::Failed).then_some(result);
            }
            result = result.and(PropertyChecker.check(state, query, property, checks));
        }
        Some(result)
    }

    /// Check every path suffix after a `ManuallyDrop::drop` checkpoint.
    ///
    /// `ManuallyDrop::drop(&mut slot)` drops the contained value while the
    /// wrapper remains live. A later read can use a dropped value. This forward
    /// obligation scans each path suffix after the call.
    fn check_drop_on_prefix(&self, checkpoint: &Checkpoint<'tcx>, prefix: &[usize]) -> CheckResult {
        let tree = &self.path_tree;
        let Some(slot) = self.drop_referent_local(tree, checkpoint, prefix) else {
            return CheckResult::Unknown(UnknownReason::Unimplemented);
        };
        let mut found = false;
        for path in tree.iter().filter(|path| path.starts_with(prefix)) {
            found = true;
            if self.drop_suffix_reads(tree, checkpoint.caller, slot, &path[prefix.len()..]) {
                return CheckResult::Failed;
            }
        }
        if found {
            CheckResult::ProvedByRule
        } else {
            CheckResult::Unknown(UnknownReason::Unimplemented)
        }
    }

    /// Follow the borrow passed to `ManuallyDrop::drop` on the current path.
    /// A reference temporary can point at different slots on different paths.
    fn drop_referent_local(
        &self,
        tree: &PathTree,
        checkpoint: &Checkpoint<'tcx>,
        prefix: &[usize],
    ) -> Option<Local> {
        let arg = checkpoint.args.first()?;
        let place = mir_utils::operand_mir_place(arg)?;
        let mut cur = place.local;
        let body = self.tcx.optimized_mir(checkpoint.caller);
        let mut before = (prefix.len(), usize::MAX);
        loop {
            let mut source = None;
            'find: for (path_index, &global_block) in prefix.iter().enumerate().rev() {
                if path_index > before.0 {
                    continue;
                }
                let Some((def_id, local_block)) = tree.block_fn_of(global_block) else {
                    continue;
                };
                if def_id != checkpoint.caller {
                    continue;
                }
                let statements = &body.basic_blocks[BasicBlock::from_usize(local_block)].statements;
                let end = if path_index == before.0 {
                    before.1.min(statements.len())
                } else {
                    statements.len()
                };
                for stmt_index in (0..end).rev() {
                    let StatementKind::Assign(assign) = &statements[stmt_index].kind else {
                        continue;
                    };
                    let (target, rvalue) = assign.as_ref();
                    if target.local == cur && target.projection.is_empty() {
                        source = Some((rvalue, path_index, stmt_index));
                        break 'find;
                    }
                }
            }
            let Some((rvalue, path_index, stmt_index)) = source else {
                // A parameter can be the caller's `&mut slot`. A local with no
                // visible definition may come from a call, which we cannot trace.
                return (cur.as_usize() > 0 && cur.as_usize() <= body.arg_count).then_some(cur);
            };
            before = (path_index, stmt_index);
            match rvalue {
                Rvalue::Ref(_, _, referent) if referent.projection.is_empty() => {
                    return Some(referent.local);
                }
                Rvalue::Ref(_, _, referent)
                    if matches!(
                        referent.projection.first(),
                        Some(rustc_middle::mir::ProjectionElem::Deref)
                    ) =>
                {
                    cur = referent.local;
                }
                Rvalue::Use(Operand::Copy(place) | Operand::Move(place), _)
                    if place.projection.is_empty() =>
                {
                    cur = place.local;
                }
                _ => return None,
            }
        }
    }

    /// Classify the first access to `local` in `block` after a manual drop.
    fn block_local_access(
        tcx: TyCtxt<'tcx>,
        caller: DefId,
        block: usize,
        local: Local,
    ) -> LocalAccess {
        let body = tcx.optimized_mir(caller);
        let data = &body.basic_blocks[BasicBlock::from(block)];
        for stmt in &data.statements {
            if let StatementKind::Assign(assign) = &stmt.kind {
                let (target, rvalue) = assign.as_ref();
                if mir_utils::rvalue_any_place_matching(rvalue, &mut |p| p.local == local) {
                    return LocalAccess::Read;
                }
                if target.local == local {
                    return if target.projection.is_empty() {
                        LocalAccess::Reinitialized
                    } else {
                        LocalAccess::Read
                    };
                }
            }
        }
        {
            let terminator = &data.rapx_terminator();
            match &terminator.kind {
                TerminatorKind::Call {
                    args, destination, ..
                } => {
                    if args.iter().any(|a| match &a.node {
                        Operand::Copy(p) | Operand::Move(p) => p.local == local,
                        Operand::Constant(_) => false,
                        Operand::RuntimeChecks(_) => false,
                    }) {
                        return LocalAccess::Read;
                    }
                    if destination.local == local {
                        return if destination.projection.is_empty() {
                            LocalAccess::Reinitialized
                        } else {
                            LocalAccess::Read
                        };
                    }
                }
                TerminatorKind::TailCall { args, .. } => {
                    if args.iter().any(|a| match &a.node {
                        Operand::Copy(p) | Operand::Move(p) => p.local == local,
                        Operand::Constant(_) => false,
                        Operand::RuntimeChecks(_) => false,
                    }) {
                        return LocalAccess::Read;
                    }
                }
                TerminatorKind::SwitchInt { discr, .. }
                | TerminatorKind::Assert { cond: discr, .. } => match discr {
                    Operand::Copy(p) | Operand::Move(p) => {
                        if p.local == local {
                            return LocalAccess::Read;
                        }
                    }
                    Operand::Constant(_) => {}
                    Operand::RuntimeChecks(_) => {}
                },
                TerminatorKind::Drop { place, .. } if place.local == local => {
                    return LocalAccess::Read;
                }
                _ => {}
            }
        }
        LocalAccess::None
    }

    /// Whether a suffix reads the dropped slot before reinitializing it.
    fn drop_suffix_reads(
        &self,
        tree: &PathTree,
        caller: DefId,
        slot: Local,
        suffix: &[usize],
    ) -> bool {
        for &block in suffix {
            let Some((def_id, local_block)) = tree.block_fn_of(block) else {
                continue;
            };
            if def_id != caller {
                continue;
            }
            match Self::block_local_access(self.tcx, caller, local_block, slot) {
                LocalAccess::None => {}
                LocalAccess::Read => return true,
                LocalAccess::Reinitialized => return false,
            }
        }
        false
    }

    /// Insert callee boundaries from each retained item's callsite ancestry.
    fn inject_inline_boundaries(
        &self,
        items: Vec<RelevantItem<'tcx>>,
        tree: &PathTree,
    ) -> Vec<RelevantItem<'tcx>> {
        let mut out = Vec::new();
        let mut active: Vec<(usize, usize)> = Vec::new();

        for item in items {
            let entry = match &item {
                RelevantItem::Statement {
                    block,
                    global_block,
                    ..
                }
                | RelevantItem::Terminator {
                    block,
                    global_block,
                    ..
                } => Some(
                    global_block.expect("sliced MIR item has no global block") - block.as_usize(),
                ),
                RelevantItem::LoopContract(step) => Some(step.frame_entry),
                RelevantItem::ExchangeGuard { frame_entry, .. } => Some(*frame_entry),
                _ => None,
            };
            if let Some(mut entry) = entry {
                if active
                    .last()
                    .map(|(active_entry, _)| *active_entry)
                    .unwrap_or(0)
                    == entry
                {
                    out.push(item);
                    continue;
                }
                let mut ancestry = Vec::new();
                while entry != 0 {
                    ancestry.push(entry);
                    entry = tree
                        .call_parent_entry(entry)
                        .expect("inlined callee has no parent entry");
                }
                ancestry.reverse();

                let shared = active
                    .iter()
                    .zip(&ancestry)
                    .take_while(|((active_entry, _), wanted)| active_entry == *wanted)
                    .count();
                while active.len() > shared {
                    let (_, dest) = active.pop().unwrap();
                    out.push(RelevantItem::CalleeExit { dest });
                }
                for entry in ancestry.into_iter().skip(shared) {
                    let (callee, _) = tree
                        .block_fn_of(entry)
                        .expect("inlined callee entry has no block metadata");
                    let binding = tree
                        .call_binding(entry)
                        .expect("inlined callee entry has no call binding");
                    out.push(RelevantItem::CalleeEntry {
                        callee,
                        body: self.slicer.body_for_entry(entry),
                        args: binding.args.clone(),
                    });
                    active.push((entry, binding.dest_local));
                }
            }
            out.push(item);
        }

        while let Some((_, dest)) = active.pop() {
            out.push(RelevantItem::CalleeExit { dest });
        }
        out
    }

    /// Rewrite a property so its contract expressions refer to the caller's
    /// argument positions at `checkpoint` rather than the callee's local
    /// numbering. Recurses through `Atom`/`And`/`Or` nodes and clears `origin`
    /// metadata (which only applies to the source-level property).
    pub(in crate::verify) fn bind_property_to_checkpoint(
        property: &Property<'tcx>,
        checkpoint: &Checkpoint<'tcx>,
    ) -> Property<'tcx> {
        match property {
            Property::Atom(atom) => {
                let new_args: Vec<contract::PropertyArg<'tcx>> = atom
                    .args
                    .iter()
                    .map(|a| match a {
                        contract::PropertyArg::Expr(expr) => contract::PropertyArg::Expr(
                            Self::rebind_contract_expr(expr, checkpoint),
                        ),
                        contract::PropertyArg::ForEach(expr) => contract::PropertyArg::ForEach(
                            Self::rebind_contract_expr(expr, checkpoint),
                        ),
                        contract::PropertyArg::Predicates(predicates) => {
                            let rebound: Vec<_> = predicates
                                .iter()
                                .map(|p| {
                                    let lhs = Self::rebind_contract_expr(&p.lhs, checkpoint);
                                    let rhs = Self::rebind_contract_expr(&p.rhs, checkpoint);
                                    contract::NumericPredicate::new(lhs, p.op, rhs)
                                })
                                .collect();
                            contract::PropertyArg::Predicates(rebound)
                        }
                        _ => a.clone(),
                    })
                    .collect();
                Property::Atom(AtomProperty {
                    kind: atom.kind,
                    args: new_args,
                    declared_form: atom.declared_form,
                    contract_kind: atom.contract_kind,
                    origin: None,
                })
            }
            Property::And(and) => Property::And(AndProperty {
                conjuncts: and
                    .conjuncts
                    .iter()
                    .map(|p| Self::bind_property_to_checkpoint(p, checkpoint))
                    .collect(),
                origin: None,
            }),
            Property::Or(or) => Property::Or(OrProperty {
                disjuncts: or
                    .disjuncts
                    .iter()
                    .map(|p| Self::bind_property_to_checkpoint(p, checkpoint))
                    .collect(),
                origin: None,
            }),
        }
    }

    /// Rewrite a contract place's base to the checkpoint's view.
    ///
    /// `Return` and `Arg` bases are unchanged; a `Local(n)` that falls within
    /// the checkpoint's argument range is remapped to `Arg(n - 1)` (locals
    /// 1..=k correspond to the callee's arguments in order).
    fn rebind_base(
        base: &contract::PlaceBase,
        checkpoint: &Checkpoint<'tcx>,
    ) -> contract::PlaceBase {
        match *base {
            contract::PlaceBase::Return => contract::PlaceBase::Return,
            contract::PlaceBase::Arg(n) => contract::PlaceBase::Arg(n),
            contract::PlaceBase::Local(n) => {
                if n > 0 && n <= checkpoint.args.len() {
                    contract::PlaceBase::Arg(n - 1)
                } else {
                    contract::PlaceBase::Local(n)
                }
            }
        }
    }

    /// Rebind the place base while retaining its projections.
    fn rebind_place(
        place: &contract::ContractPlace,
        checkpoint: &Checkpoint<'tcx>,
    ) -> contract::ContractPlace {
        contract::ContractPlace {
            base: Self::rebind_base(&place.base, checkpoint),
            projections: place.projections.clone(),
        }
    }

    /// Recursively rewrite every place embedded in a contract expression,
    /// rebinding `Local` bases via [`Self::rebind_place`].
    fn rebind_contract_expr(
        expr: &contract::ContractExpr<'tcx>,
        checkpoint: &Checkpoint<'tcx>,
    ) -> contract::ContractExpr<'tcx> {
        match expr {
            contract::ContractExpr::Place(place) => {
                contract::ContractExpr::Place(Self::rebind_place(place, checkpoint))
            }
            contract::ContractExpr::Len(inner, method) => contract::ContractExpr::Len(
                Box::new(Self::rebind_contract_expr(inner, checkpoint)),
                *method,
            ),
            contract::ContractExpr::Memory { op, ptr } => contract::ContractExpr::Memory {
                op: *op,
                ptr: Box::new(Self::rebind_contract_expr(ptr, checkpoint)),
            },
            contract::ContractExpr::StrongRefCount { ptr, field_path } => {
                contract::ContractExpr::StrongRefCount {
                    ptr: Box::new(Self::rebind_contract_expr(ptr, checkpoint)),
                    field_path: field_path.clone(),
                }
            }
            contract::ContractExpr::RcOwnerCount { ptr, owner } => {
                contract::ContractExpr::RcOwnerCount {
                    ptr: Box::new(Self::rebind_contract_expr(ptr, checkpoint)),
                    owner: *owner,
                }
            }
            contract::ContractExpr::MethodCall {
                receiver,
                method,
                args,
            } => contract::ContractExpr::MethodCall {
                receiver: Box::new(Self::rebind_contract_expr(receiver, checkpoint)),
                method: *method,
                args: args
                    .iter()
                    .map(|arg| Self::rebind_contract_expr(arg, checkpoint))
                    .collect(),
            },
            contract::ContractExpr::IsEmpty(inner, method) => contract::ContractExpr::IsEmpty(
                Box::new(Self::rebind_contract_expr(inner, checkpoint)),
                *method,
            ),
            contract::ContractExpr::SizeOf(_)
            | contract::ContractExpr::AlignOf(_)
            | contract::ContractExpr::Const(_)
            | contract::ContractExpr::ConstParam { .. }
            | contract::ContractExpr::Unknown => expr.clone(),
            contract::ContractExpr::IndexAccess { slice, index } => {
                contract::ContractExpr::IndexAccess {
                    slice: Box::new(Self::rebind_contract_expr(slice, checkpoint)),
                    index: Box::new(Self::rebind_contract_expr(index, checkpoint)),
                }
            }
            contract::ContractExpr::Binary { op, lhs, rhs } => contract::ContractExpr::Binary {
                op: *op,
                lhs: Box::new(Self::rebind_contract_expr(lhs, checkpoint)),
                rhs: Box::new(Self::rebind_contract_expr(rhs, checkpoint)),
            },
            contract::ContractExpr::Unary { op, expr: inner } => contract::ContractExpr::Unary {
                op: *op,
                expr: Box::new(Self::rebind_contract_expr(inner, checkpoint)),
            },
            contract::ContractExpr::If {
                cond,
                then_expr,
                else_expr,
            } => contract::ContractExpr::If {
                cond: Box::new(contract::NumericPredicate::new(
                    Self::rebind_contract_expr(&cond.lhs, checkpoint),
                    cond.op,
                    Self::rebind_contract_expr(&cond.rhs, checkpoint),
                )),
                then_expr: Box::new(Self::rebind_contract_expr(then_expr, checkpoint)),
                else_expr: Box::new(Self::rebind_contract_expr(else_expr, checkpoint)),
            },
        }
    }

    /// Replay one exit path and check all properties active on it.
    pub(super) fn check_exit_goal(
        &self,
        cache: &mut VmCache<'tcx>,
        tree: &PathTree,
        checkpoint: CheckpointLocation,
        properties: &[&Property<'tcx>],
        entry_facts: &[Property<'tcx>],
        goal: SlicedPath<'tcx>,
    ) -> Vec<CheckResult> {
        let budget = cache.budget;
        let def_id = self.target.def_id;
        let query = QueryContext {
            caller: def_id,
            callee: None,
            args: Vec::new(),
            destination: None,
            block: checkpoint.block,
            stmt_index: 0,
            operation_name: "function-exit".to_owned(),
            is_mut_ref: false,
        };
        let goal = self.prepare_goal(tree, goal, entry_facts);
        let abstract_path = goal
            .items
            .iter()
            .any(|item| matches!(item, RelevantItem::LoopContract(_)));
        let tcx = self.tcx;
        let check = |cached: &CachedGoal<'tcx>| -> Vec<CheckResult> {
            if budget.expired() {
                return Vec::new();
            }
            properties
                .iter()
                .map_while(|property| {
                    Self::check_cached_states(cached, &query, property, budget)
                        .map(|result| Self::loop_summary_result(result, abstract_path))
                })
                .collect()
        };
        let results = check(cache.states_for(goal.clone()));
        // As at checkpoints, conditional `ensures` are only replayed when a
        // property is left unproved.
        if budget.expired()
            || results.iter().all(CheckResult::is_proved)
            || !conditional_ensures::has_conditional_call(tcx, &goal.items)
        {
            return results;
        }
        let rechecked = check(cache.conditional_states_for(goal));
        if budget.expired() { results } else { rechecked }
    }

    fn loop_summary_result(result: CheckResult, abstract_path: bool) -> CheckResult {
        if abstract_path && result == CheckResult::Failed {
            CheckResult::Unknown(UnknownReason::UnsupportedEffect(vec![
                "loop contract does not imply the checkpoint requirement".into(),
            ]))
        } else {
            result
        }
    }

    /// Add inline frame boundaries and entry facts to a sliced path.
    fn prepare_goal(
        &self,
        tree: &PathTree,
        goal: SlicedPath<'tcx>,
        entry_facts: &[Property<'tcx>],
    ) -> ProofGoal<'tcx> {
        ProofGoal {
            items: self.inject_inline_boundaries(goal.items, tree),
            entry_facts: entry_facts.to_vec(),
        }
    }
}
