//! Proof checking methods for [`FunctionVerifier`].
//!
//! Slice paths, replay retained MIR through the symbolic VM, and check properties.

use std::collections::{BTreeMap, BTreeSet};

use crate::compat::MirTerminatorExt as _;
use rustc_hir::def_id::DefId;
use rustc_middle::mir::{BasicBlock, TerminatorKind};

use crate::analysis::dataflow::{call_read, liveness};
use crate::analysis::path::{
    PathTree,
    graph::{PathEnumerator, PathGraph},
};
use crate::contract::{self, AndProperty, AtomProperty, OrProperty, Property, PropertyKind};
use crate::def_ids;
use crate::proof::alias::{AccessOverlap, AliasTrace, ViewSite, ViewUse};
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
        let mut results = Vec::new();
        if !properties.is_empty() {
            let tree = &self.path_tree;
            let bound: Vec<_> = properties
                .iter()
                .map(|property| Self::bind_property_to_checkpoint(property, checkpoint))
                .collect();
            let selected: Vec<_> = bound.iter().enumerate().collect();
            let entry_facts: Vec<_> = self
                .target
                .caller_requires
                .iter()
                .filter(|property| property.kind() != Some(PropertyKind::Unknown))
                .cloned()
                .collect();
            let needs_post_deref = checkpoint.kind == CheckpointKind::RawPtrDeref
                && properties
                    .iter()
                    .any(|property| property.kind() == Some(PropertyKind::Alias));
            for goal in self
                .slicer
                .visit_path_tree_batch(tree, checkpoint, properties, cache.budget)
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
                let header = self.range_header(checkpoint, &goal.path);
                let prefix = goal.path.blocks.clone();
                let goal = self.prepare_goal(tree, goal, &entry_facts);
                if let Some(header) = header
                    && cache
                        .loop_proofs
                        .get(&header)
                        .is_some_and(|proof| proof.invariant && !proof.refuted)
                    && !abstract_path
                    && let Some(checks) =
                        self.check_range_goal(cache, checkpoint, &goal, header, &bound)
                {
                    let label =
                        format!("{description} (symbolic index, proved invariant at {header:?})");
                    for (index, result) in checks.into_iter().enumerate() {
                        path_results[index] = Some((result, label.clone()));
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
                    needs_post_deref,
                    false,
                );
                if !cache.budget.expired()
                    && checked.iter().any(|(_, result)| !result.is_proved())
                    && conditional_ensures::has_conditional_call(self.tcx, &goal.items)
                {
                    // A proof stands with more facts, but the solver may not
                    // find it again, so recheck only what is left.
                    let unproved: Vec<_> = checked
                        .iter()
                        .filter(|(_, result)| !result.is_proved())
                        .map(|(index, _)| selected[*index])
                        .collect();
                    let rechecked = self.check_goal_properties(
                        cache,
                        checkpoint,
                        &goal,
                        &prefix,
                        deref_position,
                        &unproved,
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
        selected: &[(usize, &Property<'tcx>)],
        needs_post_deref: bool,
        conditional: bool,
    ) -> Vec<(usize, CheckResult)> {
        let budget = cache.budget;
        if budget.expired() {
            return Vec::new();
        }
        let query = checkpoint.query_context(self.tcx);
        let manual_drop = query
            .callee
            .is_some_and(|id| def_ids::other_api::is_manually_drop(self.tcx, id));
        let mut checker = PropertyChecker::default();
        let continuations = if selected
            .iter()
            .any(|(_, p)| p.contains_kind(PropertyKind::Alias))
        {
            self.replay_alias_accesses(
                cache,
                &query,
                &mut checker,
                manual_drop,
                prefix,
                &goal.entry_facts,
                conditional,
            )
        } else {
            CheckResult::ProvedByRule
        };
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
            .map_while(|(index, property)| {
                if budget.expired() {
                    return None;
                }
                if manual_drop && property.kind() == Some(PropertyKind::Alias) {
                    return Some((*index, continuations.clone()));
                }
                let post_deref = needs_post_deref && property.kind() == Some(PropertyKind::Alias);
                if post_deref && post_states.is_none() {
                    return Some((*index, CheckResult::Unknown(UnknownReason::Unimplemented)));
                }
                let states = match &post_states {
                    Some(states) if post_deref => states,
                    _ => cached,
                };
                let result = checker.check_cached_states(states, &query, property, budget)?;
                // A wrapper can inherit ptr::read's disjunction. A proved
                // element cycle returns every moved value exactly once.
                if matches!(result, CheckResult::Unknown(UnknownReason::Unimplemented))
                    && let (Some(&site), Some(callee)) = (prefix.last(), checkpoint.callee)
                    && property.disjuncts().iter().any(|branch| {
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
                    result.and(continuations.clone())
                } else {
                    result
                };
                Some((*index, result))
            })
            .collect()
    }

    /// Keep ownership suffixes on the checker so a disjunction checks
    /// them only in its Alias branch. View uses and drops need VM replay.
    #[allow(clippy::too_many_arguments)]
    fn replay_alias_accesses(
        &self,
        cache: &mut VmCache<'tcx>,
        query: &QueryContext<'tcx>,
        checker: &mut PropertyChecker,
        manual_drop: bool,
        prefix: &[usize],
        entry_facts: &[Property<'tcx>],
        conditional: bool,
    ) -> CheckResult {
        let budget = cache.budget;
        let borrow = ViewSite::for_replay(self.tcx, query);
        let caller = query.caller;
        let body = self.tcx.optimized_mir(caller);
        let Some(&site) = prefix.last() else {
            return CheckResult::ProvedByRule;
        };
        let tree = &self.path_tree;
        let frame = site - query.block.as_usize();
        let unknown = || {
            CheckResult::Unknown(UnknownReason::UnsupportedEffect(vec![
                "could not replay an alias access".into(),
            ]))
        };
        let frame_block = |&id: &usize| {
            let (def_id, block) = tree.block_fn_of(id).unwrap_or((caller, id));
            (def_id == caller && id - block == frame).then(|| BasicBlock::from_usize(block))
        };
        let Some(call_index) = prefix.iter().filter_map(frame_block).count().checked_sub(1) else {
            return unknown();
        };
        let slot = if manual_drop {
            let Some(slot) = query
                .args
                .first()
                .and_then(mir_utils::operand_mir_place)
                .and_then(|p| p.as_local())
                .and_then(|l| {
                    liveness::borrowed_slot(body, l, prefix.iter().filter_map(frame_block))
                })
            else {
                return unknown();
            };
            Some(slot)
        } else {
            None
        };
        #[derive(Default)]
        struct Pending {
            writes: BTreeSet<AccessOverlap>,
            after_drop: Option<safety_tags::spec::AccessEvent<z3::ast::Bool>>,
        }
        let mut uses = BTreeMap::<_, Pending>::new();
        let mut found = false;
        let mut checked_calls = crate::compat::FxHashSet::default();
        let mut result = CheckResult::ProvedByRule;
        for path in tree.iter().filter(|path| path.starts_with(prefix)) {
            if budget.expired() {
                return unknown();
            }
            found = true;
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
            if let Some(slot) = slot {
                if let Some((position, stmt, event)) = liveness::first_slot_access(
                    body,
                    slot,
                    caller_path[call_index + 1..].iter().copied(),
                    0,
                    z3::ast::Bool::from_bool(true),
                ) {
                    uses.entry((path[..=position].to_vec(), stmt))
                        .or_default()
                        .after_drop = Some(event);
                }
                continue;
            }
            // A statement creates its view within the current block. Call
            // results exist only on the normal return edge.
            let suffix = if query.callee.is_none() {
                &caller_path[call_index..]
            } else {
                let suffix = &caller_path[call_index + 1..];
                if !matches!(&body.basic_blocks[query.block].rapx_terminator().kind,
                    TerminatorKind::Call{target:Some(start),..} if suffix.first().is_some_and(|(_,block)|block==start))
                {
                    continue;
                }
                suffix
            };
            checker
                .suffixes
                .push(suffix.iter().map(|&(_, block)| block).collect());
            let Some(borrow) = &borrow else { continue };
            for (site, overlap) in borrow.explore(self.tcx, &caller_path, call_index) {
                match site {
                    ViewUse::Local(position, statement) => {
                        uses.entry((path[..=position].to_vec(), statement))
                            .or_default()
                            .writes
                            .insert(overlap);
                    }
                    ViewUse::Call {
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
                        for read in reads {
                            uses.entry(read).or_default().writes.insert(overlap);
                        }
                        if !covered {
                            let block = frame_block(&path[position]).unwrap();
                            let end = body.basic_blocks[block].statements.len();
                            uses.entry((caller_prefix.to_vec(), end))
                                .or_default()
                                .writes
                                .insert(AccessOverlap::Unresolved);
                        }
                    }
                }
            }
        }
        if !found {
            return unknown();
        }
        // Replay each use once, with every candidate observed on its prefix.
        for ((path, use_statement), Pending { writes, after_drop }) in uses {
            if budget.expired() {
                return unknown();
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
                    let (next_fn, next_block) = tree.block_fn_of(next).unwrap_or((caller, next));
                    let switch_succ = (next_fn == def_id && next - next_block == global - local)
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
                let trace = match (&borrow, &after_drop) {
                    (Some(view), _) => view.bind(state, &writes),
                    (_, Some(event)) => AliasTrace::after_drop(event.clone()),
                    _ => return unknown(),
                };
                result = result.and(trace.check(state));
                if result == CheckResult::Failed {
                    return result;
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
                PropertyChecker::default()
                    .check_cached_states(states, &query, property, budget)
                    .filter(CheckResult::is_proved)
            })
            .collect()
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
    ) -> Option<Vec<CheckResult>> {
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
        let check = |cached: &CachedGoal<'tcx>| -> Option<Vec<CheckResult>> {
            if budget.expired() {
                return Some(Vec::new());
            }
            // An impossible early exit proves nothing about the returns beyond
            // the unrolling bound. Keep unsupported and inconclusive paths.
            if self.path_tree.is_loop_bounded()
                && cached.iter().all(|(state, checks)| {
                    state.execution_status() == crate::vm::outcome::ExecutionStatus::Complete
                        && checks.is_unreachable(state)
                })
            {
                return None;
            }
            Some(
                properties
                    .iter()
                    .map_while(|property| {
                        PropertyChecker::default()
                            .check_cached_states(cached, &query, property, budget)
                            .map(|result| Self::loop_summary_result(result, abstract_path))
                    })
                    .collect(),
            )
        };
        let results = check(cache.states_for(goal.clone()))?;
        // As at checkpoints, conditional `ensures` are only replayed when a
        // property is left unproved.
        if budget.expired()
            || results.iter().all(CheckResult::is_proved)
            || !conditional_ensures::has_conditional_call(tcx, &goal.items)
        {
            return Some(results);
        }
        let rechecked = check(cache.conditional_states_for(goal));
        if budget.expired() {
            Some(results)
        } else {
            rechecked
        }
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
