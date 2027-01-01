//! Path extraction for verification targets.
//!
//! The loop planner chooses an SCC repeat budget; this module then builds
//! finite paths from a function CFG to each unsafe checkpoint.
//!
//! # Path reachability
//!
//! Each function's path is checked against its own SCC-aware `PathGraph`.
//! The symbolic VM checks reachability after caller and callee paths are composed.
//!
//! # Path limit
//!
//! Path enumeration and composition use the configured path limit.
//! The tree is marked truncated when the budget is exhausted.

mod call_index;
mod entry_facts;

pub(crate) use call_index::EntryBodies;

use crate::compat::MirTerminatorExt as _;
use crate::proof::loops::{
    LoopCheckpoint, LoopOperation, LoopPlan, LoopProofMode, LoopProofStatuses, exact_ranges,
    prove_in_context, prove_loop_contracts,
};
use rustc_hir::def_id::DefId;
use rustc_middle::{
    mir::{BasicBlock, Body, TerminatorKind},
    ty::{ConstKind, EarlyBinder, Instance, TyCtxt, TypeVisitableExt},
};

use self::call_index::CallSiteIndex;
use crate::analysis::path::{
    PathTree,
    graph::{LoopSearchCache, PathEnumerator, PathGraph},
};
use crate::compat::{FxHashMap, FxHashSet};
use crate::limit::TargetTimeBudget;
use std::collections::VecDeque;
use std::rc::Rc;

use crate::contract::{
    PropertyKind,
    loop_annotations::{self, LoopAnnotationKind, LoopAnnotations},
};
use crate::solver::with_solver_context;
use crate::verify::{
    checkpoint::{Checkpoint, CheckpointLocation},
    config::{PostfixRepeat, VerifyConfig},
};

impl<'a, 'tcx> From<&'a Checkpoint<'tcx>> for LoopOperation<'a, 'tcx> {
    fn from(cp: &'a Checkpoint<'tcx>) -> Self {
        Self {
            location: rustc_middle::mir::Location {
                block: cp.block,
                statement_index: cp.stmt_index,
            },
            is_call: cp.kind == super::checkpoint::CheckpointKind::UnsafeCall,
            args: &cp.args,
        }
    }
}

/// Instantiated MIR bodies for direct generic callees.
pub(crate) type CalleeBodies<'tcx> = FxHashMap<DefId, &'tcx Body<'tcx>>;

/// Entry-local paths and truncation flags for one fixed body and repeat limit.
type CalleePathCache<'tcx> = FxHashMap<(usize, bool), CalleePaths<'tcx>>;

struct CalleePaths<'tcx> {
    paths: Rc<Vec<Vec<usize>>>,
    truncated: bool,
    loop_bounded: bool,
    trait_impl_limited: bool,
    loop_plan: LoopPlan<'tcx>,
}

/// Builds verification paths by expanding selected calls into callee paths.
///
/// Reuses a function's CFG, SCCs, and call index across checkpoint searches.
/// Each search keeps its own coverage targets, terminal block, and path budget.
pub(crate) struct PathInliner<'tcx> {
    config: Rc<VerifyConfig>,
    def_id: DefId,
    allow_repeat: usize,
    loop_searches: LoopSearchCache,
    budget: Option<TargetTimeBudget>,
    caller_graph: PathGraph<'tcx>,
    call_index: CallSiteIndex<'tcx>,
    callee_bodies: CalleeBodies<'tcx>,
    entry_bodies: EntryBodies<'tcx>,
    callee_paths: CalleePathCache<'tcx>,
}

impl<'tcx> PathInliner<'tcx> {
    pub(crate) fn new_with_body(
        tcx: TyCtxt<'tcx>,
        config: Rc<VerifyConfig>,
        def_id: DefId,
        allow_repeat: usize,
        body: Option<&'tcx Body<'tcx>>,
        callee_bodies: CalleeBodies<'tcx>,
        budget: Option<TargetTimeBudget>,
    ) -> Self {
        let mut caller_graph = match body {
            Some(body) => PathGraph::new_with_body(tcx, def_id, body),
            None => PathGraph::new(tcx, def_id),
        };
        caller_graph.find_scc();
        Self::new_with_graph(
            tcx,
            config,
            def_id,
            allow_repeat,
            body,
            callee_bodies,
            budget,
            caller_graph,
        )
    }

    pub(crate) fn new_with_graph(
        tcx: TyCtxt<'tcx>,
        config: Rc<VerifyConfig>,
        def_id: DefId,
        allow_repeat: usize,
        body: Option<&'tcx Body<'tcx>>,
        callee_bodies: CalleeBodies<'tcx>,
        budget: Option<TargetTimeBudget>,
        caller_graph: PathGraph<'tcx>,
    ) -> Self {
        let mut call_index = CallSiteIndex::new(
            tcx,
            Rc::clone(&config),
            def_id,
            body.cloned(),
            callee_bodies,
        );
        call_index.collect(budget);
        let callee_bodies = call_index.unambiguous_bodies();
        let entry_bodies = call_index.entry_bodies();
        Self {
            config,
            def_id,
            allow_repeat,
            loop_searches: LoopSearchCache::new(allow_repeat),
            budget,
            caller_graph,
            call_index,
            callee_bodies,
            entry_bodies,
            callee_paths: CalleePathCache::default(),
        }
    }

    pub(super) fn set_repeat(&mut self, repeat: usize) {
        if self.allow_repeat != repeat {
            self.allow_repeat = repeat;
            // Composed callee trees depend on the active round.
            self.callee_paths.clear();
        }
    }

    /// Turn induction steps into additional exits for receiver invariant checks.
    pub(super) fn stop_at_backedges(&mut self, latches: &[BasicBlock]) {
        for latch in latches {
            self.caller_graph
                .cfg_block_mut(latch.as_usize())
                .next
                .clear();
        }
        self.caller_graph.refresh_scc();
        self.loop_searches.clear();
    }

    pub(crate) fn run(&mut self) -> PathTree {
        self.extract_paths(&[], None, None, &LoopPlan::default(), false)
    }

    pub(crate) fn run_with_bodies(
        &mut self,
        checkpoints: &[CheckpointLocation],
        terminal_target: Option<usize>,
        annotations: &LoopAnnotations<'tcx>,
        proofs: &LoopProofStatuses,
        loop_checkpoint: Option<(&Checkpoint<'tcx>, LoopCheckpoint)>,
    ) -> (
        PathTree,
        CalleeBodies<'tcx>,
        EntryBodies<'tcx>,
        LoopPlan<'tcx>,
    ) {
        let borrow_target = loop_checkpoint
            .filter(|(_, kind)| matches!(kind, LoopCheckpoint::ReferenceArrayBorrow))
            .map(|(checkpoint, _)| checkpoint.block.as_usize());
        let automatic = matches!(self.config.postfix_repeat, PostfixRepeat::Auto);
        let (graph, mut plan) = automatic
            .then(|| {
                LoopPlan::slice_iteration(&self.caller_graph, annotations, proofs).or_else(|| {
                    LoopPlan::prepare(
                        &self.caller_graph,
                        annotations,
                        proofs,
                        terminal_target.or(borrow_target)?,
                        loop_checkpoint.map(|(cp, kind)| (LoopOperation::from(cp), kind)),
                    )
                })
            })
            .flatten()
            .map_or_else(
                || (None, LoopPlan::default()),
                |(graph, plan)| (Some(graph), plan),
            );
        let terminal_target = terminal_target.or(borrow_target.filter(|_| graph.is_some()));
        if automatic {
            plan.exact_ranges.extend(exact_ranges(proofs));
            // These bounds were proved from the original function entry.
            if graph.is_none() {
                plan.backedge_bounds
                    .extend(proofs.iter().filter_map(|(header, proof)| {
                        proof.max_backedges.map(|bound| (header.as_usize(), bound))
                    }));
            }
        }
        let tree = self.extract_paths(
            checkpoints,
            terminal_target,
            graph.as_ref(),
            &plan,
            automatic,
        );
        if automatic {
            for callee in self.callee_paths.values() {
                plan.exits.extend(callee.loop_plan.exits.clone());
            }
        }
        if let Some(target) = terminal_target
            && !plan.exits.is_empty()
        {
            let mut used = FxHashSet::default();
            for path in tree.iter() {
                if let Some(end) = path.iter().rposition(|&block| block == target) {
                    used.extend(
                        path[..=end]
                            .windows(2)
                            .map(|edge| (edge[0], edge[1]))
                            .filter(|edge| plan.exits.contains_key(edge)),
                    );
                }
            }
            plan.exits.retain(|edge, _| used.contains(edge));
        }
        (
            tree,
            self.callee_bodies.clone(),
            self.entry_bodies.clone(),
            plan,
        )
    }

    fn extract_paths(
        &mut self,
        checkpoints: &[CheckpointLocation],
        terminal_target: Option<usize>,
        abstract_graph: Option<&PathGraph<'tcx>>,
        plan: &LoopPlan<'tcx>,
        summarize_callees: bool,
    ) -> PathTree {
        let coverage_targets = checkpoints
            .iter()
            .filter(|location| location.caller == self.def_id)
            .map(|location| location.block.as_usize());
        let composer = PathComposer::new(
            &self.call_index,
            &self.entry_bodies,
            self.allow_repeat,
            self.config.path_limit(),
            &mut self.callee_paths,
            self.budget,
            summarize_callees,
        );
        let mut enumerator = PathEnumerator::new(
            abstract_graph.unwrap_or(&self.caller_graph),
            abstract_graph.is_some(),
        )
        .with_path_limit(self.config.path_limit())
        .with_time_budget(self.budget)
        .with_coverage_targets(coverage_targets)
        .with_loop_searches(&mut self.loop_searches)
        .with_exact_ranges(
            plan.exact_ranges
                .iter()
                .map(|(&header, &range)| (header, range)),
        )
        .with_backedge_bounds(
            plan.backedge_bounds
                .iter()
                .map(|(&header, &bound)| (header, bound)),
        );
        let start = plan.entry_block();
        let unreachable = |header| composer.unreachable_loop(0, header);
        let caller_paths = match terminal_target {
            Some(target) => {
                enumerator.search_paths_from(start, target, self.allow_repeat, unreachable)
            }
            None => enumerator.enumerate_paths_from(start, self.allow_repeat, unreachable),
        };
        if self.budget.is_some_and(TargetTimeBudget::expired) {
            let mut tree = PathTree::new();
            tree.mark_truncated();
            return tree;
        }
        let mut tree = composer.compose(&caller_paths, plan);
        if !self.budget.is_some_and(TargetTimeBudget::expired) {
            self.call_index.attach_metadata(&mut tree);
        }
        tree
    }
}

struct PathComposer<'g, 'tcx> {
    call_index: &'g CallSiteIndex<'tcx>,
    entry_bodies: &'g EntryBodies<'tcx>,
    allow_repeat: usize,
    limit: usize,
    cache: &'g mut CalleePathCache<'tcx>,
    // Other instances of the same annotated function can sit behind a
    // branch whose bounded path expansion is deferred or truncated.
    pending_plans: FxHashMap<usize, (Option<PathGraph<'tcx>>, LoopPlan<'tcx>)>,
    planned: FxHashSet<DefId>,
    refuted_entries: FxHashSet<usize>,
    truncated: bool,
    loop_bounded: bool,
    trait_impl_limited: bool,
    budget: Option<TargetTimeBudget>,
    summarize_callees: bool,
}

impl<'g, 'tcx> PathComposer<'g, 'tcx> {
    fn new(
        call_index: &'g CallSiteIndex<'tcx>,
        entry_bodies: &'g EntryBodies<'tcx>,
        allow_repeat: usize,
        path_limit: usize,
        cache: &'g mut CalleePathCache<'tcx>,
        budget: Option<TargetTimeBudget>,
        summarize_callees: bool,
    ) -> Self {
        Self {
            call_index,
            entry_bodies,
            allow_repeat,
            limit: path_limit,
            cache,
            pending_plans: FxHashMap::default(),
            planned: FxHashSet::default(),
            refuted_entries: FxHashSet::default(),
            truncated: false,
            loop_bounded: false,
            trait_impl_limited: false,
            budget,
            summarize_callees,
        }
    }

    fn compose(mut self, caller_paths: &PathTree, plan: &LoopPlan<'_>) -> PathTree {
        if self.call_index.entries.is_empty() && !self.call_index.has_limited_trait_calls() {
            return caller_paths.clone();
        }
        let mut root_paths = caller_paths.to_vecs();
        root_paths.sort_by_key(Vec::len);
        let mut ordered = Vec::with_capacity(root_paths.len());
        let mut root_paths = VecDeque::from(root_paths);
        while let Some(shortest) = root_paths.pop_front() {
            ordered.push(shortest);
            if let Some(longest) = root_paths.pop_back() {
                ordered.push(longest);
            }
        }
        let mut result = PathTree::new();
        let mut path_count = 0;
        let mut pending = Vec::new();
        // The first round takes one composed path from each caller path.
        // Expand only the caller paths this round actually reaches.
        let mut ordered = ordered.into_iter();
        while path_count < self.limit && !self.budget.is_some_and(TargetTimeBudget::expired) {
            let Some(path) = ordered.next() else { break };
            let mut paths = VecDeque::from(self.expand(&path, plan, true));
            if let Some(first) = paths.pop_front()
                && result.insert(&first)
            {
                path_count += 1;
            }
            if !paths.is_empty() {
                pending.push(paths);
            }
        }
        while path_count < self.limit && !self.budget.is_some_and(TargetTimeBudget::expired) {
            let mut progress = false;
            for paths in &mut pending {
                if let Some(path) = paths.pop_front() {
                    if result.insert(&path) {
                        path_count += 1;
                    }
                    progress = true;
                }
                if path_count >= self.limit {
                    break;
                }
            }
            if !progress {
                break;
            }
        }
        if self.truncated
            || self.budget.is_some_and(TargetTimeBudget::expired)
            || caller_paths.is_truncated()
            || ordered.len() > 0
            || pending.iter().any(|paths| !paths.is_empty())
        {
            result.mark_truncated();
        }
        if self.loop_bounded || caller_paths.is_loop_bounded() {
            result.mark_loop_bounded();
        }
        if self.trait_impl_limited || caller_paths.is_trait_impl_limited() {
            result.mark_trait_impl_limited();
        }
        result
    }

    fn expand(
        &mut self,
        path: &[usize],
        plan: &LoopPlan<'_>,
        keep_call_prefix: bool,
    ) -> Vec<Vec<usize>> {
        let mut paths = vec![Vec::new()];
        for (position, &block) in path.iter().enumerate() {
            if self.budget.is_some_and(TargetTimeBudget::expired) {
                return Vec::new();
            }
            for prefix in &mut paths {
                prefix.push(block);
            }
            if path
                .get(position + 1)
                .is_some_and(|&next| plan.exits.contains_key(&(block, next)))
            {
                continue;
            }
            let Some(next) = path.get(position + 1).copied() else {
                continue;
            };
            if Some(next) != self.call_index.normal_successor(block) {
                continue;
            }
            self.trait_impl_limited |= self.call_index.limited_trait_call(block);
            let Some(entries) = self.call_index.entries.get(&block).cloned() else {
                continue;
            };
            let choices = entries
                .into_iter()
                .map(|entry| self.callee_paths(entry))
                .collect::<Vec<_>>();
            let suffixes: Vec<_> = choices.iter().flat_map(|group| group.iter()).collect();
            // The caller reaches the call even if no callee path returns.
            if suffixes.is_empty() {
                if !keep_call_prefix {
                    paths.clear();
                }
                break;
            }
            let count = paths.len().saturating_mul(suffixes.len());
            let limited = count > self.limit;
            self.truncated |= limited;
            // Stagger suffixes only when the full product would exceed the budget.
            paths = (0..count.min(self.limit))
                .map(|i| {
                    let round = i / paths.len();
                    let prefix = i % paths.len();
                    let suffix = if limited {
                        (prefix + round) % suffixes.len()
                    } else {
                        round
                    };
                    [paths[prefix].as_slice(), suffixes[suffix]].concat()
                })
                .collect();
        }
        paths
    }

    fn callee_paths(&mut self, entry: usize) -> Rc<Vec<Vec<usize>>> {
        let key = (entry, self.summarize_callees);
        if let Some(cached) = self.cache.get(&key) {
            self.truncated |= cached.truncated;
            self.loop_bounded |= cached.loop_bounded;
            self.trait_impl_limited |= cached.trait_impl_limited;
            return Rc::clone(&cached.paths);
        }
        // Cache this callee's limits independently of earlier caller paths.
        let previous_truncated = std::mem::take(&mut self.truncated);
        let previous_loop_bound = std::mem::take(&mut self.loop_bounded);
        let previous_trait_limit = std::mem::take(&mut self.trait_impl_limited);
        let callee = self.call_index.blocks()[entry].0;
        let index = self.call_index;
        let body = index.body(entry);
        let mut local_graph = if self.call_index.has_body_override(entry) {
            PathGraph::new_with_body(self.call_index.tcx(), callee, body)
        } else {
            PathGraph::new(self.call_index.tcx(), callee)
        };
        local_graph.find_scc();
        let (abstract_graph, mut loop_plan) = if self.summarize_callees {
            self.pending_plans
                .remove(&entry)
                .or_else(|| self.prove_callee_exits(entry, &local_graph, true))
        } else {
            None
        }
        .unwrap_or_default();
        loop_plan.exits = loop_plan
            .exits
            .into_iter()
            .map(|((from, to), mut step)| {
                step.frame_entry = entry;
                ((entry + from, entry + to), step)
            })
            .collect();
        let local_paths = if self.refuted_entries.contains(&entry) {
            // The call site itself remains in the caller CFG. There is
            // no feasible execution of this particular callee instance.
            PathTree::new()
        } else {
            PathEnumerator::new(
                abstract_graph.as_ref().unwrap_or(&local_graph),
                abstract_graph.is_some(),
            )
            .with_path_limit(self.limit)
            .with_time_budget(self.budget)
            .with_exact_ranges(
                loop_plan
                    .exact_ranges
                    .iter()
                    .map(|(&header, &range)| (header, range)),
            )
            .enumerate_paths_from(0, self.allow_repeat, |header| {
                self.unreachable_loop(entry, header)
            })
        };
        self.truncated |= local_paths.is_truncated();
        if local_paths.is_loop_bounded() {
            self.loop_bounded = true;
            let tcx = index.tcx();
            rap_debug!(
                "[rapx::verify] {} bounded loop expansion in {} at entry {entry}",
                tcx.def_path_str(index.blocks()[0].0),
                tcx.def_path_str(callee),
            );
        }
        let mut result = Vec::new();
        for path in local_paths.to_vecs() {
            if self.budget.is_some_and(TargetTimeBudget::expired) {
                break;
            }
            let Some(&last) = path.last() else { continue };
            if !matches!(
                body.basic_blocks[BasicBlock::from(last)]
                    .rapx_terminator()
                    .kind,
                TerminatorKind::Return | TerminatorKind::TailCall { .. }
            ) {
                continue;
            }
            result.extend(self.expand(
                &path.iter().map(|block| entry + block).collect::<Vec<_>>(),
                &loop_plan,
                false,
            ));
            if result.len() > self.limit {
                rap_debug!(
                    "[rapx::verify] {} reached path limit {} composing returns from {} at entry {entry}",
                    index.tcx().def_path_str(index.blocks()[0].0),
                    self.limit,
                    index.tcx().def_path_str(callee),
                );
                result.truncate(self.limit);
                self.truncated = true;
                break;
            }
        }
        let result = Rc::new(result);
        self.cache.insert(
            key,
            CalleePaths {
                paths: Rc::clone(&result),
                truncated: self.truncated,
                loop_bounded: self.loop_bounded,
                trait_impl_limited: self.trait_impl_limited,
                loop_plan,
            },
        );
        self.truncated |= previous_truncated;
        self.loop_bounded |= previous_loop_bound;
        self.trait_impl_limited |= previous_trait_limit;
        result
    }

    fn prove_callee_exits(
        &mut self,
        entry: usize,
        graph: &PathGraph<'tcx>,
        generalize_cursor_lengths: bool,
    ) -> Option<(Option<PathGraph<'tcx>>, LoopPlan<'tcx>)> {
        let budget = self.budget.filter(|budget| !budget.expired())?;
        let tcx = graph.tcx();
        let mut annotations = loop_annotations::collect(tcx, graph.def_id());
        if !annotations.errors.is_empty() {
            return None;
        }
        loop_annotations::add_defaults(tcx, graph.cfg.body(), &mut annotations.by_header);
        if annotations.by_header.is_empty() {
            return None;
        }
        let clauses = annotations.by_header.values().flatten();
        let facts = clauses.clone().flat_map(|clause| &clause.properties);
        let cursor_invariants = generalize_cursor_lengths
            && clauses
                .clone()
                .all(|clause| clause.site.name == LoopAnnotationKind::Invariant)
            && facts.clone().all(|fact| {
                matches!(
                    fact.kind(),
                    Some(
                        PropertyKind::IndicesInBound
                            | PropertyKind::NonOverlapPrefix
                            | PropertyKind::ValidNum
                    )
                )
            })
            && facts.clone().any(|fact| {
                matches!(
                    fact.kind(),
                    Some(PropertyKind::IndicesInBound | PropertyKind::NonOverlapPrefix)
                )
            });
        let def_id = graph.def_id();
        let mut proof_graph = None;
        let mut generalized_length = false;
        let body = if self.call_index.has_body_override(entry) {
            let instance = self.call_index.instance_at(entry)?;
            let mut proof_args: Vec<_> = instance.args.iter().collect();
            for (index, arg) in instance.args.iter().enumerate() {
                let declared = tcx.generics_of(def_id).param_at(index, tcx);
                if let Some(ty) = arg.as_type()
                    && ty.has_param()
                {
                    let rustc_middle::ty::TyKind::Param(param) = ty.kind() else {
                        return None;
                    };
                    if param.index as usize != index || param.name != declared.name {
                        // Prove cursor facts over the callee's own type parameter.
                        // Only bare parameters can be generalized this way.
                        if !cursor_invariants {
                            return None;
                        }
                        proof_args[index] = tcx.mk_param_from_def(declared);
                    }
                }
                let Some(value) = arg.as_const() else {
                    continue;
                };
                let used_in_contracts = annotations
                    .by_header
                    .values()
                    .flatten()
                    .any(|clause| clause.uses_length(index as u32));
                if let ConstKind::Param(param) = value.kind() {
                    if param.index as usize != index || param.name != declared.name {
                        // The proof runs in the callee's typing environment. A
                        // caller const parameter may have a different index there.
                        if used_in_contracts {
                            return None;
                        }
                        proof_args[index] = tcx.mk_param_from_def(declared);
                    }
                    continue;
                }
                let length = usize::try_from(value.try_to_target_usize(tcx)?).ok()?;
                if cursor_invariants
                    && !used_in_contracts
                    && tcx
                        .type_of(declared.def_id)
                        .instantiate_identity()
                        .skip_norm_wip()
                        .is_usize()
                {
                    // Prove the cursor exit for every length in the callee's
                    // typing environment and use it for this concrete length.
                    proof_args[index] = tcx.mk_param_from_def(declared);
                    generalized_length = true;
                    continue;
                }
                for clause in annotations.by_header.values_mut().flatten() {
                    clause.bind_length(index as u32, length);
                }
            }
            let proof_args = tcx.mk_args(&proof_args);
            let body = if proof_args == instance.args {
                graph.cfg.body().clone()
            } else {
                let specialized = Instance::new_raw(def_id, proof_args)
                    .try_instantiate_mir_and_normalize_erasing_regions(
                        tcx,
                        crate::compat::typing_env_post_analysis(tcx, def_id),
                        EarlyBinder::bind(tcx, tcx.optimized_mir(def_id).clone()),
                    )
                    .ok();
                match specialized {
                    Some(body) => body,
                    None if generalized_length => {
                        return self.prove_callee_exits(entry, graph, false);
                    }
                    None => return None,
                }
            };
            let body = &*tcx.arena.alloc(body);
            if proof_args != instance.args {
                let mut specialized = PathGraph::new_with_body(tcx, def_id, body);
                specialized.find_scc();
                proof_graph = Some(specialized);
            }
            Some(body)
        } else {
            None
        };
        let numeric = proof_graph.is_none()
            && annotations.by_header.values().flatten().all(|clause| {
                clause.site.name == LoopAnnotationKind::Invariant
                    && clause
                        .properties
                        .iter()
                        .all(|p| p.kind() == Some(PropertyKind::ValidNum))
            });
        if numeric && self.planned.insert(def_id) {
            self.plan_other_entries(entry, def_id, budget);
        }
        // Facts are proved over every incoming path for this particular
        // call entry. Never share them across entries for the same DefId.
        let (proofs, permutation) = with_solver_context(Some(crate::limit::Z3_TIMEOUT_MS), || {
            let proofs = prove_loop_contracts(
                proof_graph.as_ref().unwrap_or(graph),
                body,
                &annotations.by_header,
                &[],
                self.limit,
                budget,
                LoopProofMode::CalleeExits,
            );
            if !numeric || budget.expired() {
                return (proofs, None);
            }
            let missing = annotations
                .by_header
                .keys()
                .any(|h| !proofs.get(h).is_some_and(|s| s.invariant && !s.refuted));
            if !missing
                && !graph
                    .cfg
                    .body()
                    .args_iter()
                    .any(|arg| graph.cfg.body().local_decls[arg].ty.is_raw_ptr())
            {
                return (proofs, None);
            }
            let Some(incoming) = self.incoming_states(entry, budget) else {
                return (proofs, None);
            };
            if incoming.is_empty() {
                self.refuted_entries.insert(entry);
                rap_debug!(
                    "[rapx::verify] {} refuted every incoming path to {} at entry {entry}",
                    tcx.def_path_str(self.call_index.blocks()[0].0),
                    tcx.def_path_str(def_id)
                );
                return (proofs, None);
            }
            let proofs = if missing
                && let Some(contextual) =
                    prove_in_context(graph, &annotations.by_header, &incoming, self.limit, budget)
            {
                rap_debug!(
                    "[rapx::verify] {} -> {} (entry {entry}): proved numeric loop invariants in caller context",
                    tcx.def_path_str(self.call_index.blocks()[0].0),
                    tcx.def_path_str(def_id),
                );
                contextual
            } else {
                proofs
            };
            let window = LoopPlan::window_exits(
                graph,
                &annotations.by_header,
                &proofs,
                &incoming,
                self.limit,
                budget,
            );
            let plan = window.or_else(|| {
                LoopPlan::element_cycle_exits(
                    graph,
                    &annotations.by_header,
                    &proofs,
                    &incoming,
                    self.limit,
                    budget,
                )
            });
            (proofs, plan)
        });
        if let Some((cfg, plan)) = permutation {
            rap_debug!(
                "[rapx::verify] {} -> {} (entry {entry}): proved range permutation on all normal exits",
                tcx.def_path_str(self.call_index.blocks()[0].0),
                tcx.def_path_str(def_id)
            );
            return Some((Some(cfg), plan));
        }
        let (abstract_graph, mut plan) =
            LoopPlan::prepare_exits(graph, &annotations.by_header, &proofs, None).map_or_else(
                || (None, LoopPlan::default()),
                |(graph, plan)| (Some(graph), plan),
            );
        if generalized_length && abstract_graph.is_none() {
            return self.prove_callee_exits(entry, graph, false);
        }
        plan.exact_ranges.extend(exact_ranges(&proofs));
        Some((abstract_graph, plan))
    }
}

/// One bounded execution trace from function entry to a checkpoint,
/// represented as an ordered sequence of MIR basic blocks.
///
/// Built by the [`BackwardSlicer`](super::slicer::BackwardSlicer) from the
/// [`PathTree`] produced by [`PathInliner`].
///
/// The VM checks whether each composed path is reachable.
#[derive(Clone, Debug)]
pub(crate) struct Path {
    /// The [`CheckpointLocation`] (function + basic block) reached by this path.
    pub target: CheckpointLocation,
    /// Ordered global block numbers from function entry to `target`.
    pub blocks: Vec<usize>,
}

/// Render caller-local MIR blocks. Inlined callees have their own block
/// numbers and cleanup flags, so filter them before consulting the body.
pub(super) fn describe_caller_path(
    tree: &PathTree,
    caller: DefId,
    body: &Body<'_>,
    blocks: &[usize],
    induction_header: Option<BasicBlock>,
) -> String {
    use std::fmt::Write as _;

    let mut path = String::from("[");
    let mut in_iteration = false;
    for &global in blocks {
        let (def_id, local) = tree.block_fn_of(global).unwrap_or((caller, global));
        if def_id != caller {
            continue;
        }
        let block = BasicBlock::from_usize(local);
        if path.len() > 1 {
            path.push_str(", ");
        }
        if !in_iteration && induction_header == Some(block) {
            path.push('(');
            in_iteration = true;
        }
        write!(path, "{local}").unwrap();
        if body
            .basic_blocks
            .get(block)
            .is_some_and(|data| data.is_cleanup)
        {
            path.push('*');
        }
    }
    if in_iteration {
        path.push(')');
    }
    path.push(']');
    path
}
