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

pub(crate) use call_index::EntryBodies;

use crate::compat::MirTerminatorExt as _;
use rustc_hir::def_id::DefId;
use rustc_middle::{
    mir::{BasicBlock, Body, TerminatorKind},
    ty::{GenericArgKind, TyCtxt, TypeVisitableExt},
};

use self::call_index::CallSiteIndex;
use crate::analysis::path::{
    PathTree,
    graph::{PathEnumerator, PathGraph},
};
use crate::compat::{FxHashMap, FxHashSet};
use crate::limit::TargetTimeBudget;
use std::collections::VecDeque;
use std::rc::Rc;

use crate::contract::loop_annotations::{self, LoopAnnotations};
use crate::verify::{
    checkpoint::{Checkpoint, CheckpointLocation},
    config::{PostfixRepeat, VerifyConfig},
    loops::contract::{LoopPlan, LoopProofStatuses, prove_loop_contracts},
};
use crate::vm::solver::with_solver_context;

/// Instantiated MIR bodies for direct generic callees.
pub(crate) type CalleeBodies<'tcx> = FxHashMap<DefId, &'tcx Body<'tcx>>;

/// Entry-local paths and truncation flags for one fixed body and repeat limit.
type CalleePathCache<'tcx> = FxHashMap<(usize, bool), CalleePaths<'tcx>>;

struct CalleePaths<'tcx> {
    paths: Rc<Vec<Vec<usize>>>,
    truncated: bool,
    loop_bounded: bool,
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
            budget,
            caller_graph,
            call_index,
            callee_bodies,
            entry_bodies,
            callee_paths: CalleePathCache::default(),
        }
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
        loop_checkpoint: Option<(&Checkpoint<'tcx>, super::loops::contract::LoopCheckpoint)>,
    ) -> (
        PathTree,
        CalleeBodies<'tcx>,
        EntryBodies<'tcx>,
        LoopPlan<'tcx>,
    ) {
        let (graph, mut plan) = terminal_target
            .filter(|_| matches!(self.config.postfix_repeat, PostfixRepeat::Auto))
            .and_then(|target| {
                LoopPlan::prepare(
                    &self.caller_graph,
                    annotations,
                    proofs,
                    target,
                    loop_checkpoint,
                )
            })
            .map_or_else(
                || (None, LoopPlan::default()),
                |(graph, plan)| (Some(graph), plan),
            );
        let summarize_callees = matches!(self.config.postfix_repeat, PostfixRepeat::Auto);
        let tree = self.extract_paths(
            checkpoints,
            terminal_target,
            graph.as_ref(),
            &plan,
            summarize_callees,
        );
        if summarize_callees {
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
        let caller_paths = PathEnumerator::new(
            abstract_graph.unwrap_or(&self.caller_graph),
            abstract_graph.is_some(),
        )
        .with_path_limit(self.config.path_limit())
        .with_time_budget(self.budget)
        .with_coverage_targets(coverage_targets)
        .with_terminal_target(terminal_target)
        .enumerate_paths_from(plan.entry_block(), self.allow_repeat);
        if self.budget.is_some_and(TargetTimeBudget::expired) {
            let mut tree = PathTree::new();
            tree.mark_truncated();
            return tree;
        }
        let mut tree = PathComposer::new(
            &self.call_index,
            self.allow_repeat,
            self.config.path_limit(),
            &mut self.callee_paths,
            self.budget,
            summarize_callees,
        )
        .compose(&caller_paths, plan);
        if !self.budget.is_some_and(TargetTimeBudget::expired) {
            self.call_index.attach_metadata(&mut tree);
        }
        tree
    }
}

struct PathComposer<'g, 'tcx> {
    call_index: &'g CallSiteIndex<'tcx>,
    allow_repeat: usize,
    limit: usize,
    cache: &'g mut CalleePathCache<'tcx>,
    truncated: bool,
    loop_bounded: bool,
    budget: Option<TargetTimeBudget>,
    summarize_callees: bool,
}

impl<'g, 'tcx> PathComposer<'g, 'tcx> {
    fn new(
        call_index: &'g CallSiteIndex<'tcx>,
        allow_repeat: usize,
        path_limit: usize,
        cache: &'g mut CalleePathCache<'tcx>,
        budget: Option<TargetTimeBudget>,
        summarize_callees: bool,
    ) -> Self {
        Self {
            call_index,
            allow_repeat,
            limit: path_limit,
            cache,
            truncated: false,
            loop_bounded: false,
            budget,
            summarize_callees,
        }
    }

    fn compose(mut self, caller_paths: &PathTree, plan: &LoopPlan<'_>) -> PathTree {
        if self.call_index.entries.is_empty() {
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
            let mut paths = VecDeque::from(self.expand(&path, plan));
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
        result
    }

    fn expand(&mut self, path: &[usize], plan: &LoopPlan<'_>) -> Vec<Vec<usize>> {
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
            let Some(entries) = self.call_index.entries.get(&block).cloned() else {
                continue;
            };
            if path.get(position + 1).copied() != self.call_index.normal_successor(block) {
                continue;
            }
            let choices = entries
                .into_iter()
                .map(|entry| self.callee_paths(entry))
                .collect::<Vec<_>>();
            let mut next_paths = Vec::new();
            'prefixes: for prefix in &paths {
                for group in &choices {
                    for choice in group.iter() {
                        if next_paths.len() >= self.limit {
                            self.truncated = true;
                            break 'prefixes;
                        }
                        let mut full = prefix.clone();
                        full.extend(choice);
                        next_paths.push(full);
                    }
                }
            }
            paths = next_paths;
            if paths.is_empty() {
                break;
            }
        }
        paths
    }

    fn callee_paths(&mut self, entry: usize) -> Rc<Vec<Vec<usize>>> {
        let key = (entry, self.summarize_callees);
        if let Some(cached) = self.cache.get(&key) {
            self.truncated |= cached.truncated;
            self.loop_bounded |= cached.loop_bounded;
            return Rc::clone(&cached.paths);
        }
        // Cache this callee's limits independently of earlier caller paths.
        let previous_truncated = std::mem::take(&mut self.truncated);
        let previous_loop_bound = std::mem::take(&mut self.loop_bounded);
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
            self.prove_callee_exits(entry, &local_graph)
        } else {
            None
        }
        .map_or_else(
            || (None, LoopPlan::default()),
            |(graph, plan)| (Some(graph), plan),
        );
        loop_plan.exits = loop_plan
            .exits
            .into_iter()
            .map(|((from, to), mut step)| {
                step.frame_entry = entry;
                ((entry + from, entry + to), step)
            })
            .collect();
        let local_paths = PathEnumerator::new(
            abstract_graph.as_ref().unwrap_or(&local_graph),
            abstract_graph.is_some(),
        )
        .with_path_limit(self.limit)
        .with_time_budget(self.budget)
        .enumerate_paths_repeat(self.allow_repeat);
        self.truncated |= local_paths.is_truncated();
        self.loop_bounded |= local_paths.is_loop_bounded();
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
            ));
            if result.len() > self.limit {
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
                loop_plan,
            },
        );
        self.truncated |= previous_truncated;
        self.loop_bounded |= previous_loop_bound;
        result
    }

    fn prove_callee_exits(
        &self,
        entry: usize,
        graph: &PathGraph<'tcx>,
    ) -> Option<(PathGraph<'tcx>, LoopPlan<'tcx>)> {
        let budget = self.budget.filter(|budget| !budget.expired())?;
        let tcx = graph.tcx();
        let mut annotations = loop_annotations::collect(tcx, graph.def_id());
        if !annotations.errors.is_empty() || annotations.by_header.is_empty() {
            return None;
        }
        let body = if self.call_index.has_body_override(entry) {
            let instance = self.call_index.instance_at(entry)?;
            if instance.args.has_param() {
                return None;
            }
            for (index, arg) in instance.args.iter().enumerate() {
                if let GenericArgKind::Const(value) = arg.kind() {
                    let length = usize::try_from(value.try_to_target_usize(tcx)?).ok()?;
                    for clause in annotations.by_header.values_mut().flatten() {
                        clause.bind_length(index as u32, length);
                    }
                }
            }
            Some(&*tcx.arena.alloc(graph.cfg.body().clone()))
        } else {
            None
        };
        // These summaries must hold independently of the caller's assumptions.
        let (_, proofs) = with_solver_context(Some(crate::limit::Z3_TIMEOUT_MS), || {
            prove_loop_contracts(graph, body, &annotations.by_header, &[], self.limit, budget)
        });
        LoopPlan::prepare_exits(graph, &annotations.by_header, &proofs, None)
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

impl Path {
    /// Render only the caller's local blocks, excluding inlined callee blocks.
    pub(crate) fn describe_caller_indices(&self, tree: &PathTree) -> String {
        format!(
            "{:?}",
            caller_blocks(tree, self.target.caller, self.blocks.iter().copied())
        )
    }
}

/// Map composed-tree block numbers back to local blocks of `caller`.
pub(crate) fn caller_blocks(
    tree: &PathTree,
    caller: DefId,
    blocks: impl IntoIterator<Item = usize>,
) -> Vec<usize> {
    blocks
        .into_iter()
        .filter_map(|global| {
            let (def_id, local) = tree.block_fn_of(global).unwrap_or((caller, global));
            (def_id == caller).then_some(local)
        })
        .collect()
}
