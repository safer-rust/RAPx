//! Path-sensitive verification for one function.
//!
//! Extract paths, slice retained MIR, and check checkpoints, invariants, and postconditions.

use crate::contract::MirBase as _;
use crate::proof::loops::{LoopCheckpoint, LoopProofStatuses};
use crate::solver::with_solver_context;
use crate::verify::replay::VmCache;

mod proof;
mod range;
mod receiver;
mod shared_slice;
pub(super) use shared_slice::preserved_exit_invariants;

use crate::compat::MirTerminatorExt as _;
use std::rc::Rc;

use indexmap::IndexMap;
use rustc_hir::def_id::DefId;
use rustc_middle::{
    mir::{BasicBlock, Local, Location, Operand, Rvalue, StatementKind, TerminatorKind},
    ty::{TyCtxt, TyKind},
};

use crate::analysis::path::PathTree;
use crate::compat::{FxHashMap, FxHashSet};
use crate::contract::{ContractExpr, Property, PropertyArg, PropertyKind, registry::EnsuresClause};
use crate::util::{
    fn_info::{FnKind, get_type},
    mir_utils::{collect_return_block_indices, is_return_block},
};

use super::{
    TargetTimeBudget,
    checkpoint::{Checkpoint, CheckpointKind, CheckpointLocation},
    config::{PostfixRepeat, VerifyConfig},
    path::PathInliner,
    report::{
        CheckResult, ExitKind, Obligation, PropertyCheckResult, UnknownReason, VerificationLimits,
    },
    slicer::BackwardSlicer,
    target::FunctionTarget,
};

/// Verifies one function at a selected path repetition limit.
///
/// Borrows the collected target and owns the extracted paths and backward
/// slicer. Checks unsafe checkpoints, invariants, and postconditions.
///
/// # Agent Rules
/// Do not add new fields without human approval.
pub(crate) struct FunctionVerifier<'target, 'tcx> {
    /// Compiler context for type and MIR queries.
    tcx: TyCtxt<'tcx>,
    /// Collected checkpoints, contracts, and invariants for this function.
    target: &'target FunctionTarget<'tcx>,
    /// Paths through the function and expanded callees for this verification run.
    path_tree: PathTree,
    /// Backward slicer shared by all property checks.
    slicer: BackwardSlicer<'tcx>,
}

impl<'target, 'tcx> FunctionVerifier<'target, 'tcx> {
    /// Coverage limits reached while extracting this function's paths.
    pub(crate) fn limits(&self) -> VerificationLimits {
        VerificationLimits {
            path_limited: self.path_tree.is_truncated(),
            loop_bounded: self.path_tree.is_loop_bounded(),
            mono_limited: self.path_tree.is_trait_impl_limited(),
            assumed_loop_contract: self.slicer.assumes_loop_contract(),
            ..VerificationLimits::default()
        }
    }

    /// Build paths covering all checkpoints.
    pub(crate) fn new(
        tcx: TyCtxt<'tcx>,
        target: &'target FunctionTarget<'tcx>,
        allow_repeat: usize,
        config: Rc<VerifyConfig>,
        budget: TargetTimeBudget,
        proofs: &LoopProofStatuses,
    ) -> Self {
        let mut inliner = PathInliner::new_with_body(
            tcx,
            config,
            target.def_id,
            allow_repeat,
            target.body,
            target.callee_bodies.clone(),
            Some(budget),
        );
        Self::from_inliner(tcx, target, None, &mut inliner, proofs)
    }

    fn from_inliner(
        tcx: TyCtxt<'tcx>,
        target: &'target FunctionTarget<'tcx>,
        checkpoint: Option<&Checkpoint<'tcx>>,
        inliner: &mut PathInliner<'tcx>,
        proofs: &LoopProofStatuses,
    ) -> Self {
        let locations = checkpoint.map_or_else(
            || {
                target
                    .all_checkpoints()
                    .map(Checkpoint::location)
                    .collect::<Vec<_>>()
            },
            |checkpoint| vec![checkpoint.location()],
        );
        let terminal_target = checkpoint
            .filter(|checkpoint| {
                !target
                    .properties_for_callsite(checkpoint)
                    .iter()
                    .any(|property| property.contains_kind(PropertyKind::Alias))
            })
            .map(|checkpoint| checkpoint.block.as_usize());
        let loop_checkpoint = checkpoint.and_then(|checkpoint| {
            if checkpoint.kind == CheckpointKind::RawPtrDeref
                && checkpoint.is_mut_ref
                && proofs.values().any(|proof| {
                    proof.reference_array_return.and_then(|result| result.borrow)
                        == Some(Location {
                            block: checkpoint.block,
                            statement_index: checkpoint.stmt_index,
                        })
                })
            {
                return Some((checkpoint, LoopCheckpoint::ReferenceArrayBorrow));
            }
            let properties = target.properties_for_callsite(checkpoint);
            if matches!(properties, [property] if shared_slice::slice_index_premise(property)) {
                return Some((checkpoint, LoopCheckpoint::SliceBounds));
            }
            if matches!(properties, [property] if property.kind() == Some(PropertyKind::ValidNum)
                && matches!(property.args(), [PropertyArg::Predicates(predicates)] if predicates.iter().all(|predicate| {
                    [&predicate.lhs, &predicate.rhs].iter().all(|expr| match expr {
                        ContractExpr::Const(_) => true,
                        ContractExpr::Place(_) => shared_slice::is_argument(expr, 0),
                        _ => false,
                    })
                })))
                && checkpoint.kind == CheckpointKind::UnsafeCall
                && matches!(checkpoint.args.as_slice(), [arg] if arg.ty(&target.body.unwrap_or_else(|| tcx.optimized_mir(target.def_id)).local_decls, tcx).is_bool()
                    && arg.place().is_none_or(|place| place.as_local().is_some()))
            {
                return Some((checkpoint, LoopCheckpoint::Numeric));
            }
            (!properties.is_empty() && properties.iter().all(|property| {
                matches!(property.kind(), Some(PropertyKind::ValidNum | PropertyKind::Init))
            })).then_some((checkpoint, LoopCheckpoint::Scalar))
        });
        let (path_tree, callee_bodies, entry_bodies, loop_plan) = inliner.run_with_bodies(
            &locations,
            terminal_target,
            &target.loop_annotations,
            proofs,
            loop_checkpoint,
        );
        Self {
            tcx,
            target,
            path_tree,
            slicer: BackwardSlicer::new(
                tcx,
                target.def_id,
                target.body,
                callee_bodies,
                entry_bodies,
            )
            .with_loop_plan(loop_plan),
        }
    }

    /// Enumerate and check paths independently for each unsafe operation.
    pub(crate) fn verify_checkpoints(
        tcx: TyCtxt<'tcx>,
        target: &'target FunctionTarget<'tcx>,
        graph: Option<&crate::analysis::path::graph::PathGraph<'tcx>>,
        allow_repeat: usize,
        config: Rc<VerifyConfig>,
        cache: &mut VmCache<'tcx>,
        progress: &super::progress::VerifyProgress,
    ) -> (Vec<PropertyCheckResult<'tcx>>, VerificationLimits, bool) {
        let mut results = Vec::new();
        let mut limits = VerificationLimits::default();
        let mut inliner = None;
        // Induction can replace unrolling only for the checkpoints it covers.
        let induction = if matches!(config.postfix_repeat, PostfixRepeat::Auto) {
            cache.loop_proofs.iter().find_map(|(&header, proof)| {
                let (checks, latch) = proof.checkpoint_induction.as_ref()?;
                target
                    .all_checkpoints()
                    .all(|cp| checks.contains(&cp.block))
                    .then_some((header, *latch))
            })
        } else {
            None
        };
        let mut used_loop_proof = induction.is_some();
        let checkpoint_count = target.all_checkpoints().count();
        for (checkpoint_index, checkpoint) in target.all_checkpoints().enumerate() {
            if cache.budget.expired() {
                break;
            }
            if target.properties_for_callsite(checkpoint).is_empty()
                && !(checkpoint.kind == CheckpointKind::UnsafeCall && checkpoint.callee.is_none())
            {
                continue;
            }
            progress.set_phase(format!(
                "checkpoint {}/{} (bb{}, repeat depth {allow_repeat})",
                checkpoint_index + 1,
                checkpoint_count,
                checkpoint.block.as_usize(),
            ));
            let inliner = inliner.get_or_insert_with(|| {
                let mut paths = graph.map_or_else(
                    || {
                        PathInliner::new_with_body(
                            tcx,
                            Rc::clone(&config),
                            target.def_id,
                            allow_repeat,
                            target.body,
                            target.callee_bodies.clone(),
                            Some(cache.budget),
                        )
                    },
                    |graph| {
                        PathInliner::new_with_graph(
                            tcx,
                            Rc::clone(&config),
                            target.def_id,
                            allow_repeat,
                            target.body,
                            target.callee_bodies.clone(),
                            Some(cache.budget),
                            graph.clone(),
                        )
                    },
                );
                if let Some((_, latch)) = induction {
                    paths.stop_at_backedges(&[latch]);
                }
                paths
            });
            if cache.budget.expired() {
                break;
            }
            let verifier =
                Self::from_inliner(tcx, target, Some(checkpoint), inliner, &cache.loop_proofs);
            if cache.budget.expired() {
                limits.merge(verifier.limits());
                break;
            }
            let first = results.len();
            verifier.verify_checkpoint(
                cache,
                checkpoint,
                checkpoint_index,
                induction.map(|(header, _)| header),
                &mut results,
            );
            let checkpoint_results = &results[first..];
            let uses_proved_contract = verifier.slicer.uses_proved_loop_contract();
            let incomplete_loop_proof = uses_proved_contract
                && (checkpoint_results.is_empty()
                    || checkpoint_results
                        .iter()
                        .any(|result| !result.result.is_proved()));
            let invalid_exchange = checkpoint_results
                .iter()
                .any(|result| Self::needs_exchange_fallback(&result.result));
            if matches!(config.postfix_repeat, PostfixRepeat::Auto)
                && !cache.budget.expired()
                && !checkpoint_results
                    .iter()
                    .any(|result| result.result == CheckResult::Failed)
                && (incomplete_loop_proof || invalid_exchange)
            {
                let mut bounded = (*config).clone();
                bounded.postfix_repeat = PostfixRepeat::Fixed(allow_repeat);
                let bounded = Rc::new(bounded);
                let mut fallback = graph.map_or_else(
                    || {
                        PathInliner::new_with_body(
                            tcx,
                            Rc::clone(&bounded),
                            target.def_id,
                            allow_repeat,
                            target.body,
                            target.callee_bodies.clone(),
                            Some(cache.budget),
                        )
                    },
                    |graph| {
                        PathInliner::new_with_graph(
                            tcx,
                            Rc::clone(&bounded),
                            target.def_id,
                            allow_repeat,
                            target.body,
                            target.callee_bodies.clone(),
                            Some(cache.budget),
                            graph.clone(),
                        )
                    },
                );
                let fallback = Self::from_inliner(
                    tcx,
                    target,
                    Some(checkpoint),
                    &mut fallback,
                    &cache.loop_proofs,
                );
                let mut fallback_results = Vec::new();
                fallback.verify_checkpoint(
                    cache,
                    checkpoint,
                    checkpoint_index,
                    None,
                    &mut fallback_results,
                );
                let fallback_limits = fallback.limits();
                let fallback_found_failure = fallback_results
                    .iter()
                    .any(|result| result.result == CheckResult::Failed);
                // An intervening write invalidates the exchange summary. Use
                // the replay and report its bounds in that case. Otherwise
                // partial successes cannot supersede an unresolved proof.
                if fallback_results.is_empty()
                    || (!checkpoint_results.is_empty()
                        && (cache.budget.expired()
                            || (!invalid_exchange && fallback_limits.has_coverage_limit()))
                        && !fallback_found_failure)
                {
                    limits.merge(verifier.limits());
                } else {
                    results.truncate(first);
                    results.extend(fallback_results);
                    limits.merge(fallback_limits);
                }
            } else {
                used_loop_proof |= uses_proved_contract;
                if let Some((header, _)) = induction
                    && checkpoint_results
                        .iter()
                        .all(|result| result.result.is_proved())
                {
                    let suffix = format!(" (loop induction at {header:?})");
                    for result in &mut results[first..] {
                        result.path_desc.push_str(&suffix);
                    }
                }
                limits.merge(verifier.limits());
            }
        }
        limits.assumed_loop_contract |= cache.assumed_range_invariant;
        let complete = used_loop_proof
            && !limits.has_coverage_limit()
            && !limits.assumed_loop_contract
            && !results.is_empty()
            && results.iter().all(|result| result.result.is_proved());
        (results, limits, complete)
    }

    pub(super) fn needs_exchange_fallback(result: &CheckResult) -> bool {
        fn unsupported(reason: &UnknownReason) -> bool {
            match reason {
                UnknownReason::UnsupportedEffect(messages) => messages
                    .iter()
                    .any(|message| message.contains("mem exchange ")),
                UnknownReason::Multiple(reasons) => reasons.iter().any(unsupported),
                _ => false,
            }
        }
        matches!(result, CheckResult::Unknown(reason) if unsupported(reason))
    }

    /// Append a checkpoint's property results or an unresolved-call UNKNOWN.
    fn verify_checkpoint(
        &self,
        cache: &mut VmCache<'tcx>,
        checkpoint: &Checkpoint<'tcx>,
        checkpoint_index: usize,
        induction_header: Option<BasicBlock>,
        results: &mut Vec<PropertyCheckResult<'tcx>>,
    ) {
        let properties = self.target.properties_for_callsite(checkpoint);
        let is_cleanup =
            self.slicer.body_for(checkpoint.caller).basic_blocks[checkpoint.block].is_cleanup;
        let unresolved_call = checkpoint.kind == CheckpointKind::UnsafeCall
            && checkpoint.callee.is_none()
            && properties.is_empty();
        if unresolved_call {
            results.push(PropertyCheckResult {
                checkpoint: checkpoint.location(),
                is_cleanup,
                checkpoint_index,
                property: Property::new_simple(crate::contract::PropertyKind::Unknown),
                result: CheckResult::Unknown(UnknownReason::UnresolvedUnsafeCall),
                path_desc: String::new(),
                obligation: Obligation::Checkpoint(
                    checkpoint.callee_name(self.tcx),
                    checkpoint.callee,
                ),
            });
            return;
        }
        let array_init_proved = checkpoint.kind == CheckpointKind::UnsafeCall
            && checkpoint.caller == self.target.def_id
            && matches!(properties, [property] if property.kind() == Some(PropertyKind::Init))
            && cache
                .loop_proofs
                .values()
                .any(|proof| proof.initialized_array_at == Some(checkpoint.block));
        let path_results = if array_init_proved {
            vec![(
                "proved loop initialization".into(),
                0,
                CheckResult::ProvedByRule,
            )]
        } else {
            self.check_checkpoint_properties(cache, checkpoint, properties, induction_header)
        };
        let invalid_contract = checkpoint
            .callee
            .and_then(|callee| self.target.callee_requires.get(&callee))
            .filter(|contract| !contract.diagnostics.is_empty())
            .map(|contract| {
                UnknownReason::MissingContract(
                    contract
                        .diagnostics
                        .iter()
                        .map(|diagnostic| diagnostic.display(self.tcx))
                        .collect::<Vec<_>>()
                        .join(", "),
                )
            });
        for (path_desc, property_index, result) in path_results {
            let property = &properties[property_index];
            let result = match (result, &invalid_contract) {
                (CheckResult::Unknown(reason), Some(diagnostic))
                    if property.kind() == Some(PropertyKind::Unknown) =>
                {
                    let reason = match reason {
                        UnknownReason::MissingContract(_) => diagnostic.clone(),
                        other => other.merge(diagnostic.clone()),
                    };
                    CheckResult::Unknown(reason)
                }
                (result, _) => result,
            };
            results.push(PropertyCheckResult {
                checkpoint: checkpoint.location(),
                is_cleanup,
                checkpoint_index,
                property: property.clone(),
                result,
                path_desc,
                obligation: Obligation::Checkpoint(
                    checkpoint.callee_name(self.tcx),
                    checkpoint.callee,
                ),
            });
        }
    }

    /// Recheck all collected invariants at exits.
    pub(crate) fn verify_invariants(
        &self,
        budget: TargetTimeBudget,
    ) -> Vec<PropertyCheckResult<'tcx>> {
        let is_constructor = get_type(self.tcx, self.target.def_id) == FnKind::Constructor;
        let entry_facts: Vec<Property<'tcx>> = self
            .target
            .caller_requires
            .iter()
            .filter(|c| !matches!(c.kind(), Some(PropertyKind::Unknown)))
            .cloned()
            .collect();
        self.check_exit_properties(
            &self.target.invariants,
            &entry_facts,
            !is_constructor,
            ExitKind::Invariant,
            budget,
        )
    }

    /// Check `ensures` clauses at normal return blocks using entry requirements.
    /// A clause also assumes its premise at entry, since callers only rely on
    /// it after proving the premise. Clauses with the same premise are checked
    /// together, as they share entry facts.
    pub(crate) fn verify_postconditions(
        &self,
        clauses: &[EnsuresClause<'tcx>],
        budget: TargetTimeBudget,
    ) -> Vec<PropertyCheckResult<'tcx>> {
        let mut groups: Vec<(&[Property<'tcx>], Vec<Property<'tcx>>)> = Vec::new();
        for clause in clauses {
            match groups
                .iter_mut()
                .find(|(premise, _)| *premise == clause.site.premise.as_slice())
            {
                Some((_, ensures)) => ensures.extend(clause.properties.iter().cloned()),
                None => groups.push((&clause.site.premise, clause.properties.clone())),
            }
        }
        let mut results = Vec::new();
        for (premise, ensures) in groups {
            if budget.expired() {
                break;
            }
            let entry_facts: Vec<Property<'tcx>> = self
                .target
                .caller_requires
                .iter()
                .chain(premise)
                .filter(|property| !matches!(property.kind(), Some(PropertyKind::Unknown)))
                .cloned()
                .collect();
            results.extend(self.check_exit_properties(
                &ensures,
                &entry_facts,
                false,
                ExitKind::Postcondition,
                budget,
            ));
        }
        results
    }

    /// Check exit properties together when they share the same eligible paths.
    fn check_exit_properties(
        &self,
        invariants: &[Property<'tcx>],
        entry_facts: &[Property<'tcx>],
        check_unwind: bool,
        kind: ExitKind,
        budget: TargetTimeBudget,
    ) -> Vec<PropertyCheckResult<'tcx>> {
        let mut results = Vec::new();
        if budget.expired() {
            return results;
        }
        with_solver_context(Some(crate::limit::Z3_TIMEOUT_MS), || {
            let mut cache = VmCache::new(self.tcx, self.target.def_id, self.target.body, budget);
            for (checkpoint, tree) in self.build_exit_trees(check_unwind) {
                if budget.expired() {
                    break;
                }
                let all_paths = tree.to_vecs();
                let path_indices: FxHashMap<_, _> = all_paths
                    .iter()
                    .cloned()
                    .enumerate()
                    .map(|(index, path)| (path, index))
                    .collect();
                let mut goals_by_path = vec![None; all_paths.len()];
                let mut properties_by_path = Vec::with_capacity(all_paths.len());
                // Return-value properties apply only to normal returns. Other
                // exits can still carry obligations on the receiver or arguments.
                let is_return = is_return_block(self.tcx, self.target.def_id, checkpoint.block);
                let eligible: Vec<_> = invariants
                    .iter()
                    .enumerate()
                    .filter_map(|(index, invariant)| {
                        (is_return || !targets_return_value(invariant)).then_some(index)
                    })
                    .collect();
                let stable: Vec<_> = invariants
                    .iter()
                    .map(|invariant| {
                        kind == ExitKind::Invariant
                            && entry_facts.contains(invariant)
                            && (is_preserved_slice_ref_invariant(
                                self.tcx,
                                self.target.def_id,
                                invariant,
                            ) || proof::preserves_pointer_query(
                                self.tcx,
                                self.target.def_id,
                                invariant,
                                entry_facts,
                                budget,
                            ))
                    })
                    .collect();
                let mut groups: IndexMap<Vec<usize>, FxHashSet<Vec<usize>>> = IndexMap::new();
                for path in &all_paths {
                    if budget.expired() {
                        return results;
                    }
                    let indices: Vec<_> = eligible
                        .iter()
                        .copied()
                        .filter(|&index| {
                            kind != ExitKind::Invariant
                                || type_invariant_subject(&invariants[index]).is_none_or(|local| {
                                    type_invariant_subject_live(
                                        self.tcx,
                                        self.target.def_id,
                                        &tree,
                                        path,
                                        local,
                                    )
                                })
                        })
                        .collect();
                    if !indices.is_empty() {
                        groups
                            .entry(indices.clone())
                            .or_default()
                            .insert(path.clone());
                    }
                    properties_by_path.push(indices);
                }
                for (indices, paths) in groups {
                    if budget.expired() {
                        return results;
                    }
                    let selected: Vec<_> = indices
                        .iter()
                        .copied()
                        .filter(|&index| !stable[index])
                        .collect();
                    if selected.is_empty() {
                        continue;
                    }
                    let check_tree = tree.filter_paths(|path| paths.contains(path));
                    let properties: Vec<_> =
                        selected.iter().map(|&index| &invariants[index]).collect();
                    let goals = self.slicer.visit_exit_properties(
                        &check_tree,
                        checkpoint.block.as_usize(),
                        self.target.def_id,
                        checkpoint,
                        &properties,
                        budget,
                    );
                    if budget.expired() {
                        return results;
                    }
                    for (path, goal) in check_tree.to_vecs().into_iter().zip(goals) {
                        goals_by_path[path_indices[&path]] = Some(goal);
                    }
                }
                for (path_index, path) in all_paths.iter().enumerate() {
                    if budget.expired() {
                        return results;
                    }
                    let indices = &properties_by_path[path_index];
                    let selected: Vec<_> = indices
                        .iter()
                        .copied()
                        .filter(|&index| !stable[index])
                        .collect();
                    let properties: Vec<_> =
                        selected.iter().map(|&index| &invariants[index]).collect();
                    let checked = goals_by_path[path_index].take().map(|goal| {
                        self.check_exit_goal(
                            &mut cache,
                            &tree,
                            checkpoint,
                            &properties,
                            entry_facts,
                            goal,
                        )
                    });
                    let body = self.slicer.body_for(self.target.def_id);
                    let path_desc = super::path::describe_caller_path(
                        &tree,
                        self.target.def_id,
                        body,
                        path,
                        None,
                    );
                    let mut slot = 0;
                    for &property_index in indices {
                        let result = if stable[property_index] {
                            CheckResult::ProvedByRule
                        } else {
                            let result = checked
                                .as_ref()
                                .and_then(|results| results.get(slot))
                                .cloned();
                            slot += 1;
                            let Some(result) = result else { continue };
                            result
                        };
                        results.push(PropertyCheckResult {
                            checkpoint,
                            is_cleanup: body.basic_blocks[checkpoint.block].is_cleanup,
                            checkpoint_index: checkpoint.block.as_usize(),
                            property: invariants[property_index].clone(),
                            result,
                            path_desc: path_desc.clone(),
                            obligation: Obligation::Exit(kind),
                        });
                    }
                }
            }
            results
        })
    }

    fn build_exit_trees(&self, check_unwind: bool) -> FxHashMap<CheckpointLocation, PathTree> {
        let mut trees_by_checkpoint: FxHashMap<CheckpointLocation, PathTree> = FxHashMap::default();

        if !check_unwind {
            let return_blocks = collect_return_block_indices(self.tcx, self.target.def_id);
            for &return_block in &return_blocks {
                let checkpoint = CheckpointLocation {
                    caller: self.target.def_id,
                    block: return_block,
                };
                let tree = self.path_tree.subtree_to(return_block.as_usize());
                if !tree.is_empty() {
                    trees_by_checkpoint.insert(checkpoint, tree);
                }
            }
        } else {
            let mut exit_blocks: FxHashSet<usize> = FxHashSet::default();
            for path in self.path_tree.to_vecs() {
                if let Some(&last) = path.last() {
                    exit_blocks.insert(last);
                }
            }
            for exit_block in exit_blocks {
                // An inlined callee can end a whole-CFG path. Check exit
                // properties only at the caller's own blocks; its global and
                // local block indices coincide because it is the CFG root.
                let Some((def_id, local)) = self.path_tree.block_fn_of(exit_block) else {
                    continue;
                };
                if def_id != self.target.def_id {
                    continue;
                }
                let checkpoint = CheckpointLocation {
                    caller: self.target.def_id,
                    block: BasicBlock::from_usize(local),
                };
                let tree = self.path_tree.subtree_to(exit_block);
                if !tree.is_empty() {
                    trees_by_checkpoint.insert(checkpoint, tree);
                }
            }
        }

        trees_by_checkpoint
    }
}

/// Any place rooted at `_0` counts, not only the first argument: the
/// `ValidNum` of `[T]` starts with `size_of(T)`.
fn targets_return_value(property: &Property<'_>) -> bool {
    property_roots(property).contains(&Local::from_usize(0))
}

/// Reuse a slice reference's entry `NonNull`, `Align`, or `ValidNum` fact at exits
/// when its MIR local is neither changed nor exposed by address. Memory-state
/// properties such as `Allocated`, `Init`, and `Typed` still need VM checks.
fn is_preserved_slice_ref_invariant(
    tcx: TyCtxt<'_>,
    def_id: DefId,
    property: &Property<'_>,
) -> bool {
    let Some(kind) = property.kind() else {
        return false;
    };
    if !matches!(
        kind,
        PropertyKind::NonNull | PropertyKind::Align | PropertyKind::ValidNum
    ) {
        return false;
    }
    let Some(local) = type_invariant_subject(property) else {
        return false;
    };
    let body = tcx.optimized_mir(def_id);
    if local.as_usize() > body.arg_count {
        return false;
    }
    let TyKind::Ref(_, inner, _) = body.local_decls[local].ty.kind() else {
        return false;
    };
    if !matches!(inner.kind(), TyKind::Slice(_)) {
        return false;
    }
    for block in body.basic_blocks.iter() {
        for statement in &block.statements {
            match &statement.kind {
                StatementKind::Assign(assign) => {
                    let (destination, value) = assign.as_ref();
                    if destination.local == local && destination.projection.is_empty() {
                        return false;
                    }
                    if matches!(value, Rvalue::Ref(_, _, place) | Rvalue::RawPtr(_, place)
                        if place.local == local && place.projection.is_empty())
                    {
                        return false;
                    }
                }
                StatementKind::StorageDead(dead) if *dead == local => return false,
                _ => {}
            }
        }
        match &block.rapx_terminator().kind {
            TerminatorKind::Call { destination, .. }
                if destination.local == local && destination.projection.is_empty() =>
            {
                return false;
            }
            TerminatorKind::InlineAsm { .. } => return false,
            _ => {}
        }
    }
    true
}

fn type_invariant_subject(property: &Property<'_>) -> Option<Local> {
    let roots = property_roots(property);
    if roots.len() == 1 {
        roots
            .into_iter()
            .next()
            .filter(|local| local.as_usize() > 0)
    } else {
        None
    }
}

/// The MIR locals that the places of a property are rooted at.
fn property_roots(property: &Property<'_>) -> FxHashSet<Local> {
    fn collect_expr(expr: &ContractExpr<'_>, roots: &mut FxHashSet<Local>) {
        match expr {
            ContractExpr::Place(place) => {
                roots.insert(place.base.to_local());
            }
            ContractExpr::Len(inner, _) | ContractExpr::IsEmpty(inner, _) => {
                collect_expr(inner, roots);
            }
            ContractExpr::IndexAccess { slice, index } => {
                collect_expr(slice, roots);
                collect_expr(index, roots);
            }
            ContractExpr::Binary { lhs, rhs, .. } => {
                collect_expr(lhs, roots);
                collect_expr(rhs, roots);
            }
            ContractExpr::Unary { expr, .. } => collect_expr(expr, roots),
            ContractExpr::If {
                cond,
                then_expr,
                else_expr,
            } => {
                collect_expr(&cond.lhs, roots);
                collect_expr(&cond.rhs, roots);
                collect_expr(then_expr, roots);
                collect_expr(else_expr, roots);
            }
            _ => {}
        }
    }

    let mut roots = FxHashSet::default();
    for arg in property.args() {
        match arg {
            PropertyArg::Expr(expr) | PropertyArg::ForEach(expr) => collect_expr(expr, &mut roots),
            PropertyArg::Predicates(predicates) => {
                for predicate in predicates {
                    collect_expr(&predicate.lhs, &mut roots);
                    collect_expr(&predicate.rhs, &mut roots);
                }
            }
            _ => {}
        }
    }
    roots
}

fn type_invariant_subject_live(
    tcx: TyCtxt<'_>,
    def_id: DefId,
    tree: &PathTree,
    path: &[usize],
    local: Local,
) -> bool {
    let body = tcx.optimized_mir(def_id);
    let mut live = true;
    for &global_block in path {
        let Some((block_def_id, local_block)) = tree.block_fn_of(global_block) else {
            continue;
        };
        if block_def_id != def_id {
            continue;
        }
        let block = &body.basic_blocks[BasicBlock::from_usize(local_block)];
        for statement in &block.statements {
            match &statement.kind {
                StatementKind::Assign(assign) => {
                    let (destination, value) = &**assign;
                    let moved = match value {
                        Rvalue::Use(Operand::Move(place), _) => {
                            place.local == local && place.projection.is_empty()
                        }
                        Rvalue::Aggregate(_, operands) => operands.iter().any(|operand| {
                            matches!(operand, Operand::Move(place) if place.local == local && place.projection.is_empty())
                        }),
                        _ => false,
                    };
                    if moved {
                        live = false;
                    }
                    if destination.local == local && destination.projection.is_empty() {
                        live = true;
                    }
                }
                StatementKind::StorageDead(dead) | StatementKind::StorageLive(dead)
                    if *dead == local =>
                {
                    live = false;
                }
                _ => {}
            }
        }
        match &block.rapx_terminator().kind {
            TerminatorKind::Call {
                args, destination, ..
            } => {
                if args.iter().any(|arg| {
                    matches!(&arg.node, Operand::Move(place) if place.local == local && place.projection.is_empty())
                }) {
                    live = false;
                }
                if destination.local == local && destination.projection.is_empty() {
                    live = true;
                }
            }
            TerminatorKind::Drop { place, .. }
                if place.local == local && place.projection.is_empty() =>
            {
                live = false;
            }
            _ => {}
        }
    }
    live
}
