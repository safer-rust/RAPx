//! Pointer invariant proof from ordinary MIR replay and a checked write footprint.

use rustc_hir::def_id::DefId;
use rustc_middle::mir::{
    BasicBlock, Body, BorrowKind, CastKind, Local, Location, Operand, Place, ProjectionElem,
    Rvalue, StatementKind, TerminatorKind, visit::Visitor,
};
use rustc_middle::ty::{Mutability, Ty, TyCtxt, TyKind, TypingEnv};
use z3::ast::Bool;

use crate::{
    analysis::dataflow::mir_effects::{
        call_preserves_storage_on_return, drop_preserves_other_storage,
        scalar_call_uses_only_local_storage,
    },
    analysis::path::graph::PathGraph,
    compat::{FxHashSet, MirTerminatorExt as _, typing_env_post_analysis},
    contract::{
        ContractExpr, ContractKind, ContractPlace, ContractProjection, PlaceBase, Property,
        PropertyArg, PropertyKind,
        annotation::{get_struct_invariants_from_annotation, instantiated_invariants},
    },
    def_ids::{
        diagnostic_api,
        lang_api::{self, LangItem},
        other_api, type_ids,
    },
    limit::TargetTimeBudget,
    proof::{
        cache::PropertyCache,
        checker::PropertyChecker,
        query::{PredicateProof, prove_predicate, prove_property},
        replay::ProofGoal,
        result::{CheckResult, UnknownReason},
    },
    util::mir_utils,
    vm::{
        LoopProofTarget, RelevantItem, VmExecutor, query_context::QueryContext,
        session::CleanupPolicy,
    },
};

use super::{
    super::{LocalUse, LoopRegion, footprint_with_reads, scalar_place},
    LoopVerifier, deref_field, entry_paths_to, is_some_payload, link_payload_field,
    reentered_from_outside, unknown,
};

#[derive(Clone, Copy)]
enum BoxOperation {
    Allocate,
    IntoRaw,
    Leak,
    FromRaw,
    Drop,
    PointerView,
    SharedView,
}

struct BackedgeReplay {
    results: Vec<CheckResult>,
    max_backedges: Option<usize>,
}

impl<'tcx> LoopVerifier<'_, 'tcx> {
    /// Rebind simple input-field invariants either to a copied cursor or
    /// to the receiver of a loop-header call. All are conjectures until
    /// replay proves initiation and induction proves preservation.
    pub(super) fn link_candidates(&self, header: BasicBlock) -> Option<Vec<Property<'tcx>>> {
        let body = self.graph.cfg.body();
        let data = &body.basic_blocks[header];
        let tcx = self.graph.tcx();
        let (root, cursor) = match &data.rapx_terminator().kind {
            TerminatorKind::SwitchInt { discr, .. } => {
                let StatementKind::Assign(a) = &data.statements.last()?.kind else {
                    return None;
                };
                let Rvalue::Discriminant(place) = &a.1 else {
                    return None;
                };
                let cursor = place.as_local()?;
                if a.0.as_local()? != discr.place()?.as_local()?
                    || cursor.as_usize() <= body.arg_count
                {
                    return None;
                }
                super::builder::link_target(tcx, body.local_decls[cursor].ty)?;
                let mut inputs = body.basic_blocks.predecessors()[header]
                    .iter()
                    .flat_map(|&bb| &body.basic_blocks[bb].statements)
                    .filter_map(|stmt| {
                        let StatementKind::Assign(copy) = &stmt.kind else {
                            return None;
                        };
                        let Rvalue::Use(Operand::Copy(source), ..) = &copy.1 else {
                            return None;
                        };
                        (copy.0.as_local()? == cursor && source.local.as_usize() <= body.arg_count)
                            .then_some((source.local, deref_field(source)?))
                    });
                let (root, field) = inputs.next()?;
                if inputs.next().is_some() {
                    return None;
                }
                (root, Some((cursor, field)))
            }
            TerminatorKind::Call { args, .. } => {
                let [arg] = args.as_ref() else { return None };
                let tmp = arg.node.place()?.as_local()?;
                let StatementKind::Assign(a) = &data.statements.last()?.kind else {
                    return None;
                };
                let Rvalue::Ref(_, BorrowKind::Mut { .. }, p) = &a.1 else {
                    return None;
                };
                if a.0.as_local()? != tmp || !matches!(&p.projection[..], [ProjectionElem::Deref]) {
                    return None;
                }
                (p.local, None)
            }
            _ => return None,
        };
        let ty = body.local_decls[root].ty;
        if !(1..=body.arg_count).contains(&root.as_usize()) || !ty.is_ref() {
            return None;
        }
        let mut goals = Vec::new();
        for fact in instantiated_invariants(tcx, self.graph.def_id(), ty.peel_refs()) {
            let Property::Atom(mut atom) = fact else {
                continue;
            };
            if atom.contract_kind != ContractKind::Precond
                || !matches!(
                    atom.kind,
                    PropertyKind::Align
                        | PropertyKind::Allocated
                        | PropertyKind::Typed
                        | PropertyKind::Owning
                )
            {
                continue;
            }
            let [PropertyArg::Expr(ContractExpr::Place(p)), rest @ ..] = atom.args.as_mut_slice()
            else {
                continue;
            };
            let Some(index) = link_payload_field(p) else {
                continue;
            };
            if !rest.iter().all(|arg| {
                matches!(
                    arg,
                    PropertyArg::Ty(_) | PropertyArg::Expr(ContractExpr::Const(1))
                )
            }) {
                continue;
            }
            if let Some((cursor, field)) = cursor {
                if index != field {
                    continue;
                }
                p.base = PlaceBase::Local(cursor.as_usize());
                p.projections.remove(0);
            } else {
                super::builder::link_target(
                    tcx,
                    mir_utils::projected_field_ty(tcx, ty, &[index])?,
                )?;
                p.base = PlaceBase::Local(root.as_usize());
            }
            atom.origin = None;
            goals.push(Property::Atom(atom));
        }
        (!goals.is_empty()).then_some(goals)
    }

    pub(super) fn verify_pointer_invariants(
        &mut self,
        target: &LoopProofTarget,
        invariants: &[Property<'tcx>],
        inferred: bool,
    ) -> (bool, Option<usize>) {
        if invariants.is_empty() {
            return (true, None);
        }
        let header = target.header.as_usize();
        let query = QueryContext {
            caller: target.def_id,
            callee: None,
            args: Vec::new(),
            destination: None,
            block: target.header,
            stmt_index: 0,
            is_mut_ref: false,
            operation_name: "loop header".into(),
        };
        let budget = self.cache.budget;
        let incoming = entry_paths_to(self.graph, header, self.path_limit, budget);
        let entries = self.replay_loop_entries(incoming.as_deref());
        let carried_entry_facts: FxHashSet<_> = invariants
            .iter()
            .filter(|property| {
                matches!(
                    property.kind(),
                    Some(PropertyKind::Owning | PropertyKind::Alias)
                ) && self.carries_entry_pointer_fact(incoming.as_deref(), property)
            })
            .collect();
        let closed_pointer_paths = incoming
            .as_ref()
            .is_some_and(|paths| paths.iter().all(|path| self.closed_box_path(path, false)));
        // A relation between pointers can use private heap replay only when
        // every operand of the relation carries its own live Box transfer.
        let private_box_invariants = closed_pointer_paths
            && entries.as_ref().is_ok_and(|states| {
                states.iter().all(|state| {
                    let cache = PropertyCache::default();
                    invariants.iter().all(|property| {
                        if property.kind() == Some(PropertyKind::OwnedList) {
                            return state.owned_list(&query.args, property) == Some(true);
                        }
                        PropertyChecker
                            .is_vacuous_projected_property(state, &query, property, &cache)
                            || property
                                .args()
                                .iter()
                                .take(pointer_target_count(property))
                                .all(|arg| {
                                    arg.expr()
                                        .and_then(|expr| {
                                            state.callsite_contract_operand_value(&query.args, expr)
                                        })
                                        .is_some_and(|value| {
                                            state.has_exclusive_box_transfer(&value)
                                        })
                                })
                    })
                })
            });
        let entry = match &entries {
            Ok(states) => check_pointer_states(
                states,
                &query,
                invariants,
                &carried_entry_facts,
                closed_pointer_paths,
                budget,
            ),
            Err(reason) => vec![unknown(reason); invariants.len()],
        };
        let reentered = reentered_from_outside(self.graph, target.header);
        let preserved = !reentered
            && self.preserves_pointer_invariants(target, invariants, private_box_invariants);
        // The transfer rules and replay must cover the same complete set of backedges.
        let transfer_paths = (!reentered
            && (!preserved || !invariants.iter().all(constant_pointer_extent))
            && entry.iter().any(CheckResult::is_proved))
        .then(|| self.iteration_paths(target.header, &[], None))
        .flatten();
        let mut replayed = None;
        if let (Some(paths), Ok(states)) = (&transfer_paths, entries) {
            replayed = self.replay_pointer_backedges(
                paths,
                states,
                &query,
                invariants,
                closed_pointer_paths,
                private_box_invariants,
            );
        }
        let mut unsupported = None;
        let mut all_proved = true;
        for (index, (property, result)) in invariants.iter().zip(entry).enumerate() {
            let copied_ownership = property.kind() == Some(PropertyKind::Owning)
                && carried_entry_facts.contains(property)
                && transfer_paths
                    .as_ref()
                    .is_some_and(|paths| self.carries_entry_pointer_fact(Some(paths), property));
            let copied_field = result.is_proved()
                && transfer_paths.as_ref().is_some_and(|paths| {
                    !paths.is_empty()
                        && paths.iter().all(|path| {
                            copied_field_invariant(self.graph, path, property).is_some()
                        })
                });
            let preserved_link_alignment = result.is_proved()
                && property.kind() == Some(PropertyKind::Align)
                && transfer_paths.as_ref().is_some_and(|paths| {
                    super::field_bound::preserves_link_alignment(
                        self.graph,
                        property,
                        invariants,
                        paths,
                        self.path_limit,
                        budget,
                    )
                    .is_some()
                });
            let backedge = if replayed
                .as_ref()
                .is_some_and(|replay| replay.results[index] == CheckResult::Failed)
            {
                CheckResult::Failed
            } else if result.is_proved()
                && (copied_ownership
                    || copied_field
                    || preserved_link_alignment
                    || preserved && constant_pointer_extent(property))
            {
                CheckResult::ProvedByRule
            } else {
                replayed.as_ref().map_or_else(
                    || {
                        unsupported
                            .get_or_insert_with(|| self.unproved_backedge(target.header))
                            .clone()
                    },
                    |replay| replay.results[index].clone(),
                )
            };
            all_proved &= result.is_proved() && backedge.is_proved();
            if inferred && !(result.is_proved() && backedge.is_proved()) {
                crate::rap_debug!(
                    "candidate loop {:?} {:?} at {:?}: entry {:?}, backedge {:?}",
                    target.def_id,
                    property.kind(),
                    target.header,
                    result,
                    backedge
                );
                continue;
            }
            self.record(
                target,
                if inferred {
                    "inferred first entry"
                } else {
                    "first entry"
                },
                "incoming paths".into(),
                property,
                result,
            );
            self.record(
                target,
                if inferred {
                    "inferred backedge"
                } else {
                    "backedge"
                },
                if copied_ownership && backedge.is_proved() {
                    "ownership from entry contract"
                } else if copied_field && backedge.is_proved() {
                    "copied field invariant preserved to loop header"
                } else if preserved_link_alignment && backedge.is_proved() {
                    "receiver link alignment preserved by MIR effects"
                } else if replayed.is_some() {
                    "reachable backedges"
                } else {
                    "write footprint"
                }
                .into(),
                property,
                backedge,
            );
        }
        let max_backedges = replayed.and_then(|replay| replay.max_backedges);
        (all_proved, max_backedges.filter(|_| all_proved))
    }

    pub(super) fn replay_loop_entries(
        &mut self,
        incoming: Option<&[Vec<usize>]>,
    ) -> Result<Vec<VmExecutor<'tcx>>, &'static str> {
        let Some(paths) = incoming.filter(|paths| !paths.is_empty()) else {
            return Err("loop proof needs complete entry coverage");
        };
        let budget = self.cache.budget;
        let mut states = Vec::new();
        for path in paths {
            if budget.expired() {
                return Err("loop proof budget expired");
            }
            // VM replay alone cannot establish the effects of opaque calls
            // (notably a destructor writing through a borrowed field).
            let items = if self.closed_box_path(path, false) {
                self.entry_items(path)
            } else {
                self.numeric_entry_items(path)
            }
            .ok_or("loop entry has unsupported control flow or call effects")?;
            let goal = self.cache.states_for(ProofGoal {
                items,
                entry_facts: self.function_requires.to_vec(),
            });
            if goal.is_empty() || budget.expired() {
                return Err("loop proof did not reach the entry");
            }
            states.extend(goal.iter().map(|(state, _)| state.clone()));
            if states.len() > self.path_limit {
                return Err("loop proof exceeded the entry path limit");
            }
        }
        Ok(states)
    }

    /// Transfer a declared pointer fact along a path that writes only locals
    /// and creates no new borrows.
    fn carries_entry_pointer_fact(
        &self,
        incoming: Option<&[Vec<usize>]>,
        property: &Property<'tcx>,
    ) -> bool {
        let (Some(target), Some(kind)) = (property.target_place(), property.kind()) else {
            return false;
        };
        let body = self.graph.cfg.body();
        incoming.is_some_and(|paths| {
            !paths.is_empty()
                && paths.iter().all(|path| {
                    let mut original = target.clone();
                    for &block in path[..path.len() - 1].iter().rev() {
                        let bb = BasicBlock::from_usize(block);
                        let block = &body.basic_blocks[bb];
                        if !matches!(
                            block.rapx_terminator().kind,
                            TerminatorKind::Goto { .. }
                                | TerminatorKind::SwitchInt { .. }
                                | TerminatorKind::Assert { .. }
                        ) {
                            return false;
                        }
                        for (statement_index, statement) in
                            block.statements.iter().enumerate().rev()
                        {
                            match &statement.kind {
                                StatementKind::Assign(assign) => {
                                    let (destination, value) = &**assign;
                                    let Some(local) = destination.as_local() else {
                                        return false;
                                    };
                                    if local.as_usize() <= body.arg_count {
                                        return false;
                                    }
                                    let Rvalue::Use(operand, ..) = value else {
                                        if local != original.base.to_local()
                                            && super::scalar_value(body.local_decls[local].ty)
                                            && super::scalar::private_rvalue(
                                                body,
                                                value,
                                                Location {
                                                    block: bb,
                                                    statement_index,
                                                },
                                            )
                                        {
                                            continue;
                                        }
                                        return false;
                                    };
                                    if let Operand::Move(source) = operand
                                        && (source.local.as_usize() <= body.arg_count
                                            || !source.projection.is_empty()
                                                && !scalar_place(body, source))
                                    {
                                        return false;
                                    }
                                    if original.base.to_local() == local {
                                        let Some(source) =
                                            copied_place_source(body, operand, &original)
                                        else {
                                            return false;
                                        };
                                        original = source;
                                    }
                                }
                                StatementKind::StorageLive(local)
                                | StatementKind::StorageDead(local)
                                    if local.as_usize() > body.arg_count
                                        && *local != original.base.to_local() => {}
                                StatementKind::Nop => {}
                                _ => return false,
                            }
                        }
                    }
                    self.has_entry_pointer_fact(&original, kind)
                })
        })
    }

    fn has_entry_pointer_fact(&self, target: &ContractPlace, kind: PropertyKind) -> bool {
        let body = self.graph.cfg.body();
        let local = target.base.to_local();
        if !(1..=body.arg_count).contains(&local.as_usize()) {
            return false;
        }
        let matches_target = |fact: &Property<'tcx>| {
            (fact.contract_kind() == ContractKind::Precond
                || kind == PropertyKind::Alias && fact.contract_kind() == ContractKind::Hazard)
                && fact.kind() == Some(kind)
                && fact.args().len() == 1
                && fact
                    .target_place()
                    .is_some_and(|place| place.projections == target.projections)
        };
        if self.function_requires.iter().any(|fact| {
            matches_target(fact)
                && fact
                    .target_place()
                    .is_some_and(|place| place.base.to_local() == local)
        }) {
            return true;
        }
        let TyKind::Ref(_, referent, Mutability::Mut) = body.local_decls[local].ty.kind() else {
            return false;
        };
        let Some(adt) = referent.ty_adt_def() else {
            return false;
        };
        // As in target collection, a struct's Alias hazard is checked at
        // the consuming operation. Copying the field cannot discharge it.
        get_struct_invariants_from_annotation(self.graph.tcx(), adt.did())
            .iter()
            .filter_map(Property::strip_hazards)
            .any(|fact| matches_target(&fact))
    }

    /// A heap-changing loop needs every reachable backedge, including
    /// all VM forks. A still-reachable iteration at the limit proves nothing.
    fn replay_pointer_backedges(
        &self,
        paths: &[Vec<usize>],
        entries: Vec<VmExecutor<'tcx>>,
        query: &QueryContext<'tcx>,
        invariants: &[Property<'tcx>],
        closed_pointer_paths: bool,
        private_box_invariants: bool,
    ) -> Option<BackedgeReplay> {
        let body = self.graph.cfg.body();
        let closed_iterations = paths.iter().all(|path| self.closed_box_path(path, false));
        let replay_box_effects = private_box_invariants
            && (closed_iterations || paths.iter().all(|path| self.closed_box_path(path, true)));
        // Ordinary call replay can abstract a return value without proving
        // the heap effect needed to close this loop. Check the effects of
        // Box calls and implicit drops on paths that keep those owners local.
        if !replay_box_effects
            && paths.iter().any(|path| {
                path[..path.len() - 1].iter().any(|&block| {
                    matches!(
                        body.basic_blocks[BasicBlock::from_usize(block)]
                            .rapx_terminator()
                            .kind,
                        TerminatorKind::Call { .. } | TerminatorKind::Drop { .. }
                    )
                })
            })
        {
            return None;
        }
        let iterations: Vec<_> = paths
            .iter()
            .map(|path| self.path_items(path, replay_box_effects))
            .collect::<Option<_>>()?;
        let closed_pointer_paths =
            closed_pointer_paths && (closed_iterations || replay_box_effects);
        let mut remaining = self.path_limit;
        let mut results = vec![CheckResult::ProvedByRule; invariants.len()];
        let carried_entry_facts = FxHashSet::default();
        let budget = self.cache.budget;
        let mut pending: Vec<_> = entries.into_iter().map(|state| (state, 0)).collect();
        let mut max_backedges = 0;
        while let Some((state, backedges)) = pending.pop() {
            if budget.expired() {
                return None;
            }
            let cache = PropertyCache::default();
            match prove_predicate(&state, &Bool::from_bool(true), &cache) {
                PredicateProof::Unreachable => continue,
                PredicateProof::Checked(result) if result.is_proved() => {}
                _ => return None,
            }
            max_backedges = max_backedges.max(backedges);
            for items in &iterations {
                remaining = remaining.checked_sub(1)?;
                let states = self.replay_pointer_iteration(state.clone(), items)?;
                let checked = check_pointer_states(
                    &states,
                    query,
                    invariants,
                    &carried_entry_facts,
                    closed_pointer_paths,
                    budget,
                );
                for (result, next) in results.iter_mut().zip(checked) {
                    *result = result.clone().and(next);
                }
                // One reachable violation refutes induction. No other fact
                // can be certified from the prefix explored so far.
                if results.contains(&CheckResult::Failed) {
                    for result in &mut results {
                        if result.is_proved() {
                            *result = unknown("pointer replay stopped at a refuted invariant");
                        }
                    }
                    return Some(BackedgeReplay {
                        results,
                        max_backedges: None,
                    });
                }
                pending.extend(states.into_iter().map(|state| (state, backedges + 1)));
                if pending.len() > self.path_limit || results.iter().all(|r| !r.is_proved()) {
                    return None;
                }
            }
        }
        Some(BackedgeReplay {
            results,
            max_backedges: replay_box_effects.then_some(max_backedges),
        })
    }

    /// Writes stay in locals and Box payload drops have no external effects.
    /// Reconstruction is allowed only for replay that checks the raw transfer.
    fn closed_box_path(&self, path: &[usize], replay_reconstruction: bool) -> bool {
        let body = self.graph.cfg.body();
        let tcx = self.graph.tcx();
        let env = typing_env_post_analysis(tcx, self.graph.def_id());
        let mut fresh_boxes = FxHashSet::default();
        for &block in &path[..path.len() - 1] {
            let bb = BasicBlock::from_usize(block);
            let block = &body.basic_blocks[bb];
            for statement in &block.statements {
                match &statement.kind {
                    StatementKind::Assign(assign) => {
                        let (destination, value) = &**assign;
                        let Some(local) = destination.as_local() else {
                            return false;
                        };
                        let direct = match value {
                            Rvalue::Use(Operand::Copy(source), ..) if replay_reconstruction => {
                                !source.is_indirect() || deref_field(source).is_some()
                            }
                            Rvalue::Use(operand, ..)
                            | Rvalue::UnaryOp(_, operand)
                            | Rvalue::Cast(CastKind::IntToInt, operand, ..) => {
                                direct_operand(operand)
                            }
                            Rvalue::Cast(CastKind::PtrToPtr | CastKind::Transmute, operand, ty)
                                if replay_reconstruction =>
                            {
                                direct_operand(operand)
                                    && operand.ty(&body.local_decls, tcx).is_raw_ptr()
                                    && (ty.is_raw_ptr() || ty.is_usize())
                            }
                            Rvalue::BinaryOp(_, operands) => {
                                direct_operand(&operands.0) && direct_operand(&operands.1)
                            }
                            Rvalue::Aggregate(_, operands) => operands.iter().all(|operand| {
                                direct_operand(operand)
                                    && operand
                                        .place()
                                        .is_none_or(|place| !fresh_boxes.contains(&place.local))
                            }),
                            Rvalue::Ref(_, BorrowKind::Shared, source) if replay_reconstruction => {
                                source.as_local().is_some()
                                    && is_nonnull(body.local_decls[source.local].ty)
                            }
                            Rvalue::Discriminant(place) => !place.is_indirect(),
                            _ => false,
                        };
                        if !direct {
                            return false;
                        }
                        let carries_box = match value {
                            Rvalue::Use(Operand::Move(source), ..) => source
                                .as_local()
                                .is_some_and(|source| fresh_boxes.remove(&source)),
                            Rvalue::Use(Operand::Copy(source), ..)
                                if source
                                    .as_local()
                                    .is_some_and(|source| fresh_boxes.contains(&source)) =>
                            {
                                return false;
                            }
                            Rvalue::Use(..) => false,
                            Rvalue::Cast(CastKind::PtrToPtr | CastKind::Transmute, ..)
                            | Rvalue::Ref(..) => false,
                            Rvalue::Aggregate(..)
                                if drop_preserves_other_storage(
                                    tcx,
                                    env,
                                    body.local_decls[local].ty,
                                ) =>
                            {
                                false
                            }
                            Rvalue::BinaryOp(..)
                            | Rvalue::UnaryOp(..)
                            | Rvalue::Discriminant(..)
                            | Rvalue::Cast(CastKind::IntToInt, ..)
                                if super::scalar_value(body.local_decls[local].ty) =>
                            {
                                false
                            }
                            _ => return false,
                        };
                        if carries_box {
                            fresh_boxes.insert(local);
                        } else {
                            fresh_boxes.remove(&local);
                        }
                    }
                    StatementKind::StorageLive(local) | StatementKind::StorageDead(local) => {
                        fresh_boxes.remove(local);
                    }
                    StatementKind::Nop => {}
                    _ => return false,
                }
            }
            match &block.rapx_terminator().kind {
                TerminatorKind::Goto { .. } => {}
                TerminatorKind::SwitchInt { discr, .. }
                | TerminatorKind::Assert { cond: discr, .. }
                    if direct_operand(discr) => {}
                call @ TerminatorKind::Call { .. } => {
                    let Some((operation, source, local)) =
                        box_operation(tcx, self.graph.def_id(), body, call)
                    else {
                        return false;
                    };
                    match operation {
                        BoxOperation::Allocate => {
                            fresh_boxes.insert(local);
                        }
                        BoxOperation::FromRaw if replay_reconstruction => {
                            fresh_boxes.insert(local);
                        }
                        BoxOperation::PointerView => {
                            fresh_boxes.remove(&local);
                        }
                        BoxOperation::SharedView
                            if replay_reconstruction
                                && scoped_box_view(self.graph, bb, local, operation) =>
                        {
                            fresh_boxes.remove(&local);
                        }
                        BoxOperation::IntoRaw | BoxOperation::Leak | BoxOperation::Drop
                            if matches!(source, Operand::Move(owner)
                                if owner.as_local().is_some_and(|owner| fresh_boxes.remove(&owner))
                                    && (!matches!(operation, BoxOperation::Drop)
                                        || box_payload_drop_preserves_storage(tcx, env,
                                            body.local_decls[owner.local].ty))
                                    && (!matches!(operation, BoxOperation::Leak)
                                        || scoped_box_view(self.graph, bb, local, operation))) =>
                        {
                            fresh_boxes.remove(&local);
                        }
                        _ => return false,
                    }
                }
                TerminatorKind::Drop { place, .. }
                    if place
                        .as_local()
                        .is_some_and(|owner| fresh_boxes.remove(&owner))
                        && box_payload_drop_preserves_storage(
                            tcx,
                            env,
                            body.local_decls[place.local].ty,
                        ) => {}
                _ => return false,
            }
        }
        true
    }

    fn replay_pointer_iteration(
        &self,
        state: VmExecutor<'tcx>,
        items: &[RelevantItem<'tcx>],
    ) -> Option<Vec<VmExecutor<'tcx>>> {
        let budget = self.cache.budget;
        let body = self.graph.cfg.body();
        let mut states = vec![state];
        for chunk in items.split_inclusive(|item| matches!(item, RelevantItem::Terminator { .. })) {
            if let Some((terminator @ RelevantItem::Terminator { block, .. }, statements)) =
                chunk.split_last()
                && let operation @ (TerminatorKind::Call { .. } | TerminatorKind::Drop { .. }) =
                    &body.basic_blocks[*block].rapx_terminator().kind
            {
                let (operation, source, destination) = match operation {
                    TerminatorKind::Drop { place, .. } => {
                        (BoxOperation::Drop, Operand::Move(*place), place.as_local()?)
                    }
                    call => {
                        let (operation, source, destination) =
                            box_operation(self.graph.tcx(), self.graph.def_id(), body, call)?;
                        (operation, source.clone(), destination)
                    }
                };
                states = self.replay_pointer_chunk(states, statements)?;
                let mut after = Vec::new();
                for state in states {
                    after.extend(replay_box_operation(
                        state,
                        terminator,
                        operation,
                        &source,
                        destination,
                        budget,
                    )?);
                }
                if after.is_empty() || budget.expired() {
                    return None;
                }
                states = after;
                continue;
            }
            states = self.replay_pointer_chunk(states, chunk)?;
            if budget.expired() {
                return None;
            }
            if states.is_empty() {
                // The switch rule prunes a successor when its discriminant
                // has a concrete value routed to a different block.
                return matches!(chunk.last(), Some(RelevantItem::Terminator { block, .. })
                    if matches!(body.basic_blocks[*block].rapx_terminator().kind, TerminatorKind::SwitchInt { .. }))
                .then_some(states);
            }
        }
        Some(states)
    }

    fn replay_pointer_chunk(
        &self,
        mut states: Vec<VmExecutor<'tcx>>,
        items: &[RelevantItem<'tcx>],
    ) -> Option<Vec<VmExecutor<'tcx>>> {
        let body = self.graph.cfg.body();
        let budget = self.cache.budget;
        let execute = |states, items| {
            VmExecutor::execute_items_with_budget(
                states,
                items,
                CleanupPolicy::NormalOnly,
                Some(budget),
            )
            .into_states()
        };
        let mut start = 0;
        for (index, item) in items.iter().enumerate() {
            let RelevantItem::Statement {
                block, stmt_index, ..
            } = item
            else {
                continue;
            };
            let StatementKind::Assign(assign) =
                &body.basic_blocks[*block].statements[*stmt_index].kind
            else {
                continue;
            };
            let Rvalue::Use(Operand::Copy(source), ..) = &assign.1 else {
                continue;
            };
            let Some(field) = deref_field(source) else {
                continue;
            };
            states = execute(states, &items[start..index]);
            if budget.expired()
                || !states
                    .iter()
                    .all(|state| can_copy_box_field(state, source, field))
            {
                return None;
            }
            start = index;
        }
        Some(execute(states, &items[start..]))
    }

    /// Each backedge must leave the roots and their reachable memory intact.
    fn preserves_pointer_invariants(
        &self,
        target: &LoopProofTarget,
        invariants: &[Property<'tcx>],
        private_box_invariants: bool,
    ) -> bool {
        let Some(region) = LoopRegion::new(self.graph, target.header) else {
            return false;
        };
        let body = self.graph.cfg.body();
        let mut protected: FxHashSet<_> = invariants
            .iter()
            .flat_map(|property| property.args().iter().take(pointer_target_count(property)))
            .filter_map(|arg| match arg.expr()? {
                ContractExpr::Place(place) => Some(place),
                _ => None,
            })
            .map(|place| place.base.to_local())
            .collect();
        let protect_address_taken = |protected: &mut FxHashSet<_>| {
            for block in body.basic_blocks.iter() {
                for statement in &block.statements {
                    if let StatementKind::Assign(assign) = &statement.kind
                        && let Rvalue::Ref(_, _, place) | Rvalue::RawPtr(_, place) = &assign.1
                    {
                        protected.insert(place.local);
                    }
                }
            }
        };
        if invariants.iter().any(|property| {
            property
                .args()
                .iter()
                .take(pointer_target_count(property))
                .any(|arg| {
                    matches!(arg.expr(), Some(ContractExpr::Place(place))
                    if place.projections.contains(&ContractProjection::Deref))
                })
        }) {
            // A direct local write or move can invalidate storage reached by a pointer.
            protect_address_taken(&mut protected);
        }
        if region_uses_locals(body, &region, &protected) {
            return false;
        }
        if footprint_with_reads(
            self.graph.tcx(),
            body,
            &region.blocks,
            false,
            &FxHashSet::default(),
            &FxHashSet::default(),
        )
        .is_some()
        {
            return true;
        }

        // A fresh scalar Box cannot alias a pre-existing allocation. Local
        // writes are disjoint from the private targets once every
        // address-taken local is excluded.
        if !private_box_invariants {
            return false;
        }
        protect_address_taken(&mut protected);
        !region_uses_locals(body, &region, &protected)
            && self
                .iteration_paths(target.header, &[], None)
                .is_some_and(|paths| {
                    !paths.is_empty() && paths.iter().all(|path| self.closed_box_path(path, false))
                })
    }
}

/// Check the read-only prefix of a cursor step. The shared borrow of the
/// Some payload is consumed immediately by NonNull::as_ref. Only this
/// temporary pointer slot may die without invalidating the pointee.
fn cursor_view_slot(
    graph: &PathGraph<'_>,
    path: &[usize],
    root: Local,
    exposed: &FxHashSet<Local>,
) -> Option<Local> {
    let body = graph.cfg.body();
    let [header, branch, read, ..] = path else {
        return None;
    };
    let header = &body.basic_blocks[BasicBlock::from_usize(*header)];
    let TerminatorKind::SwitchInt { discr, targets, .. } = &header.rapx_terminator().kind else {
        return None;
    };
    let some = BasicBlock::from_usize(*branch);
    let tag = discr.place()?.as_local()?;
    if targets.target_for_value(1) != some
        || targets.target_for_value(0) == some
        || exposed.contains(&tag)
    {
        return None;
    }
    let [tag_stmt] = header.statements.as_slice() else {
        return None;
    };
    if !matches!(&tag_stmt.kind, StatementKind::Assign(a) if a.0.as_local() == Some(tag)
        && matches!(a.1, Rvalue::Discriminant(p) if p.as_local() == Some(root)))
    {
        return None;
    }
    let branch = &body.basic_blocks[some];
    let term = &branch.rapx_terminator().kind;
    let (BoxOperation::SharedView, Operand::Move(arg), view) =
        box_operation(graph.tcx(), graph.def_id(), body, term)?
    else {
        return None;
    };
    let tmp = arg.as_local()?;
    if exposed.contains(&tmp)
        || exposed.contains(&view)
        || !matches!(term, TerminatorKind::Call {target: Some(t), ..} if t.as_usize() == *read)
    {
        return None;
    }
    let mut operations = branch
        .statements
        .iter()
        .filter_map(|stmt| match &stmt.kind {
            StatementKind::StorageLive(l) if *l != root => None,
            StatementKind::Nop => None,
            kind => Some(kind),
        });
    let (StatementKind::Assign(load), StatementKind::Assign(borrow), None) =
        (operations.next()?, operations.next()?, operations.next())
    else {
        return None;
    };
    let slot = load.0.as_local()?;
    let Rvalue::Use(Operand::Copy(payload), ..) = &load.1 else {
        return None;
    };
    if slot.as_usize() <= body.arg_count
        || payload.local != root
        || !is_some_payload(payload)
        || borrow.0.as_local() != Some(tmp)
        || !matches!(&borrow.1, Rvalue::Ref(_, BorrowKind::Shared, p) if p.as_local() == Some(slot))
    {
        return None;
    }
    Some(slot)
}

/// Follow a copied optional link back to a shared view of its containing
/// struct. Only alignment is independent of subsequent storage effects.
fn copied_field_invariant<'tcx>(
    graph: &PathGraph<'tcx>,
    path: &[usize],
    property: &Property<'tcx>,
) -> Option<()> {
    let body = graph.cfg.body();
    let tcx = graph.tcx();
    let [PropertyArg::Expr(ContractExpr::Place(target)), args @ ..] = property.args() else {
        return None;
    };
    let kind = property.kind()?;
    let [
        ContractProjection::Downcast {
            variant_index: 1,
            field_index: 0,
            ..
        },
    ] = target.projections.as_slice()
    else {
        return None;
    };
    let root = Local::from_usize(target.local_base()?);
    let node = super::builder::link_target(tcx, body.local_decls[root].ty)?;
    match (kind, args) {
        (PropertyKind::Align | PropertyKind::Typed, [PropertyArg::Ty(t)]) if *t == node => {}
        (
            PropertyKind::Allocated,
            [
                PropertyArg::Ty(t),
                PropertyArg::Expr(ContractExpr::Const(1)),
            ],
        ) if *t == node => {}
        (PropertyKind::Owning, []) => {}
        // Alias must be checked at use, not inherited from the field.
        _ => return None,
    }
    let mut exposed = FxHashSet::default();
    let mut repeated = FxHashSet::default();
    for block in body.basic_blocks.iter() {
        if matches!(
            block.rapx_terminator().kind,
            TerminatorKind::InlineAsm { .. }
        ) {
            return None;
        }
        for statement in &block.statements {
            if let StatementKind::Assign(assign) = &statement.kind
                && let Rvalue::Ref(_, _, p) | Rvalue::RawPtr(_, p) = &assign.1
                && !exposed.insert(p.local)
            {
                repeated.insert(p.local);
            }
        }
    }
    if exposed.contains(&root) {
        return None;
    }
    if kind != PropertyKind::Align {
        let slot = cursor_view_slot(graph, path, root, &exposed)?;
        if repeated.contains(&slot) {
            return None;
        }
        exposed.remove(&slot);
    }
    let locals = FxHashSet::from_iter([root]);
    let mut uses = LocalUse {
        locals: &locals,
        found: false,
    };
    // Find the last definition. The field read must immediately follow a
    // fresh shared view, where the VM establishes the referent invariants.
    for i in (0..path.len().checked_sub(1)?).rev() {
        let bb = BasicBlock::from_usize(path[i]);
        let data = &body.basic_blocks[bb];
        if kind != PropertyKind::Align {
            match &data.rapx_terminator().kind {
                TerminatorKind::Goto { .. } => {}
                TerminatorKind::Call {
                    func,
                    destination,
                    target: Some(next),
                    ..
                } if next.as_usize() == path[i + 1]
                    && !exposed.contains(&destination.as_local()?)
                    && scalar_call_uses_only_local_storage(tcx, graph.def_id(), func) => {}
                _ => return None,
            }
        }
        uses.visit_terminator(data.rapx_terminator(), body.terminator_loc(bb));
        let mut source = root;
        for (index, statement) in data.statements.iter().enumerate().rev() {
            if uses.found {
                return None;
            }
            if kind != PropertyKind::Align {
                // A move out of a pointee, an indirect store or the death of
                // address-taken storage can invalidate even a copied link.
                match &statement.kind {
                    StatementKind::StorageLive(l) | StatementKind::StorageDead(l)
                        if !exposed.contains(l) => {}
                    StatementKind::Nop => {}
                    StatementKind::Assign(a)
                        if !exposed.contains(&a.0.as_local()?)
                            && (a.0.as_local() == Some(source)
                                || super::scalar_value(body.local_decls[a.0.local].ty)
                                    && super::scalar::private_rvalue(
                                        body,
                                        &a.1,
                                        Location {
                                            block: bb,
                                            statement_index: index,
                                        },
                                    )) => {}
                    _ => return None,
                }
            }
            if let StatementKind::Assign(assign) = &statement.kind
                && assign.0.as_local() == Some(source)
            {
                let Rvalue::Use(operand, ..) = &assign.1 else {
                    return None;
                };
                let place = operand.place()?;
                if let Some(local) = place.as_local() {
                    source = local;
                    continue;
                }
                if i == 0
                    || kind != PropertyKind::Align && i != 2
                    || deref_field(&place).is_none()
                    || data.is_cleanup
                    || !matches!(operand, Operand::Copy(_))
                {
                    return None;
                }
                if !data.statements[..index].iter().all(|s| matches!(s.kind,
                    StatementKind::StorageLive(l) | StatementKind::StorageDead(l) if l != place.local))
                {
                    return None;
                }
                let prev = &body.basic_blocks[BasicBlock::from_usize(path[i - 1])];
                let (BoxOperation::SharedView, _, view) =
                    box_operation(tcx, graph.def_id(), body, &prev.rapx_terminator().kind)?
                else {
                    return None;
                };
                if view != place.local {
                    return None;
                }
                let field = copied_place_source(body, operand, target)?;
                let ty = body.local_decls[view].ty.peel_refs();
                let facts = instantiated_invariants(tcx, graph.def_id(), ty);
                return facts
                    .iter()
                    .any(|fact| {
                        fact.kind() == Some(kind)
                            && fact.contract_kind() == ContractKind::Precond
                            && fact.args().get(1..) == Some(args)
                            && fact
                                .target_place()
                                .is_some_and(|p| p.projections == field.projections)
                    })
                    .then_some(());
            }
            if source != root {
                return None;
            }
            uses.visit_statement(
                statement,
                Location {
                    block: bb,
                    statement_index: index,
                },
            );
        }
        if source != root {
            return None;
        }
    }
    None
}

fn region_uses_locals(body: &Body<'_>, region: &LoopRegion, locals: &FxHashSet<Local>) -> bool {
    let mut uses = LocalUse {
        locals,
        found: false,
    };
    for &block in &region.blocks {
        let block = BasicBlock::from_usize(block);
        uses.visit_basic_block_data(block, &body.basic_blocks[block]);
    }
    uses.found
}

fn direct_operand(operand: &Operand<'_>) -> bool {
    operand.place().is_none_or(|place| !place.is_indirect())
}

fn is_nonnull(ty: Ty<'_>) -> bool {
    matches!(ty.kind(), TyKind::Adt(adt, _) if type_ids::is_std_nonnull(adt.did()))
}

fn can_copy_box_field<'tcx>(state: &VmExecutor<'tcx>, place: &Place<'tcx>, field: usize) -> bool {
    let Some(pointer) = state.local_value(place.local) else {
        return false;
    };
    let Some(pointee) = mir_utils::pointee_ty(pointer.ty) else {
        return false;
    };
    let Some(id) = pointer.provenance_alloc_id() else {
        return false;
    };
    let root = state.root_alloc(id);
    let readable = if pointer.ty.is_raw_ptr() {
        state.has_exclusive_box_transfer(pointer)
    } else {
        matches!(pointer.ty.kind(), TyKind::Ref(_, _, Mutability::Not))
            && state.has_available_transfer(root)
            && !state.allocation_is_dead(id)
            && state.path_implies(&pointer.z3_term.eq(&state.alloc(root).base))
    };
    if !readable || state.alloc(root).element_ty.as_ty() != Some(pointee) {
        return false;
    }
    let Some(stored) = state.load_value(root, pointee, &[field]) else {
        return false;
    };
    stored.facts.init
        && state.value_of_place(place).is_some_and(|read| {
            read.ty == stored.ty
                && read.z3_term == stored.z3_term
                && read.provenance_alloc_id() == stored.provenance_alloc_id()
        })
}

fn box_operation<'a, 'tcx>(
    tcx: TyCtxt<'tcx>,
    caller: DefId,
    body: &Body<'tcx>,
    kind: &'a TerminatorKind<'tcx>,
) -> Option<(BoxOperation, &'a Operand<'tcx>, Local)> {
    let TerminatorKind::Call {
        func,
        args,
        destination,
        ..
    } = kind
    else {
        return None;
    };
    let (callee, _) = func.const_fn_def()?;
    let [source] = &args[..] else {
        return None;
    };
    if !direct_operand(&source.node) {
        return None;
    }
    let destination = destination.as_local()?;
    let input_ty = source.node.ty(&body.local_decls, tcx);
    let output_ty = body.local_decls[destination].ty;
    let nonnull_impl = tcx
        .inherent_impl_of_assoc(callee)
        .is_some_and(|id| is_nonnull(tcx.type_of(id).instantiate_identity().skip_norm_wip()));
    let operation = if nonnull_impl && call_preserves_storage_on_return(tcx, caller, func) {
        match tcx.item_name(callee).as_str() {
            "as_ptr" | "new_unchecked" if !input_ty.is_ref() && !output_ty.is_ref() => {
                BoxOperation::PointerView
            }
            "as_ref"
                if matches!(input_ty.kind(), TyKind::Ref(_, _, Mutability::Not))
                    && matches!(output_ty.kind(), TyKind::Ref(_, _, Mutability::Not)) =>
            {
                BoxOperation::SharedView
            }
            _ => return None,
        }
    } else if other_api::is_box_method(tcx, callee, &["new"]) {
        BoxOperation::Allocate
    } else if other_api::is_box_method(tcx, callee, &["into_raw"]) {
        BoxOperation::IntoRaw
    } else if other_api::is_box_method(tcx, callee, &["leak"]) {
        BoxOperation::Leak
    } else if other_api::is_box_method(tcx, callee, &["from_raw"]) {
        BoxOperation::FromRaw
    } else if matches!(input_ty.kind(), TyKind::Ref(_, _, Mutability::Mut))
        && is_nonnull(output_ty)
        && mir_utils::pointee_ty(input_ty) == mir_utils::pointee_ty(output_ty)
        && call_preserves_storage_on_return(tcx, caller, func)
    {
        BoxOperation::PointerView
    } else if diagnostic_api::is_drop(tcx, callee) {
        BoxOperation::Drop
    } else {
        return None;
    };
    Some((operation, &source.node, destination))
}

fn box_payload_drop_preserves_storage<'tcx>(
    tcx: TyCtxt<'tcx>,
    env: TypingEnv<'tcx>,
    box_ty: Ty<'tcx>,
) -> bool {
    matches!(box_ty.kind(), TyKind::Adt(adt, args) if type_ids::is_std_box(adt.did())
        && args.types().next().is_some_and(|ty| drop_preserves_other_storage(tcx, env, ty)))
}

/// A replayed borrow may support Alias at a later header only if it does
/// not escape its immediate use. Raw pointer copies carry the same share.
fn scoped_box_view<'tcx>(
    graph: &PathGraph<'tcx>,
    origin: BasicBlock,
    view: Local,
    operation: BoxOperation,
) -> bool {
    let body = graph.cfg.body();
    let tcx = graph.tcx();
    let TerminatorKind::Call {
        target: Some(next), ..
    } = body.basic_blocks[origin].rapx_terminator().kind
    else {
        return false;
    };
    if body.basic_blocks.predecessors()[next].as_slice() != [origin] {
        return false;
    }
    let converts_view = matches!(operation, BoxOperation::Leak)
        && box_operation(
            tcx,
            graph.def_id(),
            body,
            &body.basic_blocks[next].rapx_terminator().kind,
        )
        .is_some_and(|(op, source, _)| {
            matches!(op, BoxOperation::PointerView)
                && source.place().and_then(|place| place.as_local()) == Some(view)
        });
    let watched = [view].into_iter().collect();
    let mut uses = LocalUse {
        locals: &watched,
        found: false,
    };
    for (block, data) in body.basic_blocks.iter_enumerated() {
        for (statement_index, statement) in data.statements.iter().enumerate() {
            if matches!(
                &statement.kind,
                StatementKind::StorageLive(_) | StatementKind::StorageDead(_)
            ) {
                continue;
            }
            if block == next
                && matches!(operation, BoxOperation::SharedView)
                && let StatementKind::Assign(assign) = &statement.kind
                && assign.0.as_local().is_some_and(|dest| dest != view)
                && matches!(&assign.1, Rvalue::Use(Operand::Copy(place), ..)
                    if place.local == view && deref_field(place).is_some()
                        && transferable_pointer_field(tcx, place.ty(&body.local_decls, tcx).ty))
            {
                continue;
            }
            uses.visit_statement(
                statement,
                Location {
                    block,
                    statement_index,
                },
            );
        }
        if block != origin && !(block == next && converts_view) {
            uses.visit_terminator(
                data.rapx_terminator(),
                Location {
                    block,
                    statement_index: data.statements.len(),
                },
            );
        }
    }
    !uses.found
}

fn transferable_pointer_field(tcx: TyCtxt<'_>, ty: Ty<'_>) -> bool {
    ty.is_raw_ptr()
        || is_nonnull(ty)
        || matches!(ty.kind(), TyKind::Adt(adt, args)
        if lang_api::matches(tcx, adt.did(), LangItem::Option)
            && args.types().next().is_some_and(|inner| inner.is_raw_ptr() || is_nonnull(inner)))
}

fn replay_box_operation<'tcx>(
    state: VmExecutor<'tcx>,
    terminator: &RelevantItem<'tcx>,
    operation: BoxOperation,
    source: &Operand<'tcx>,
    destination: Local,
    budget: TargetTimeBudget,
) -> Option<Vec<VmExecutor<'tcx>>> {
    let source_allocation = match operation {
        BoxOperation::Allocate => None,
        BoxOperation::FromRaw | BoxOperation::PointerView | BoxOperation::SharedView => {
            let argument = state.value_of_operand(source);
            let value = if matches!(operation, BoxOperation::SharedView) {
                let local = state.find_local_by_address(&argument.z3_term)?;
                state
                    .local_value(local)
                    .filter(|value| value.ty == argument.ty.peel_refs() && is_nonnull(value.ty))?
                    .clone()
            } else {
                argument
            };
            let id = state.root_alloc(value.provenance_alloc_id()?);
            let pointee = mir_utils::pointee_ty(value.ty)?;
            let has_share = if matches!(operation, BoxOperation::PointerView) && value.ty.is_ref() {
                state.has_exclusive_box_share_at_base(&value)
            } else {
                state.has_exclusive_box_transfer(&value)
            };
            if !has_share
                || state.alloc(id).element_ty.as_ty() != Some(pointee)
                || !state.content(id).facts.init
            {
                return None;
            }
            Some(id)
        }
        BoxOperation::IntoRaw | BoxOperation::Leak | BoxOperation::Drop => {
            let owner = source.place()?.as_local()?;
            let id = state.owner_ptr_field(owner)?.provenance_alloc_id()?;
            if state.allocation_is_dead(id) {
                return None;
            }
            Some(id)
        }
    };
    let states = VmExecutor::execute_items_with_budget(
        vec![state],
        std::slice::from_ref(terminator),
        CleanupPolicy::NormalOnly,
        Some(budget),
    )
    .into_states();
    if states.is_empty() || budget.expired() {
        return None;
    }
    states
        .iter()
        .all(|state| {
            state.execution_status() == crate::vm::outcome::ExecutionStatus::Complete
                && match operation {
                    BoxOperation::Allocate => state
                        .owner_ptr_field(destination)
                        .and_then(|pointer| pointer.provenance_alloc_id())
                        .is_some_and(|id| !state.allocation_is_dead(id)),
                    BoxOperation::IntoRaw | BoxOperation::Leak => {
                        state.local_value(destination).is_some_and(|value| {
                            value.provenance_alloc_id().is_some_and(|id| {
                                source_allocation.is_some_and(|source| {
                                    state.root_alloc(source) == state.root_alloc(id)
                                }) && state.has_exclusive_box_share_at_base(value)
                            })
                        })
                    }
                    BoxOperation::FromRaw => source_allocation.is_some_and(|source| {
                        !state.has_available_transfer(source)
                            && state
                                .owner_ptr_field(destination)
                                .and_then(|pointer| pointer.provenance_alloc_id())
                                .is_some_and(|id| {
                                    state.root_alloc(id) == source && !state.allocation_is_dead(id)
                                })
                    }),
                    BoxOperation::PointerView | BoxOperation::SharedView => source_allocation
                        .is_some_and(|source| {
                            state.local_value(destination).is_some_and(|result| {
                                result.provenance_alloc_id().is_some_and(|id| {
                                    state.root_alloc(id) == source
                                        && !state.allocation_is_dead(id)
                                        && state.path_implies(
                                            &result.z3_term.eq(&state.alloc(source).base),
                                        )
                                        && state.has_available_transfer(source)
                                })
                            })
                        }),
                    BoxOperation::Drop => {
                        source_allocation.is_some_and(|id| state.allocation_is_dead(id))
                    }
                }
        })
        .then_some(states)
}

fn check_pointer_states<'tcx>(
    states: &[VmExecutor<'tcx>],
    query: &QueryContext<'tcx>,
    invariants: &[Property<'tcx>],
    carried_entry_facts: &FxHashSet<&Property<'tcx>>,
    closed_pointer_paths: bool,
    budget: TargetTimeBudget,
) -> Vec<CheckResult> {
    let mut results = vec![CheckResult::ProvedByRule; invariants.len()];
    for state in states {
        let cache = PropertyCache::default();
        for (property, result) in invariants.iter().zip(&mut results) {
            if budget.expired() {
                return vec![unknown("pointer loop proof budget expired"); invariants.len()];
            }
            let checked = check_pointer_state(
                state,
                query,
                property,
                &cache,
                carried_entry_facts.contains(property),
                closed_pointer_paths,
            );
            *result = result.clone().and(checked);
        }
    }
    results
}

pub(super) fn copied_place_source<'tcx>(
    body: &rustc_middle::mir::Body<'tcx>,
    operand: &Operand<'tcx>,
    target: &ContractPlace,
) -> Option<ContractPlace> {
    let source = operand.place()?;
    let mut projections = source.projection.as_ref();
    if let [ProjectionElem::Deref, fields @ ..] = projections
        && body.local_decls[source.local].ty.is_ref()
    {
        projections = fields;
    }
    let fields = projections
        .iter()
        .map(|projection| match projection {
            ProjectionElem::Field(index, _) => Some(index.as_usize()),
            _ => None,
        })
        .collect::<Option<Vec<_>>>()?;
    let mut place = ContractPlace::local(source.local.as_usize(), fields);
    place.projections.extend(target.projections.iter().cloned());
    Some(place)
}

fn constant_pointer_extent(property: &Property<'_>) -> bool {
    property
        .args()
        .iter()
        .skip(pointer_target_count(property))
        .all(|argument| {
            matches!(
                argument,
                PropertyArg::Ty(_) | PropertyArg::Expr(ContractExpr::Const(_))
            )
        })
}

fn pointer_target_count(property: &Property<'_>) -> usize {
    if property.kind() == Some(PropertyKind::NonOverlap) {
        2
    } else {
        1
    }
}

fn check_pointer_state<'tcx>(
    state: &VmExecutor<'tcx>,
    query: &QueryContext<'tcx>,
    property: &Property<'tcx>,
    cache: &PropertyCache,
    carried_entry_fact: bool,
    closed_pointer_paths: bool,
) -> CheckResult {
    if property.kind() == Some(PropertyKind::OwnedList) {
        return match prove_property(state, query, property, cache) {
            PredicateProof::Unreachable => CheckResult::ProvedBySmt,
            PredicateProof::Checked(result) => result,
        };
    }
    // Use the pointer checkers at a loop head only where their rule is a
    // property of the current state. A fresh Box transfer can also establish
    // Alias when the replay has no operation that could expose the allocation.
    let vacuous = PropertyChecker.is_vacuous_projected_property(state, query, property, cache);
    if !vacuous {
        let value = state.callsite_contract_target_value(&query.args, property);
        if value
            .as_ref()
            .and_then(|value| value.provenance_alloc_id())
            .is_some_and(|id| state.allocation_is_dead(id))
        {
            // Only refute a live-storage obligation after complete, reachable
            // replay of private allocations. Let the ordinary checker handle
            // zero-length accesses, ZSTs and absent Option payloads.
            if closed_pointer_paths
                && matches!(
                    property.kind(),
                    Some(PropertyKind::Owning | PropertyKind::Allocated)
                )
            {
                return match prove_property(state, query, property, cache) {
                    PredicateProof::Unreachable => CheckResult::ProvedBySmt,
                    PredicateProof::Checked(result) => result,
                };
            }
            return unknown("the pointer invariant refers to an allocation no longer live");
        }
        // An ownership fact carried by the current allocation can come from
        // an existing field invariant. Check for competing owners in the VM.
        let has_ownership_fact = property.kind() == Some(PropertyKind::Owning)
            && value.as_ref().is_some_and(|value| {
                value
                    .provenance_alloc_id()
                    .is_some_and(|id| state.alloc(id).owning.as_ref() == Some(&value.z3_term))
            });
        if matches!(
            property.kind(),
            Some(PropertyKind::Owning | PropertyKind::Alias)
        ) && !has_ownership_fact
        {
            return match prove_predicate(state, &Bool::from_bool(true), cache) {
                PredicateProof::Unreachable => CheckResult::ProvedBySmt,
                PredicateProof::Checked(CheckResult::Unknown(reason)) => {
                    CheckResult::Unknown(reason)
                }
                PredicateProof::Checked(result) if result.is_proved() => {
                    let has_transfer = value
                        .as_ref()
                        .is_some_and(|value| state.has_exclusive_box_transfer(value));
                    let established = carried_entry_fact
                        || has_transfer
                            && (property.kind() == Some(PropertyKind::Owning)
                                || closed_pointer_paths);
                    if established {
                        CheckResult::ProvedByRule
                    } else {
                        CheckResult::Unknown(UnknownReason::UnsupportedProperty)
                    }
                }
                _ => CheckResult::Unknown(UnknownReason::UnsupportedProperty),
            };
        }
    }
    match prove_property(state, query, property, cache) {
        PredicateProof::Unreachable => CheckResult::ProvedBySmt,
        PredicateProof::Checked(CheckResult::Failed) => {
            unknown("incoming heap state does not establish the pointer invariant")
        }
        PredicateProof::Checked(result) => result,
    }
}
