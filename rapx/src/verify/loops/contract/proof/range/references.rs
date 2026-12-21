//! Prove the reference elements of a private array moved directly to the return place.

use rustc_middle::mir::RETURN_PLACE;
use rustc_middle::ty::Mutability;
use z3::{SatResult, Solver};

#[cfg(not(rapx_ty_kind_ref))]
use crate::compat::TyKindRef as _;
use crate::{
    analysis::dataflow::mir_effects::{
        call_reborrows_without_writing, call_uses_only_argument_storage,
        has_external_storage_constants, moves_from_indirect_place,
    },
    compat::typing_env_post_analysis,
    contract::{
        ContractKind, ContractPlace, PlaceBase, loop_annotations::local_init_array,
        type_invariants::get_type_invariants_from_json,
    },
    verify::loops::contract::{ReferenceArrayReturn, binding_is_live},
    vm::{
        RelevantItem,
        liveness::{fn_return_ty, region_outlives},
        outcome::ExecutionStatus,
        session::CleanupPolicy,
    },
};

use super::{
    super::{enumerate, predecessors_of, reentered_from_outside},
    *,
};

impl<'tcx> LoopVerifier<'_, 'tcx> {
    pub(super) fn prove_reference_array_return(
        &mut self,
        target: &LoopProofTarget,
        proof: &array::ArrayInitProof<'tcx>,
    ) -> Option<ReferenceArrayReturn> {
        let plan = proof.summary.as_ref()?;
        let body = self.graph.cfg.body();
        let tcx = self.graph.tcx();
        let (element, capacity) = local_init_array(body.local_decls[plan.array].ty)?;
        let TyKind::Ref(_, pointee, mutability) = element.kind_ref() else {
            return None;
        };
        let block = initialized_array_return_block(self.graph, proof.checkpoint)?;
        if reentered_from_outside(self.graph, target.header)
            || get_type_invariants_from_json(tcx, element, PlaceBase::Return)
                .iter()
                .any(|property| property.kind() != Some(PropertyKind::Alive))
        {
            return None;
        }
        let signature = fn_return_ty(tcx, target.def_id)?;
        let TyKind::Array(returned_element, _) = signature.kind_ref() else {
            return None;
        };
        let TyKind::Ref(return_region, _, _) = returned_element.kind_ref() else {
            return None;
        };

        let slice = body
            .args_iter()
            .filter(|&local| {
                matches!(body.local_decls[local].ty.kind_ref(), TyKind::Ref(_, data, m)
                    if (*mutability == Mutability::Not || *m == Mutability::Mut)
                        && matches!(data.kind_ref(), TyKind::Slice(item) if item == pointee))
            })
            .exactly_one()
            .ok()?;
        let indices = body
            .args_iter()
            .filter(|&local| {
                matches!(body.local_decls[local].ty.kind_ref(), TyKind::Array(item, len)
                    if item.is_usize() && *len == capacity)
            })
            .exactly_one()
            .ok()?;
        if plan.havoc.contains(&slice)
            || plan.havoc.contains(&indices)
            || !binding_is_live(body, slice)
        {
            return None;
        }
        let local =
            |local: Local| ContractExpr::Place(ContractPlace::local(local.as_usize(), vec![]));
        let bounds = Property::new_atom(
            PropertyKind::IndicesInBound,
            vec![
                PropertyArg::Expr(local(indices)),
                PropertyArg::Expr(ContractExpr::Len(Box::new(local(slice)), None)),
            ],
        );
        let disjoint = Property::new_atom(
            PropertyKind::NonOverlap,
            vec![PropertyArg::Expr(local(indices))],
        )
        .index_array_non_overlap()?;

        let entry_facts: Vec<_> = self
            .function_requires
            .iter()
            .filter(|fact| fact.contract_kind() == ContractKind::Precond)
            .filter(|fact| {
                fact.index_array_bound().as_ref() == Some(&bounds)
                    || (*mutability == Mutability::Mut
                        && fact.index_array_non_overlap().as_ref() == Some(&disjoint))
            })
            .cloned()
            .collect();
        if entry_facts.is_empty()
            || !preserves_source_storage(tcx, target.def_id, body, &proof.private_locations)
        {
            return None;
        }

        let header = target.header.as_usize();
        let entries = enumerate(
            self.graph,
            0,
            self.path_limit,
            self.cache.budget,
            |path| path.last() == Some(&header),
            &predecessors_of(self.graph, header),
        )?;
        let (_, _, _, dispatch) = array::call(body, target.header)?;
        let (_, args, _, _) = array::call(body, proof.write)?;
        let [_, value] = args else { return None };
        let write = proof.write.as_usize();
        let mut prefixes = FxHashSet::default();
        for path in &proof.paths {
            let last = path.iter().position(|&block| block == write)?;
            prefixes.insert(&path[..=last]);
        }
        let iteration_items: Vec<_> = prefixes
            .into_iter()
            .map(|prefix| {
                let path: Vec<_> = [header, dispatch.as_usize()]
                    .into_iter()
                    .chain(prefix.iter().copied())
                    .collect();
                let mut items = self.entry_items(&path)?;
                items.extend((0..body.basic_blocks[proof.write].statements.len()).map(
                    |stmt_index| RelevantItem::Statement {
                        def_id: target.def_id,
                        block: proof.write,
                        global_block: Some(write),
                        stmt_index,
                    },
                ));
                Some(items)
            })
            .collect::<Option<_>>()?;

        let mut observed = false;
        for entry in entries {
            let items = self.entry_items(&entry)?;
            let incoming: Vec<_> = self
                .cache
                .states_for(ProofGoal {
                    items,
                    entry_facts: entry_facts.clone(),
                })
                .iter()
                .map(|(state, _)| state.clone())
                .collect();
            for mut state in incoming {
                if state.execution_status() != ExecutionStatus::Complete {
                    return None;
                }
                let bound = state.index_contract_condition(&bounds, None)?;
                let solver = Solver::new();
                state.assert_path_constraints(&solver);
                state.assert_symbolic_index_bounds(&solver);
                if *mutability == Mutability::Mut {
                    state.assert_symbolic_index_disjointness(&solver);
                    let pairwise = state.index_contract_condition(&disjoint, None)?;
                    solver.assert(&(&bound & &pairwise).not());
                } else {
                    solver.assert(&bound.not());
                }
                if crate::vm::solver::check(&solver) != SatResult::Unsat {
                    return None;
                }
                let source = state.local_value(slice)?.provenance.as_ref()?;
                let (root, offset) = state.storage_location(source.alloc_id, &source.offset);
                let region = state.source_region(source.alloc_id)?;
                if state.allocation_is_dead(root)
                    || !region_outlives(tcx, target.def_id, region, *return_region)
                {
                    return None;
                }
                // Begin an arbitrary iteration with only the stable locals and the cursor.
                for &local in &plan.havoc {
                    if local != plan.iterator {
                        state.havoc_loop_value(local, &[], body.local_decls[local].ty);
                    }
                }
                let index = state.fresh_integer_input("reference_index", tcx.types.usize);
                let length = state.const_len_term(&capacity);
                state.push_path_constraint(bound);
                state.push_path_constraint(index.lt(length));
                let mut start = VmValue::new(index.clone(), tcx.types.usize);
                start.facts.init = true;
                state.write_local_path(plan.iterator, vec![0], start);
                let selected = state.index_array_element(indices, &index)?;
                for items in &iteration_items {
                    for replayed in VmExecutor::execute_items_with_budget(
                        vec![state.clone()],
                        items,
                        CleanupPolicy::NormalOnly,
                        Some(self.cache.budget),
                    )
                    .into_states()
                    {
                        if replayed.execution_status() != ExecutionStatus::Complete {
                            return None;
                        }
                        let value = replayed.value_of_operand(&value.node);
                        let provenance = value.provenance.as_ref()?;
                        let (referent, actual) =
                            replayed.storage_location(provenance.alloc_id, &provenance.offset);
                        let expected = &offset + &selected * replayed.contract_size_of(*pointee);
                        let same_element = Bool::from_bool(
                            referent == root && !replayed.allocation_is_dead(provenance.alloc_id),
                        ) & actual.eq(expected);
                        match prove_predicate(&replayed, &same_element, &PropertyCache::default()) {
                            PredicateProof::Checked(result) if result.is_proved() => {
                                observed = true
                            }
                            PredicateProof::Unreachable => {}
                            _ => return None,
                        }
                    }
                }
            }
        }
        if !observed || self.cache.budget.expired() {
            return None;
        }
        log::debug!(
            "proved symbolic reference array at {:?}::{block:?}",
            target.def_id
        );
        let borrow = (*mutability == Mutability::Mut)
            .then(|| isolated_element_borrow(self.graph, proof, slice, indices, &value.node))
            .flatten();
        if let Some(location) = borrow {
            log::debug!(
                "proved disjoint loop borrow at {:?}::{location:?}",
                target.def_id
            );
        }
        Some(ReferenceArrayReturn {
            source: slice,
            block,
            exclusive: *mutability == Mutability::Mut,
            borrow,
        })
    }
}

/// All access through the input slice is confined to one new borrow per visit.
/// The proved index relation then separates it from the earlier stored borrows.
fn isolated_element_borrow<'tcx>(
    graph: &PathGraph<'tcx>,
    proof: &array::ArrayInitProof<'tcx>,
    slice: Local,
    indices: Local,
    stored: &Operand<'tcx>,
) -> Option<Location> {
    let body = graph.cfg.body();
    let tcx = graph.tcx();
    if body.args_iter().any(|argument| {
        let ty = body.local_decls[argument].ty;
        argument != slice
            && argument != indices
            && !(ty.is_integral() || ty.is_bool() || ty.is_unit())
    }) || has_external_storage_constants(body)
    {
        return None;
    }
    let write = array::terminator(body, proof.write);
    let mut uses = PrivateIterator::default();
    uses.locations.insert(write);
    let (mut reference, mut use_at) =
        array::trace_copies(body, &mut uses, stored.place()?.as_local()?, write)?;
    let (borrow, pointer) = loop {
        let (borrow, Rvalue::Ref(_, BorrowKind::Mut { .. }, referent)) =
            assignment(body, reference)?
        else {
            return None;
        };
        if !matches!(&referent.projection[..], [ProjectionElem::Deref])
            || !array::dominates(body, borrow, use_at)
            || !uses.locals.insert(reference)
        {
            return None;
        }
        uses.locations.insert(borrow);
        reference = referent.local;
        use_at = borrow;
        if body.local_decls[reference].ty.is_raw_ptr() {
            break (borrow, reference);
        }
    };
    if proof
        .paths
        .iter()
        .any(|path| !path.contains(&borrow.block.as_usize()))
    {
        return None;
    }
    let (pointer, used_at) = array::trace_copies(body, &mut uses, pointer, borrow)?;
    uses.locals.insert(pointer);
    let (project, args) = array::defining_call(body, pointer)?;
    if !array::returns_before(body, project, used_at) {
        return None;
    }
    let address = args
        .iter()
        .filter(|arg| arg.node.ty(body, tcx).is_raw_ptr())
        .exactly_one()
        .ok()?;
    if args.iter().any(|arg| {
        let ty = arg.node.ty(body, tcx);
        !(ty.is_raw_ptr() || ty.is_usize())
            || arg
                .node
                .place()
                .is_some_and(|place| place.as_local().is_none())
    }) {
        return None;
    }
    let projection_call = array::terminator(body, project);
    uses.locations.insert(projection_call);
    let (raw_slice, project_at) = array::trace_copies(
        body,
        &mut uses,
        address.node.place()?.as_local()?,
        projection_call,
    )?;
    let (raw, Rvalue::RawPtr(_, source)) = assignment(body, raw_slice)? else {
        return None;
    };
    if source.local != slice
        || !matches!(&source.projection[..], [ProjectionElem::Deref])
        || !array::dominates(body, raw, project_at)
    {
        return None;
    }
    uses.locals.extend([slice, raw_slice]);
    uses.locations.insert(raw);
    uses.visit_body(body);
    if uses.escapes {
        return None;
    }

    let confined = body.basic_blocks.iter_enumerated().all(|(block, data)| {
        if data.statements.iter().any(|statement| {
            matches!(&statement.kind, StatementKind::Assign(assign) if matches!(&assign.1,
                Rvalue::Cast(kind, _, _) if !matches!(kind,
                    rustc_middle::mir::CastKind::IntToInt
                    | rustc_middle::mir::CastKind::PtrToPtr
                    | rustc_middle::mir::CastKind::PointerCoercion(..))))
        }) {
            return false;
        }
        let TerminatorKind::Call { func, args, .. } = &data.rapx_terminator().kind else {
            return true;
        };
        let location = array::terminator(body, block);
        proof.private_locations.contains(&location)
            || call_uses_only_argument_storage(
                tcx,
                graph.def_id(),
                func,
                args,
                location == projection_call,
            )
    });
    confined.then_some(borrow)
}

/// Every returning path moves the initialized array unchanged after assume_init.
fn initialized_array_return_block(
    graph: &PathGraph<'_>,
    checkpoint: BasicBlock,
) -> Option<BasicBlock> {
    let body = graph.cfg.body();
    let tcx = graph.tcx();
    let (_, _, mut carrier, mut block) = array::call(body, checkpoint)?;
    if body.basic_blocks.predecessors()[block].as_slice() != [checkpoint] {
        return None;
    }
    let first = block;
    let mut seen = FxHashSet::default();
    while seen.insert(block) {
        let data = &body.basic_blocks[block];
        for statement in &data.statements {
            match &statement.kind {
                StatementKind::Assign(assign) => {
                    let Rvalue::Use(Operand::Move(source), ..) = &assign.1 else {
                        return None;
                    };
                    let destination = assign.0.as_local()?;
                    if source.as_local() != Some(carrier) {
                        return None;
                    }
                    carrier = destination;
                }
                StatementKind::StorageLive(local) | StatementKind::StorageDead(local)
                    if *local != carrier => {}
                StatementKind::Nop => {}
                #[cfg(rapx_mir_storage_alloc)]
                StatementKind::StorageAlloc(local) if *local != carrier => {}
                _ => return None,
            }
        }
        match &data.rapx_terminator().kind {
            TerminatorKind::Goto { target, .. } => block = *target,
            TerminatorKind::Drop { place, target, .. }
                if place.as_local().is_some_and(|local| local != carrier)
                    && !place
                        .ty(&body.local_decls, tcx)
                        .ty
                        .needs_drop(tcx, typing_env_post_analysis(tcx, graph.def_id())) =>
            {
                block = *target;
            }
            TerminatorKind::Return if carrier == RETURN_PLACE => {
                let dominators = body.basic_blocks.dominators();
                return body
                    .basic_blocks
                    .iter_enumerated()
                    .all(|(bb, data)| {
                        !matches!(data.rapx_terminator().kind, TerminatorKind::Return)
                            || dominators.dominates(first, bb)
                    })
                    .then_some(block);
            }
            _ => return None,
        }
    }
    None
}

/// The certified private array and iterator are the only indirect writes.
pub(in crate::verify) fn preserves_source_storage<'tcx>(
    tcx: rustc_middle::ty::TyCtxt<'tcx>,
    def_id: rustc_hir::def_id::DefId,
    body: &Body<'tcx>,
    private: &FxHashSet<Location>,
) -> bool {
    let env = typing_env_post_analysis(tcx, def_id);
    !moves_from_indirect_place(body)
        && body.basic_blocks.iter_enumerated().all(|(block, data)| {
            data.statements
                .iter()
                .all(|statement| match &statement.kind {
                    StatementKind::Assign(assign) => assign.0.as_local().is_some(),
                    StatementKind::StorageLive(_)
                    | StatementKind::StorageDead(_)
                    | StatementKind::Nop => true,
                    #[cfg(rapx_mir_storage_alloc)]
                    StatementKind::StorageAlloc(_) => true,
                    _ => false,
                })
                && match &data.rapx_terminator().kind {
                    TerminatorKind::Return
                    | TerminatorKind::Goto { .. }
                    | TerminatorKind::SwitchInt { .. }
                    | TerminatorKind::Assert { .. }
                    | TerminatorKind::Unreachable
                    | TerminatorKind::UnwindResume
                    | TerminatorKind::UnwindTerminate(_) => true,
                    TerminatorKind::Drop { place, .. } => {
                        !place.ty(&body.local_decls, tcx).ty.needs_drop(tcx, env)
                    }
                    TerminatorKind::Call {
                        func,
                        args,
                        destination,
                        ..
                    } => {
                        destination.as_local().is_some()
                            && (private.contains(&Location {
                                block,
                                statement_index: data.statements.len(),
                            }) || call_reborrows_without_writing(tcx, def_id, func, args, true))
                    }
                    _ => false,
                }
        })
}
