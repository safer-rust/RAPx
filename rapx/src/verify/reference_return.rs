//! Forward a proved reference array through an enum return value.

use crate::analysis::dataflow::bindings::binding_is_live;
use crate::proof::loops::{
    LoopProofMode, ReferenceArrayReturn, preserves_source_storage, prove_loop_contracts,
};
use itertools::Itertools;
use rustc_abi::VariantIdx;
use rustc_middle::{
    mir::{
        AggregateKind, BasicBlock, Body, Local, Location, Operand, Place, ProjectionElem,
        RETURN_PLACE, Rvalue, StatementKind, TerminatorKind,
        visit::{MutatingUseContext, PlaceContext, Visitor},
    },
    ty::{ConstKind, EarlyBinder, Instance, InstanceKind, TyCtxt, TyKind, TypeVisitableExt},
};

#[cfg(not(rapx_ty_kind_ref))]
use crate::compat::TyKindRef as _;
use crate::{
    analysis::path::graph::PathGraph,
    compat::{FxHashSet, MirTerminatorExt as _, typing_env_post_analysis},
    contract::{
        ContractProjection, PlaceBase,
        attr::get_call_requires_from_annotation,
        loop_annotations,
        type_invariants::{has_unmodeled_return_array_invariants, held_references},
    },
    limit::{TargetTimeBudget, Z3_TIMEOUT_MS},
    solver::with_solver_context,
    util::mir_utils,
    verify::target::FunctionTarget,
    vm::liveness::{fn_arg_ty, fn_return_ty, region_outlives},
};

pub(super) fn forward_reference_array<'tcx>(
    tcx: TyCtxt<'tcx>,
    target: &FunctionTarget<'tcx>,
    path_limit: usize,
    budget: TargetTimeBudget,
) -> Option<(ReferenceArrayReturn, ContractProjection)> {
    let body = target.body?;
    let TyKind::Adt(adt, args) = body.return_ty().kind_ref() else {
        return None;
    };
    if !adt.is_enum()
        || !target.loop_annotations.is_empty()
        || !target.raw_ptr_deref_checks.is_empty()
        || !target.static_mut_checks.is_empty()
        || budget.expired()
    {
        return None;
    }
    let (variant, array) = adt
        .variants()
        .iter_enumerated()
        .filter_map(|(variant, def)| {
            let [field] = def.fields.raw.as_slice() else {
                return None;
            };
            let ty = mir_utils::field_ty(tcx, field, args);
            let TyKind::Array(element, len) = ty.kind_ref() else {
                return None;
            };
            (element.is_ref() && len.try_to_target_usize(tcx).is_none()).then_some((variant, ty))
        })
        .exactly_one()
        .ok()?;
    for (index, def) in adt.variants().iter_enumerated() {
        if index == variant {
            continue;
        }
        for field in &def.fields {
            let ty = mir_utils::field_ty(tcx, field, args);
            if !held_references(tcx, ty, PlaceBase::Return).is_empty()
                || has_unmodeled_return_array_invariants(tcx, ty)
            {
                return None;
            }
        }
    }

    let mut value = None;
    for (block, data) in body.basic_blocks.iter_enumerated() {
        for (statement_index, statement) in data.statements.iter().enumerate() {
            let StatementKind::Assign(assign) = &statement.kind else {
                continue;
            };
            if assign.0.local != RETURN_PLACE {
                continue;
            }
            let Rvalue::Aggregate(kind, operands) = &assign.1 else {
                return None;
            };
            let AggregateKind::Adt(def, output, ..) = &**kind else {
                return None;
            };
            if assign.0.as_local() != Some(RETURN_PLACE) || *def != adt.did() {
                return None;
            }
            if *output == variant {
                let [operand] = operands.raw.as_slice() else {
                    return None;
                };
                let location = Location {
                    block,
                    statement_index,
                };
                if value
                    .replace((operand.place()?.as_local()?, location))
                    .is_some()
                {
                    return None;
                }
            }
        }
        if let TerminatorKind::Call {
            func, destination, ..
        } = &data.rapx_terminator().kind
            && destination.local == RETURN_PLACE
        {
            let (callee, args) = func.const_fn_def()?;
            let instance = Instance::try_resolve(
                tcx,
                typing_env_post_analysis(tcx, target.def_id),
                callee,
                args,
            )
            .ok()??;
            if destination.as_local() != Some(RETURN_PLACE)
                || !constructs_other_variant(tcx, instance.def_id(), adt.did(), variant)
            {
                return None;
            }
        }
    }
    let (carrier, wrap) = value?;
    if body.local_decls[carrier].ty != array {
        return None;
    }
    let producer = target
        .checkpoints
        .iter()
        .filter(|checkpoint| checkpoint.destination == Some(carrier))
        .exactly_one()
        .ok()?;
    let callee = producer.callee?;
    let data = &body.basic_blocks[producer.block];
    let TerminatorKind::Call {
        func,
        target: Some(next),
        ..
    } = &data.rapx_terminator().kind
    else {
        return None;
    };
    if body.basic_blocks.predecessors()[*next].as_slice() != [producer.block]
        || !body.basic_blocks.dominators().dominates(*next, wrap.block)
    {
        return None;
    }
    let block = return_after_wrapping(tcx, target, body, *next, carrier, wrap)?;
    let (called, args) = func.const_fn_def()?;
    let instance = Instance::try_resolve(
        tcx,
        typing_env_post_analysis(tcx, target.def_id),
        called,
        args,
    )
    .ok()??;
    if instance.def_id() != callee
        || !matches!(instance.def, InstanceKind::Item(_))
        || !tcx.is_mir_available(callee)
    {
        return None;
    }
    // Each bare caller parameter specializes the corresponding callee
    // parameter. Proving the callee with its own parameter is sufficient
    // even when the call swaps or identifies parameters.
    let mut proof_args: Vec<_> = instance.args.iter().collect();
    for (index, arg) in proof_args.iter_mut().enumerate() {
        let declared = tcx.generics_of(callee).param_at(index, tcx);
        if let Some(ty) = arg.as_type()
            && ty.has_param()
        {
            if !matches!(ty.kind(), TyKind::Param(_)) {
                return None;
            }
            *arg = tcx.mk_param_from_def(declared);
        }
        if let Some(value) = arg.as_const()
            && value.has_param()
        {
            if !matches!(value.kind(), ConstKind::Param(_)) {
                return None;
            }
            *arg = tcx.mk_param_from_def(declared);
        }
    }
    let proof_instance = Instance::new_raw(callee, tcx.mk_args(&proof_args));
    let callee_body = tcx.arena.alloc(
        proof_instance
            .try_instantiate_mir_and_normalize_erasing_regions(
                tcx,
                typing_env_post_analysis(tcx, callee),
                EarlyBinder::bind(tcx, tcx.optimized_mir(callee).clone()),
            )
            .ok()?,
    );
    let requires = get_call_requires_from_annotation(tcx, callee);
    let mut annotations = loop_annotations::collect(tcx, callee);
    loop_annotations::add_defaults(tcx, callee_body, &mut annotations.by_header);
    if annotations.by_header.is_empty()
        || !annotations.errors.is_empty()
        || requires.properties.is_empty()
        || !requires.diagnostics.is_empty()
        || !requires.properties.iter().all(|requirement| {
            target
                .properties_for_callsite(producer)
                .contains(requirement)
        })
    {
        return None;
    }
    let mut graph = PathGraph::new_with_body(tcx, callee, callee_body);
    graph.find_scc();
    let statuses = with_solver_context(Some(Z3_TIMEOUT_MS), || {
        prove_loop_contracts(
            &graph,
            Some(callee_body),
            &annotations.by_header,
            &requires.properties,
            path_limit,
            budget,
            LoopProofMode::CalleeExits,
        )
    });
    let proof = statuses
        .values()
        .find_map(|status| status.reference_array_return)?;
    if proof.exclusive && proof.borrow.is_none() {
        return None;
    }
    let argument = producer.args.get(proof.source.as_usize().checked_sub(1)?)?;
    let producer_location = Location {
        block: producer.block,
        statement_index: data.statements.len(),
    };
    let source = reborrowed_input(body, argument.place()?.as_local()?, producer_location)?;
    if !binding_is_live(body, source) {
        return None;
    }
    let source_ty = fn_arg_ty(tcx, target.def_id, source.as_usize().checked_sub(1)?)?;
    let TyKind::Ref(source_region, _, _) = source_ty.kind_ref() else {
        return None;
    };
    let output = fn_return_ty(tcx, target.def_id)?;
    let TyKind::Adt(_, args) = output.kind_ref() else {
        return None;
    };
    let field = adt.variant(variant).fields.iter().next()?;
    let array = mir_utils::field_ty(tcx, field, args);
    let TyKind::Array(element, _) = array.kind_ref() else {
        return None;
    };
    let TyKind::Ref(return_region, _, _) = element.kind_ref() else {
        return None;
    };
    if !region_outlives(tcx, target.def_id, *source_region, *return_region) {
        return None;
    }
    if !preserves_source_storage(
        tcx,
        target.def_id,
        body,
        &[producer_location].into_iter().collect(),
    ) {
        return None;
    }
    let projection = ContractProjection::Downcast {
        variant_index: variant.as_usize(),
        variant_name: adt.variant(variant).name.to_string(),
        field_index: 0,
    };
    log::debug!(
        "forwarded symbolic reference array at {:?}::{block:?}",
        target.def_id
    );
    Some((
        ReferenceArrayReturn {
            source,
            block,
            exclusive: proof.exclusive,
            borrow: None,
        },
        projection,
    ))
}

/// Other calls writing the return slot must build a variant without references.
fn constructs_other_variant(
    tcx: TyCtxt<'_>,
    callee: rustc_hir::def_id::DefId,
    expected: rustc_hir::def_id::DefId,
    array_variant: VariantIdx,
) -> bool {
    if !tcx.is_mir_available(callee) {
        return false;
    }
    let body = tcx.optimized_mir(callee);
    struct ReturnPlaceUse {
        has_other_writes: bool,
    }

    impl<'tcx> Visitor<'tcx> for ReturnPlaceUse {
        fn visit_place(&mut self, place: &Place<'tcx>, context: PlaceContext, _: Location) {
            if place.local == RETURN_PLACE {
                let whole_assignment = place.as_local().is_some()
                    && matches!(
                        context,
                        PlaceContext::MutatingUse(
                            MutatingUseContext::Store | MutatingUseContext::SetDiscriminant
                        )
                    );
                let drop = matches!(context, PlaceContext::MutatingUse(MutatingUseContext::Drop));
                if !drop
                    && (context.may_observe_address()
                        || (context.is_mutating_use() && !whole_assignment))
                {
                    log::debug!("unsupported alternative return slot use: {context:?}");
                    self.has_other_writes = true;
                }
            }
        }

        fn visit_var_debug_info(&mut self, _: &rustc_middle::mir::VarDebugInfo<'tcx>) {}
    }

    let mut uses = ReturnPlaceUse {
        has_other_writes: false,
    };
    uses.visit_body(body);
    if uses.has_other_writes {
        return false;
    }
    let mut constructed = false;
    for data in body.basic_blocks.iter() {
        for statement in &data.statements {
            if let StatementKind::SetDiscriminant {
                place,
                variant_index,
            } = &statement.kind
                && place.local == RETURN_PLACE
                && (place.as_local().is_none() || *variant_index == array_variant)
            {
                return false;
            }
            let StatementKind::Assign(assign) = &statement.kind else {
                continue;
            };
            if assign.0.local != RETURN_PLACE {
                continue;
            }
            let Rvalue::Aggregate(kind, _) = &assign.1 else {
                return false;
            };
            if !matches!(&**kind, AggregateKind::Adt(def, variant, ..)
                if *def == expected && *variant != array_variant)
            {
                return false;
            }
            constructed = true;
        }
    }
    constructed
}

fn reborrowed_input(body: &Body<'_>, mut local: Local, mut use_at: Location) -> Option<Local> {
    let mut visited = FxHashSet::default();
    while local.as_usize() > body.arg_count && visited.insert(local) {
        if body.basic_blocks.iter().any(|block| {
            matches!(&block.rapx_terminator().kind, TerminatorKind::Call { destination, .. }
                if destination.local == local)
        }) {
            return None;
        }
        let (definition, value) = body
            .basic_blocks
            .iter_enumerated()
            .flat_map(|(block, data)| {
                data.statements
                    .iter()
                    .enumerate()
                    .map(move |(statement_index, statement)| {
                        (
                            Location {
                                block,
                                statement_index,
                            },
                            statement,
                        )
                    })
            })
            .filter_map(|(location, statement)| {
                let StatementKind::Assign(assign) = &statement.kind else {
                    return None;
                };
                (assign.0.as_local() == Some(local)).then_some((location, &assign.1))
            })
            .exactly_one()
            .ok()?;
        let dominates = if definition.block == use_at.block {
            definition.statement_index < use_at.statement_index
        } else {
            body.basic_blocks
                .dominators()
                .dominates(definition.block, use_at.block)
        };
        if !dominates {
            return None;
        }
        use_at = definition;
        local = match value {
            Rvalue::Ref(_, _, place)
                if matches!(&place.projection[..], [ProjectionElem::Deref]) =>
            {
                place.local
            }
            Rvalue::Use(Operand::Copy(place) | Operand::Move(place), ..) => place.as_local()?,
            _ => return None,
        };
    }
    (local != RETURN_PLACE && local.as_usize() <= body.arg_count).then_some(local)
}

/// The array reaches the return slot without a further read or borrow of the slice.
fn return_after_wrapping<'tcx>(
    tcx: TyCtxt<'tcx>,
    target: &FunctionTarget<'tcx>,
    body: &Body<'tcx>,
    mut block: BasicBlock,
    carrier: Local,
    wrap: Location,
) -> Option<BasicBlock> {
    let mut wrapped = false;
    let mut seen = FxHashSet::default();
    let caller = target.def_id;
    while seen.insert(block) {
        let data = &body.basic_blocks[block];
        for (statement_index, statement) in data.statements.iter().enumerate() {
            match &statement.kind {
                StatementKind::Assign(_)
                    if wrap
                        == (Location {
                            block,
                            statement_index,
                        }) =>
                {
                    wrapped = true
                }
                StatementKind::StorageLive(local) | StatementKind::StorageDead(local)
                    if *local != RETURN_PLACE && (wrapped || *local != carrier) => {}
                StatementKind::Nop => {}
                #[cfg(rapx_mir_storage_alloc)]
                StatementKind::StorageAlloc(_) => {}
                _ => return None,
            }
        }
        match &data.rapx_terminator().kind {
            TerminatorKind::Return if wrapped => return Some(block),
            TerminatorKind::Goto { target, .. } => block = *target,
            TerminatorKind::Drop { place, target, .. }
                if place.as_local().is_some_and(|local| {
                    local != RETURN_PLACE && (wrapped || local != carrier)
                }) && mir_utils::trivial_drop(
                    tcx,
                    caller,
                    place.ty(&body.local_decls, tcx).ty,
                ) =>
            {
                block = *target
            }
            _ => return None,
        }
    }
    None
}
