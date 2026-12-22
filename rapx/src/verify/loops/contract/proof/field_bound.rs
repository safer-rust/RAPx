//! Prove unsigned field bounds and link alignment across loop backedges.

use rustc_middle::{
    mir::{
        AggregateKind, BasicBlock, BinOp, Body, BorrowKind, CastKind, Local, Location, Operand,
        Place, ProjectionElem, Rvalue, StatementKind, TerminatorKind, visit::Visitor,
    },
    ty::{Mutability, Ty, TyCtxt, TyKind},
};

use crate::{
    analysis::{
        dataflow::mir_effects::{
            call_preserves_storage_on_return, call_reborrows_without_writing,
            drop_preserves_other_storage,
        },
        path::graph::PathGraph,
    },
    compat::{FxHashMap, FxHashSet, MirTerminatorExt as _, typing_env_post_analysis},
    contract::{
        ContractExpr, ContractPlace, Property, PropertyArg, PropertyKind, RelOp,
        annotation::instantiated_invariants, place::projected_ty,
    },
    def_ids::{diagnostic_api, other_api, type_ids},
    limit::TargetTimeBudget,
    util::mir_utils,
    vm::outcome::ExecutionStatus,
};

use super::{
    super::LocalUse, LoopProofPath, LoopVerifier, deref_field, entry_paths_to, link_payload_field,
};

#[derive(Clone, Copy, PartialEq, Eq)]
enum LocalValue {
    Bounded,
    Subtraction,
    CheckedSubtraction,
    Receiver,
    BoxData,
    NullLink,
    EntryLinkPayload,
    EntryLinkRaw,
    EntryLinkBox,
    EntryLinkData,
}

impl LocalValue {
    fn follows_entry_link(&self) -> bool {
        matches!(
            self,
            Self::EntryLinkPayload | Self::EntryLinkRaw | Self::EntryLinkBox | Self::EntryLinkData
        )
    }
}

// A rejected call identifies the first unproved effect on a backedge.
// Other unsupported MIR shapes have no call site to report.
type BoundProof = Result<(), Option<BasicBlock>>;

fn mutable_struct_argument<'tcx>(body: &Body<'tcx>, root: Local) -> Option<Ty<'tcx>> {
    let ty = body.local_decls[root].ty;
    ((1..=body.arg_count).contains(&root.as_usize())
        && matches!(ty.kind(), TyKind::Ref(_, _, Mutability::Mut))
        && ty.peel_refs().ty_adt_def()?.is_struct())
    .then_some(ty)
}

fn upper_bound<'a, 'tcx>(
    property: &'a Property<'tcx>,
) -> Option<(&'a ContractPlace, &'a ContractExpr<'tcx>)> {
    let [PropertyArg::Predicates(predicates)] = property.args() else {
        return None;
    };
    let [predicate] = predicates.as_slice() else {
        return None;
    };
    let (lower, upper) = match predicate.op {
        RelOp::Le | RelOp::Lt => (&predicate.lhs, &predicate.rhs),
        RelOp::Ge | RelOp::Gt => (&predicate.rhs, &predicate.lhs),
        _ => return None,
    };
    let ContractExpr::Place(lower) = lower else {
        return None;
    };
    Some((lower, upper))
}

/// Check that normal backedges retain, clear, or copy an aligned optional link.
pub(super) fn preserves_link_alignment<'tcx>(
    graph: &PathGraph<'tcx>,
    property: &Property<'tcx>,
    hypotheses: &[Property<'tcx>],
    paths: &[Vec<usize>],
    limit: usize,
    budget: TargetTimeBudget,
) -> Option<()> {
    let [
        PropertyArg::Expr(ContractExpr::Place(target)),
        PropertyArg::Ty(pointee),
    ] = property.args()
    else {
        return None;
    };
    let index = link_payload_field(target)?;
    let root = Local::from_usize(target.local_base()?);
    let body = graph.cfg.body();
    let tcx = graph.tcx();
    let root_ty = mutable_struct_argument(body, root)?;
    if paths.is_empty() {
        return None;
    }
    let ty = crate::util::mir_utils::projected_field_ty(tcx, root_ty, &[index])?;
    let env = typing_env_post_analysis(tcx, graph.def_id());
    if super::builder::link_target(tcx, ty) != Some(*pointee) || !pointee.is_sized(tcx, env) {
        return None;
    }
    let follows_typed_link = [
        PropertyKind::Typed,
        PropertyKind::Allocated,
        PropertyKind::Owning,
        PropertyKind::Alias,
    ]
    .iter()
    .all(|&kind| {
        hypotheses.iter().any(|fact| {
            fact.kind() == Some(kind)
                && fact.target_place() == Some(target)
                && match kind {
                    PropertyKind::Typed => fact.try_type_arg_at(1) == Some(*pointee),
                    PropertyKind::Allocated => {
                        fact.try_type_arg_at(1) == Some(*pointee)
                            && matches!(
                                fact.args().get(2).and_then(PropertyArg::expr),
                                Some(ContractExpr::Const(1))
                            )
                    }
                    _ => true,
                }
        })
    });
    for path in paths {
        if budget.expired() {
            return None;
        }
        path_preserves_bound(
            graph,
            (root, None, None),
            (index, ty),
            path,
            Some((limit, budget)),
            if follows_typed_link {
                FieldRule::TypedLink
            } else {
                FieldRule::Bound
            },
        )
        .ok()?;
    }
    Some(())
}

/// Match the same field on both sides, with exactly one completed-iteration count.
pub(super) fn countdown_field<'a>(property: &'a Property<'_>) -> Option<&'a ContractPlace> {
    let [PropertyArg::Predicates(predicates)] = property.args() else {
        return None;
    };
    let [predicate] = predicates.as_slice() else {
        return None;
    };
    let (
        ContractExpr::ValueBeforeLoop(initial),
        RelOp::Eq,
        ContractExpr::Binary {
            op: crate::contract::BinOp::Add,
            lhs,
            rhs,
        },
    ) = (&predicate.lhs, predicate.op, &predicate.rhs)
    else {
        return None;
    };
    let ContractExpr::Place(field) = &**lhs else {
        return None;
    };
    (initial == lhs && matches!(&**rhs, ContractExpr::LoopCount)).then_some(field)
}

pub(super) fn preserved<'tcx>(
    graph: &PathGraph<'tcx>,
    property: &Property<'tcx>,
    paths: &[Vec<usize>],
    limit: usize,
    budget: TargetTimeBudget,
) -> BoundProof {
    let countdown = countdown_field(property);
    let (field, upper) = if let Some(field) = countdown {
        (field, None)
    } else {
        let (field, upper) = upper_bound(property).ok_or(None)?;
        (field, Some(upper))
    };
    let root = Local::from_usize(field.local_base().ok_or(None)?);
    let fields = field.plain_field_path().ok_or(None)?;
    let [field_index] = fields.as_slice() else {
        return Err(None);
    };
    let body = graph.cfg.body();
    let tcx = graph.tcx();
    let root_ty = mutable_struct_argument(body, root).ok_or(None)?;
    let ty = projected_ty(tcx, root_ty.peel_refs(), &field.projections).ok_or(None)?;
    if !matches!(ty.kind(), TyKind::Uint(_)) {
        return Err(None);
    }
    let bound = match upper {
        None | Some(ContractExpr::Const(_) | ContractExpr::ValueBeforeLoop(_)) => None,
        Some(ContractExpr::Place(place)) if place.projections.is_empty() => {
            let Some(local) = place.local_base().map(Local::from_usize) else {
                return Err(None);
            };
            if !body.local_decls[local].ty.is_integral() {
                return Err(None);
            }
            Some(local)
        }
        _ => return Err(None),
    };
    if paths.is_empty()
        || bound.is_some() && !super::scalar::scalar_storage_is_private(body)
        || countdown.is_some() && !exclusive_field(graph, root)
    {
        return Err(None);
    }
    for path in paths {
        if budget.expired() {
            return Err(None);
        }
        path_preserves_bound(
            graph,
            (root, bound, None),
            (*field_index, ty),
            path,
            Some((limit, budget)),
            if countdown.is_some() {
                FieldRule::Decrement
            } else {
                FieldRule::Bound
            },
        )?;
    }
    Ok(())
}

impl<'tcx> LoopVerifier<'_, 'tcx> {
    /// Lift a scalar invariant to the receiver field copied into the scalar.
    /// The field starts equal to the scalar, stays bounded during each iteration,
    /// and supplies a new bounded value for the scalar on every backedge.
    pub(super) fn preserves_field_snapshot_bound(
        &mut self,
        property: &Property<'tcx>,
        incoming: &[LoopProofPath<'tcx>],
        backedges: &[LoopProofPath<'tcx>],
    ) -> Option<()> {
        let (lower, ContractExpr::Place(upper)) = upper_bound(property)? else {
            return None;
        };
        if !lower.projections.is_empty() || !upper.projections.is_empty() || backedges.is_empty() {
            return None;
        }
        let graph = self.graph;
        let body = graph.cfg.body();
        let snapshot = Local::from_usize(lower.local_base()?);
        let bound = Local::from_usize(upper.local_base()?);
        let ty = body.local_decls[snapshot].ty;
        if snapshot == bound
            || !matches!(ty.kind(), TyKind::Uint(_))
            || body.local_decls[bound].ty != ty
            || !super::scalar::scalar_storage_is_private(body)
        {
            return None;
        }
        let (receiver, field) = backedges[0]
            .blocks
            .windows(2)
            .flat_map(|edge| &body.basic_blocks[BasicBlock::from_usize(edge[0])].statements)
            .find_map(|statement| {
                let StatementKind::Assign(assign) = &statement.kind else {
                    return None;
                };
                let (_, Rvalue::Use(Operand::Copy(source), ..)) = &**assign else {
                    return None;
                };
                let [
                    ProjectionElem::Deref,
                    ProjectionElem::Field(field, field_ty),
                ] = &source.projection[..]
                else {
                    return None;
                };
                (*field_ty == ty
                    && (1..=body.arg_count).contains(&source.local.as_usize())
                    && matches!(
                        body.local_decls[source.local].ty.kind(),
                        TyKind::Ref(_, _, Mutability::Mut)
                    ))
                .then_some((source.local, field.as_usize()))
            })?;
        let incoming = incoming
            .iter()
            .map(|path| path.blocks.clone())
            .collect::<Vec<_>>();
        for state in self.replay_loop_entries(Some(&incoming)).ok()? {
            let field_value = state.field_value(receiver, &[field])?;
            let snapshot_value = state.local_value(snapshot)?;
            if state.execution_status() != ExecutionStatus::Complete
                || !state.path_implies(&field_value.z3_term.eq(&snapshot_value.z3_term))
            {
                return None;
            }
        }
        let budget = self.cache.budget;
        for path in backedges {
            if budget.expired() {
                return None;
            }
            path_preserves_bound(
                graph,
                (receiver, Some(bound), Some(snapshot)),
                (field, ty),
                &path.blocks,
                Some((self.path_limit, budget)),
                FieldRule::Bound,
            )
            .ok()?;
        }
        Some(())
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum FieldRule {
    Bound,
    TypedLink,
    Decrement,
}

fn path_preserves_bound<'tcx>(
    graph: &PathGraph<'tcx>,
    (root, bound, snapshot): (Local, Option<Local>, Option<Local>),
    (field_index, ty): (usize, Ty<'tcx>),
    path: &[usize],
    check_callee: Option<(usize, TargetTimeBudget)>,
    rule: FieldRule,
) -> BoundProof {
    let follows_typed_link = rule == FieldRule::TypedLink;
    let exact = rule == FieldRule::Decrement;
    let mut decremented = false;
    let body = graph.cfg.body();
    let tcx = graph.tcx();
    let bound_or_receiver = |local| local == root || bound == Some(local);
    let move_allowed = |operand: &Operand<'tcx>| !matches!(operand, Operand::Move(place) if place.is_indirect() || bound_or_receiver(place.local));
    let env = typing_env_post_analysis(tcx, graph.def_id());
    let preserves_alignment =
        super::builder::link_target(tcx, ty).is_some_and(|target| target.is_sized(tcx, env));
    let receiver_field = |place: &Place<'tcx>| deref_field(place).filter(|_| place.local == root);

    let mut locals = FxHashMap::default();
    let mut entry_link_unchanged = follows_typed_link;
    for edge in path.windows(2) {
        let block = BasicBlock::from_usize(edge[0]);
        let next = BasicBlock::from_usize(edge[1]);
        let data = &body.basic_blocks[block];
        if data.is_cleanup {
            return Err(None);
        }
        for statement in &data.statements {
            let local = match &statement.kind {
                StatementKind::Assign(assign) => {
                    let (dest, value) = &**assign;
                    let supported = match value {
                        Rvalue::Use(Operand::Move(p), ..)
                            if deref_field(p).is_some()
                                && matches!(
                                    locals.get(&p.local),
                                    Some(LocalValue::BoxData | LocalValue::EntryLinkData)
                                ) =>
                        {
                            true
                        }
                        Rvalue::Use(operand, ..)
                        | Rvalue::UnaryOp(_, operand)
                        | Rvalue::Cast(_, operand, _) => move_allowed(operand),
                        Rvalue::BinaryOp(_, operands) => {
                            move_allowed(&operands.0) && move_allowed(&operands.1)
                        }
                        Rvalue::Aggregate(_, operands) => operands.iter().all(move_allowed),
                        Rvalue::Ref(..) | Rvalue::RawPtr(..) | Rvalue::Discriminant(..) => true,
                        _ => false,
                    };
                    if !supported {
                        return Err(None);
                    }
                    let below_bound = |operand: &Operand<'tcx>| {
                        operand.place().is_some_and(|place| {
                            receiver_field(&place) == Some(field_index)
                                || match &place.projection[..] {
                                    [] => locals.get(&place.local) == Some(&LocalValue::Bounded),
                                    [ProjectionElem::Field(field, _)] if field.as_usize() == 0 => {
                                        locals.get(&place.local)
                                            == Some(&LocalValue::CheckedSubtraction)
                                    }
                                    _ => false,
                                }
                        })
                    };
                    let clears_link = matches!(value, Rvalue::Use(op, ..)
                        if op.place().and_then(|p| p.as_local())
                            .is_some_and(|l| locals.get(&l) == Some(&LocalValue::NullLink)));
                    let copies_aligned_link = follows_typed_link
                        && check_callee.is_none()
                        && matches!(value, Rvalue::Use(Operand::Copy(source), ..)
                            if locals.get(&source.local) == Some(&LocalValue::EntryLinkData)
                                && aligned_node_link(graph, source, ty));
                    let preserves_bound = matches!(value, Rvalue::Use(op, ..) if below_bound(op))
                        || preserves_alignment && clears_link
                        || copies_aligned_link;
                    if let Some(index) = receiver_field(dest) {
                        if index == field_index {
                            entry_link_unchanged = false;
                            if exact {
                                let Rvalue::Use(op, ..) = value else {
                                    return Err(None);
                                };
                                let src = op.place().ok_or(None)?;
                                if decremented
                                    || locals.get(&src.local)
                                        != Some(&LocalValue::CheckedSubtraction)
                                    || !matches!(&src.projection[..], [ProjectionElem::Field(i, _)] if i.as_usize() == 0)
                                {
                                    return Err(None);
                                }
                                decremented = true;
                            }
                            if !preserves_bound {
                                return Err(None);
                            }
                        }
                        continue;
                    }
                    // None for Option<NonNull<Sized>> is all zero bytes.
                    // An overlapping zero store cannot increase an unsigned value
                    // or set a low alignment bit. Forget temporaries on a possible alias.
                    if dest.is_indirect() && check_callee.is_none() && clears_link {
                        locals.clear();
                        entry_link_unchanged = false;
                        continue;
                    }
                    if dest.is_indirect() || bound_or_receiver(dest.local) {
                        return Err(None);
                    }
                    let checked_sub = matches!(value, Rvalue::BinaryOp(BinOp::SubWithOverflow, operands)
                            if operands.0.ty(&body.local_decls, tcx) == ty && below_bound(&operands.0)
                            && (!exact || (operands.0.place().as_ref().and_then(receiver_field) == Some(field_index)
                                && matches!(&operands.1, Operand::Constant(step)
                                    if mir_utils::eval_const_bits(tcx, graph.def_id(), step.const_) == Some(1)))));
                    let reborrow = matches!(value,
                        Rvalue::Ref(_, BorrowKind::Mut { .. }, place)
                            if place.local == root && matches!(&place.projection[..], [ProjectionElem::Deref]));
                    let copied_entry_link = match value {
                        Rvalue::Use(operand, ..) => operand
                            .place()
                            .and_then(|place| place.as_local())
                            .and_then(|local| locals.get(&local).copied())
                            .filter(LocalValue::follows_entry_link),
                        _ => None,
                    };
                    let kind = if dest.as_local().is_none() {
                        None
                    } else if let Rvalue::Cast(CastKind::BoxDerefTransmute, operand, _) = value {
                        Some(
                            if operand.place().is_some_and(|place| {
                                locals.get(&place.local) == Some(&LocalValue::EntryLinkBox)
                            }) {
                                LocalValue::EntryLinkData
                            } else {
                                LocalValue::BoxData
                            },
                        )
                    } else if entry_link_unchanged
                        && check_callee.is_none()
                        && matches!(value, Rvalue::Use(Operand::Copy(source), ..)
                            if source.local == root
                                && matches!(&source.projection[..], [
                                    ProjectionElem::Deref, ProjectionElem::Field(field, _),
                                    ProjectionElem::Downcast(_, variant), ProjectionElem::Field(payload, _)
                                ] if field.as_usize() == field_index && variant.as_usize() == 1
                                    && payload.as_usize() == 0))
                    {
                        Some(LocalValue::EntryLinkPayload)
                    } else if copied_entry_link.is_some() {
                        copied_entry_link
                    } else if matches!(value, Rvalue::Aggregate(kind, ops) if ops.is_empty()
                        && matches!(&**kind, AggregateKind::Adt(_, v, ..) if v.as_usize() == 0))
                        && super::builder::link_target(tcx, body.local_decls[dest.local].ty)
                            .is_some_and(|node| node.is_sized(tcx, env))
                    {
                        Some(LocalValue::NullLink)
                    } else if preserves_bound {
                        Some(LocalValue::Bounded)
                    } else if checked_sub {
                        Some(LocalValue::Subtraction)
                    } else if reborrow {
                        Some(LocalValue::Receiver)
                    } else {
                        None
                    };
                    if let Rvalue::Use(Operand::Move(place), ..) = value
                        && place.as_local().is_some()
                    {
                        locals.remove(&place.local);
                    }
                    if let Some(kind) = kind {
                        locals.insert(dest.local, kind);
                    } else {
                        locals.remove(&dest.local);
                    }
                    continue;
                }
                StatementKind::StorageLive(local) | StatementKind::StorageDead(local) => *local,
                StatementKind::Nop => continue,
                _ => return Err(None),
            };
            if bound_or_receiver(local) {
                return Err(None);
            }
            locals.remove(&local);
        }
        match &data.rapx_terminator().kind {
            TerminatorKind::Goto { .. } => {}
            TerminatorKind::SwitchInt { discr, .. } if move_allowed(discr) => {}
            TerminatorKind::Assert {
                cond,
                expected,
                target,
                ..
            } if *target == next && move_allowed(cond) => {
                if !expected
                    && let Some(place) = cond.place()
                    && matches!(&place.projection[..], [ProjectionElem::Field(field, _)] if field.as_usize() == 1)
                    && locals.get(&place.local) == Some(&LocalValue::Subtraction)
                {
                    locals.insert(place.local, LocalValue::CheckedSubtraction);
                }
            }
            TerminatorKind::Call {
                func,
                args,
                destination,
                target: Some(target),
                ..
            } if *target == next
                && destination.as_local().is_some()
                && !bound_or_receiver(destination.local)
                && args.iter().all(|arg| move_allowed(&arg.node))
                && (call_preserves_storage_on_return(tcx, graph.def_id(), func)
                    || check_callee.is_some()
                        && func
                            .const_fn_def()
                            .is_some_and(|(did, _)| diagnostic_api::is_drop(tcx, did))
                        && exclusive_field(graph, root)
                    || check_callee.is_none()
                        && call_reborrows_without_writing(
                            tcx,
                            graph.def_id(),
                            func,
                            args,
                            false,
                        )
                    || check_callee.is_none() && global_box_deallocation(graph, func, args)
                    || check_callee.is_some_and(|(limit, budget)| {
                        let [receiver] = &args[..] else { return false };
                        let valid = receiver
                            .node
                            .place()
                            .and_then(|place| place.as_local())
                            .is_some_and(|local| {
                                local == root || locals.get(&local) == Some(&LocalValue::Receiver)
                            })
                            && (!exact
                                || !decremented
                                    && takes_some_edge(
                                        body,
                                        *target,
                                        destination.local,
                                        path,
                                        block,
                                    ))
                            && callee_preserves_bound(
                                graph,
                                func,
                                body.local_decls[root].ty,
                                (field_index, ty),
                                limit,
                                budget,
                                rule,
                            );
                        decremented |= valid && exact;
                        valid
                    })) =>
            {
                let link_result = followed_link_call(tcx, func, args, &locals);
                locals.retain(|_, value| !value.follows_entry_link());
                locals.remove(&destination.local);
                for arg in args {
                    if let Operand::Move(place) = &arg.node {
                        locals.remove(&place.local);
                    }
                }
                if let Some(value) = link_result {
                    locals.insert(destination.local, value);
                } else if follows_typed_link
                    && !call_preserves_storage_on_return(tcx, graph.def_id(), func)
                {
                    entry_link_unchanged = false;
                }
            }
            TerminatorKind::Call { .. } => return Err(Some(block)),
            TerminatorKind::Drop { place, target, .. }
                if *target == next
                    && !place.is_indirect()
                    && !bound_or_receiver(place.local)
                    && drop_preserves_other_storage(
                        tcx,
                        env,
                        place.ty(&body.local_decls, tcx).ty,
                    ) =>
            {
                locals.remove(&place.local);
                locals.retain(|_, value| !value.follows_entry_link());
                entry_link_unchanged = false;
            }
            TerminatorKind::Return if block == next => {}
            _ => return Err(None),
        }
    }
    if exact && !decremented {
        return Err(None);
    }
    if snapshot.is_some_and(|local| locals.get(&local) != Some(&LocalValue::Bounded)) {
        return Err(None);
    }
    Ok(())
}

/// Follow the original receiver link through the standard pointer conversion
/// and Box reconstruction. No facts about other Box values follow this route.
fn followed_link_call<'tcx>(
    tcx: TyCtxt<'tcx>,
    func: &Operand<'tcx>,
    args: &[crate::compat::Spanned<Operand<'tcx>>],
    locals: &FxHashMap<Local, LocalValue>,
) -> Option<LocalValue> {
    let (callee, _) = func.const_fn_def()?;
    let [arg] = args else { return None };
    let local = arg.node.place()?.as_local()?;
    match locals.get(&local)? {
        LocalValue::EntryLinkPayload
            if tcx.item_name(callee).as_str() == "as_ptr"
                && tcx.inherent_impl_of_assoc(callee).is_some_and(|imp| {
                    tcx.type_of(imp)
                        .instantiate_identity()
                        .skip_norm_wip()
                        .ty_adt_def()
                        .is_some_and(|adt| type_ids::is_std_nonnull(adt.did()))
                }) =>
        {
            Some(LocalValue::EntryLinkRaw)
        }
        LocalValue::EntryLinkRaw if other_api::is_box_method(tcx, callee, &["from_raw"]) => {
            Some(LocalValue::EntryLinkBox)
        }
        _ => None,
    }
}

fn aligned_node_link<'tcx>(
    graph: &PathGraph<'tcx>,
    source: &Place<'tcx>,
    link_ty: Ty<'tcx>,
) -> bool {
    let [
        ProjectionElem::Deref,
        ProjectionElem::Field(source_index, source_ty),
    ] = &source.projection[..]
    else {
        return false;
    };
    let tcx = graph.tcx();
    let body = graph.cfg.body();
    let Some(node_ty) = mir_utils::pointee_ty(body.local_decls[source.local].ty) else {
        return false;
    };
    *source_ty == link_ty
        && instantiated_invariants(tcx, graph.def_id(), node_ty)
            .iter()
            .any(|fact| {
                fact.kind() == Some(PropertyKind::Align)
                    && fact.try_type_arg_at(1) == super::builder::link_target(tcx, link_ty)
                    && fact.target_place().and_then(link_payload_field)
                        == Some(source_index.as_usize())
            })
}

/// An opaque destructor can change reachable heap objects. It cannot write
/// an ordinary integer field of an exclusive argument on a defined execution
/// unless the function gives it access derived from that argument.
fn exclusive_field(graph: &PathGraph<'_>, root: Local) -> bool {
    let tcx = graph.tcx();
    let body = graph.cfg.body();
    let env = typing_env_post_analysis(tcx, graph.def_id());
    let TyKind::Ref(_, ty, Mutability::Mut) = body.local_decls[root].ty.kind() else {
        return false;
    };
    ty.is_adt()
        && ty.is_unpin(tcx, env)
        && ty.is_unsafe_unpin(tcx, env)
        && receiver_confined(tcx, body, root, true)
}

/// Check the entire function, including paths before the loop. Permit field
/// loads and stores, and one level of direct calls with a nonescaping receiver.
fn receiver_confined<'tcx>(
    tcx: TyCtxt<'tcx>,
    body: &Body<'tcx>,
    root: Local,
    allow_call: bool,
) -> bool {
    let locals = FxHashSet::from_iter([root]);
    let mut uses = LocalUse {
        locals: &locals,
        found: false,
    };
    let field = |p: &Place<'tcx>| {
        p.local == root
            && matches!(
                &p.projection[..],
                [ProjectionElem::Deref, ProjectionElem::Field(..), ..]
            )
    };
    for (bb, data) in body.basic_blocks.iter_enumerated() {
        let term = data.rapx_terminator();
        let mut receiver = root;
        for (statement_index, stmt) in data.statements.iter().enumerate() {
            let loc = Location {
                block: bb,
                statement_index,
            };
            if let StatementKind::Assign(assign) = &stmt.kind {
                let (dest, value) = &**assign;
                if field(dest) {
                    uses.visit_rvalue(value, loc);
                    continue;
                }
                if dest.local != root {
                    match value {
                        Rvalue::Discriminant(p) | Rvalue::Use(Operand::Copy(p), ..) if field(p) => {
                            continue;
                        }
                        Rvalue::BinaryOp(_, ops)
                            if matches!(&ops.0, Operand::Copy(p) if field(p))
                                && matches!(ops.1, Operand::Constant(_)) =>
                        {
                            continue;
                        }
                        Rvalue::Ref(_, BorrowKind::Mut { .. }, p)
                            if allow_call
                                && p.local == root
                                && matches!(&p.projection[..], [ProjectionElem::Deref])
                                && statement_index + 1 == data.statements.len()
                                && let Some(temp) = dest.as_local()
                                && single_call_borrow(body, loc, temp) =>
                        {
                            receiver = temp;
                            continue;
                        }
                        _ => {}
                    }
                }
            }
            uses.visit_statement(stmt, loc);
        }
        if allow_call
            && let TerminatorKind::Call {
                func,
                args,
                destination,
                ..
            } = &term.kind
            && let [arg] = &args[..]
            && arg.node.place().and_then(|p| p.as_local()) == Some(receiver)
            && destination
                .as_local()
                .is_some_and(|d| d != root && d != receiver)
            && let Some((did, _)) = func.const_fn_def()
            && tcx.inherent_impl_of_assoc(did).is_some()
            && tcx.is_mir_available(did)
        {
            let callee = tcx.optimized_mir(did);
            if callee.arg_count != 1 || !receiver_confined(tcx, callee, Local::from_usize(1), false)
            {
                return false;
            }
        } else if receiver != root {
            return false;
        } else if let TerminatorKind::Assert { cond, msg, .. } = &term.kind
            && matches!(&**msg, rustc_middle::mir::AssertKind::Overflow(
                BinOp::Sub, Operand::Copy(p), Operand::Constant(_)
            ) if field(p))
        {
            // The compiler repeats the integer read in the overflow diagnostic.
            uses.visit_operand(cond, body.terminator_loc(bb));
        } else {
            uses.visit_terminator(term, body.terminator_loc(bb));
        }
        if uses.found {
            return false;
        }
    }
    true
}

fn single_call_borrow(body: &Body<'_>, origin: Location, local: Local) -> bool {
    if local.as_usize() <= body.arg_count {
        return false;
    }
    let locals = FxHashSet::from_iter([local]);
    let mut uses = LocalUse {
        locals: &locals,
        found: false,
    };
    for (block, data) in body.basic_blocks.iter_enumerated() {
        for (statement_index, stmt) in data.statements.iter().enumerate() {
            let loc = Location {
                block,
                statement_index,
            };
            if loc != origin
                && !matches!(
                    stmt.kind,
                    StatementKind::StorageLive(_) | StatementKind::StorageDead(_)
                )
            {
                uses.visit_statement(stmt, loc);
            }
        }
        if block != origin.block {
            uses.visit_terminator(data.rapx_terminator(), body.terminator_loc(block));
        }
    }
    !uses.found
}

/// The compiler calls Box's own Drop implementation after moving the
/// payload out. This only covers freeing global storage. Any payload drop
/// or allocator callback must still pass its own effect check.
pub(super) fn global_box_deallocation<'tcx>(
    graph: &PathGraph<'tcx>,
    func: &Operand<'tcx>,
    args: &[crate::compat::Spanned<Operand<'tcx>>],
) -> bool {
    let tcx = graph.tcx();
    let [arg] = args else { return false };
    let ty = arg.node.ty(&graph.cfg.body().local_decls, tcx);
    let Some((callee, substs)) = func.const_fn_def() else {
        return false;
    };
    let env = typing_env_post_analysis(tcx, graph.def_id());
    rustc_middle::ty::Instance::try_resolve(tcx, env, callee, substs)
        .ok()
        .flatten()
        .is_some_and(|inst| {
            other_api::is_global_box_destructor(tcx, inst.def_id(), ty)
                && other_api::uses_default_global_allocator(tcx)
        })
}

/// Only a successful Option return can contribute a backedge of a while-let loop.
fn takes_some_edge(
    body: &Body<'_>,
    target: BasicBlock,
    result: Local,
    path: &[usize],
    call: BasicBlock,
) -> bool {
    let data = &body.basic_blocks[target];
    let mut statements = data
        .statements
        .iter()
        .filter(|s| !matches!(s.kind, StatementKind::StorageDead(_) | StatementKind::Nop));
    let (Some(stmt), None) = (statements.next(), statements.next()) else {
        return false;
    };
    let StatementKind::Assign(a) = &stmt.kind else {
        return false;
    };
    let TerminatorKind::SwitchInt { discr, targets, .. } = &data.rapx_terminator().kind else {
        return false;
    };
    matches!(&a.1, Rvalue::Discriminant(p) if p.as_local() == Some(result))
        && a.0.as_local().is_some()
        && discr.place() == Some(a.0)
        && targets.target_for_value(0) != targets.target_for_value(1)
        && path.windows(3).any(|w| {
            w == [
                call.as_usize(),
                target.as_usize(),
                targets.target_for_value(1).as_usize(),
            ]
        })
}

/// A final None assignment exits the while-let without advancing LoopCount.
/// Any intervening effect leaves the path subject to the decrement check.
fn returns_none(body: &Body<'_>, path: &[usize]) -> bool {
    for &bb in path.iter().rev() {
        let data = &body.basic_blocks[BasicBlock::from_usize(bb)];
        if !matches!(
            data.rapx_terminator().kind,
            TerminatorKind::Goto { .. } | TerminatorKind::Return
        ) {
            return false;
        }
        for stmt in data.statements.iter().rev() {
            match &stmt.kind {
                StatementKind::StorageDead(_) | StatementKind::Nop => continue,
                StatementKind::Assign(a)
                    if a.0.as_local() == Some(rustc_middle::mir::RETURN_PLACE) =>
                {
                    return matches!(&a.1, Rvalue::Aggregate(kind, _) if matches!(&**kind, AggregateKind::Adt(_, v, ..) if v.as_usize() == 0));
                }
                _ => return false,
            }
        }
    }
    false
}

/// Independently check a direct call on the same receiver. The summary
/// covers every normal return of the callee and has no recursive call rules.
fn callee_preserves_bound<'tcx>(
    caller: &PathGraph<'tcx>,
    func: &Operand<'tcx>,
    caller_receiver: Ty<'tcx>,
    (field, ty): (usize, Ty<'tcx>),
    limit: usize,
    budget: TargetTimeBudget,
    rule: FieldRule,
) -> bool {
    let tcx = caller.tcx();
    let Some((callee, _)) = func.const_fn_def() else {
        return false;
    };
    if budget.expired() || !tcx.is_mir_available(callee) {
        return false;
    }
    let graph = PathGraph::new(tcx, callee);
    let body = graph.cfg.body();
    if rule == FieldRule::Decrement
        && !body.return_ty().ty_adt_def().is_some_and(|adt| {
            crate::def_ids::lang_api::matches(
                tcx,
                adt.did(),
                crate::def_ids::lang_api::LangItem::Option,
            )
        })
    {
        return false;
    }
    if body.arg_count != 1 {
        return false;
    }
    let root = Local::from_usize(1);
    let receiver_ty = body.local_decls[root].ty;
    if !matches!(receiver_ty.kind(), TyKind::Ref(_, _, Mutability::Mut))
        || receiver_ty.peel_refs().ty_adt_def() != caller_receiver.peel_refs().ty_adt_def()
        || crate::util::mir_utils::projected_field_ty(tcx, receiver_ty, &[field]) != Some(ty)
    {
        return false;
    }
    let mut remaining = limit;
    let mut saw_return = false;
    for (block, data) in body.basic_blocks.iter_enumerated() {
        if !matches!(data.rapx_terminator().kind, TerminatorKind::Return) {
            continue;
        }
        let end = block.as_usize();
        let Some(paths) = entry_paths_to(&graph, end, remaining, budget) else {
            return false;
        };
        remaining -= paths.len();
        for mut path in paths {
            // Include assignments in the return block.
            path.push(end);
            if rule == FieldRule::Decrement && returns_none(body, &path) {
                continue;
            }
            saw_return = true;
            if budget.expired()
                || path_preserves_bound(&graph, (root, None, None), (field, ty), &path, None, rule)
                    .is_err()
            {
                return false;
            }
        }
    }
    saw_return
}
