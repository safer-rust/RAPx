//! A private doubly linked representation starts empty. Its only mutations are
//! an append of a fresh terminal Box or removal of one end with the reverse
//! link cleared. Check both directions since later operations can use either.
use super::super::field_bound::global_box_deallocation;
use super::*;
use rustc_hir::def::DefKind;

fn other_link<'tcx>(
    tcx: TyCtxt<'tcx>,
    ty: Ty<'tcx>,
    node: Ty<'tcx>,
    first: usize,
) -> Option<usize> {
    let TyKind::Adt(adt, args) = ty.kind() else {
        return None;
    };
    if !adt.is_struct() || !adt.did().is_local() || tcx.visibility(adt.did()).is_public() {
        return None;
    }
    let mut second = None;
    for (i, f) in adt.non_enum_variant().fields.iter().enumerate() {
        if f.vis.is_public() {
            return None;
        }
        let t = mir_utils::field_ty(tcx, f, args);
        if builder::link_target(tcx, t) == Some(node) {
            if i != first && second.replace(i).is_some() {
                return None;
            }
        } else if ty == node {
            if !matches!(t.kind(), TyKind::Param(_)) {
                return None;
            }
        } else if !t.is_usize() && !t.ty_adt_def().is_some_and(|a| a.is_phantom_data()) {
            return None;
        }
    }
    second
}

fn mentions(ty: Ty<'_>, id: DefId) -> bool {
    ty.walk().any(|arg| matches!(arg.kind(), GenericArgKind::Type(t) if t.ty_adt_def().is_some_and(|adt| adt.did() == id)))
}

pub(super) fn prove<'tcx>(
    tcx: TyCtxt<'tcx>,
    drop: DefId,
    list: Ty<'tcx>,
    node: Ty<'tcx>,
    head: usize,
    next: usize,
    limit: usize,
    budget: TargetTimeBudget,
) -> Option<usize> {
    let tail = other_link(tcx, list, node, head)?;
    let prev = other_link(tcx, node, node, next)?;
    let shape = BuilderChain {
        head,
        tail,
        next,
        prev: Some(prev),
    };
    let owner = list.ty_adt_def()?.did();
    let element = node.ty_adt_def()?;
    if element.has_dtor(tcx) {
        return None;
    }
    let mut empty = false;
    let mut append = false;
    let ends = FxHashMap::from_iter([(head, node), (tail, node)]);
    for local in tcx.mir_keys(()) {
        let did = local.to_def_id();
        if did == drop {
            continue;
        }
        if budget.expired() {
            return None;
        }
        if !matches!(
            tcx.def_kind(did),
            DefKind::AssocFn | DefKind::Fn | DefKind::Closure
        ) {
            if matches!(
                tcx.def_kind(did),
                DefKind::Const | DefKind::AssocConst | DefKind::Static { .. }
            ) {
                let ty = tcx.type_of(did).instantiate_identity().skip_norm_wip();
                if mentions(ty, owner) || mentions(ty, element.did()) {
                    return None;
                }
            }
            continue;
        }
        let body = tcx.optimized_mir(did);
        if !body
            .local_decls
            .iter()
            .any(|d| mentions(d.ty, owner) || mentions(d.ty, element.did()))
        {
            continue;
        }
        // Keep the proof local to an encapsulated implementation. A helper,
        // external constructor or escaping node requires a separate summary.
        if !matches!(tcx.def_kind(did), DefKind::AssocFn)
            || tcx
                .type_of(tcx.inherent_impl_of_assoc(did)?)
                .instantiate_identity()
                .skip_norm_wip()
                != list
            || mentions(body.return_ty(), element.did())
            || body
                .args_iter()
                .any(|l| mentions(body.local_decls[l].ty, element.did()))
            || body.return_ty() != list && mentions(body.return_ty(), owner)
            || body
                .args_iter()
                .skip(1)
                .any(|l| mentions(body.local_decls[l].ty, owner))
        {
            return None;
        }
        let writes = body.basic_blocks.iter().any(|bb| {
            bb.statements
                .iter()
                .any(|s| matches!(&s.kind, StatementKind::Assign(a) if a.0.is_indirect()))
        });
        if !writes {
            empty |= framed(tcx, body, list, node, shape)?;
            continue;
        }
        let root = Local::from_usize(1);
        if body.arg_count == 0
            || !matches!(body.local_decls[root].ty.kind(),TyKind::Ref(_,_,Mutability::Mut) if body.local_decls[root].ty.peel_refs()==list)
            || mentions(body.return_ty(), owner)
        {
            return None;
        }
        match body.arg_count {
            2 if body.return_ty().is_unit()
                && matches!(
                    body.local_decls[Local::from_usize(2)].ty.kind(),
                    TyKind::Param(_)
                ) => {}
            1 if crate::contract::place::option_payload(tcx, body.return_ty())
                .is_some_and(|(_, t)| matches!(t.kind(), TyKind::Param(_))) => {}
            _ => return None,
        }
        let graph = PathGraph::new(tcx, did);
        let mut remaining = limit;
        let mut covered = FxHashSet::default();
        for (bb, data) in body.basic_blocks.iter_enumerated() {
            if data.is_cleanup {
                // Unwinding may drop the detached payload and deallocate
                // its box, but may never change the remaining links.
                if data.statements.iter().any(
                    |s| !matches!(&s.kind, StatementKind::Assign(a) if a.0.as_local().is_some()),
                ) {
                    return None;
                }
                match &data.rapx_terminator().kind {
                    TerminatorKind::Goto { .. } | TerminatorKind::UnwindResume => {}
                    TerminatorKind::Drop { place, .. }
                        if matches!(
                            body.local_decls[place.as_local()?].ty.kind(),
                            TyKind::Param(_)
                        ) => {}
                    TerminatorKind::Call { func, args, .. }
                        if global_box_deallocation(&graph, func, args) => {}
                    _ => return None,
                }
            }
            if !matches!(data.rapx_terminator().kind, TerminatorKind::Return) {
                continue;
            }
            let paths = entry_paths_to(&graph, bb.as_usize(), remaining, budget)?;

            remaining -= paths.len();
            for path in paths {
                covered.extend(path.iter().copied());
                match body.arg_count {
                    2 => {
                        builder::append_effect(&graph, &path, &ends, Some(shape))?;
                        append = true;
                    }
                    1 => {
                        remove_end(&graph, &path, shape)?;
                    }
                    _ => return None,
                }
            }
        }
        // No mutation confined to a diverging path may evade the return checks.
        if covered.is_empty()
            || body.basic_blocks.iter_enumerated().any(|(bb, data)| {
                !data.is_cleanup
                    && !covered.contains(&bb.as_usize())
                    && !(data.statements.is_empty()
                        && matches!(data.rapx_terminator().kind, TerminatorKind::Unreachable))
            })
        {
            return None;
        }
    }
    (empty && append && !budget.expired()).then_some(tail)
}

// Methods with no indirect stores may inspect payloads or compose already
// checked operations. The only direct aggregate constructor must start empty.
fn framed<'tcx>(
    tcx: TyCtxt<'tcx>,
    body: &Body<'tcx>,
    list: Ty<'tcx>,
    node: Ty<'tcx>,
    shape: BuilderChain,
) -> Option<bool> {
    let mut empty = false;
    let owner = list.ty_adt_def()?.did();
    let element = node.ty_adt_def()?.did();
    let protected = |ty| mentions(ty, owner) || mentions(ty, element);
    for data in body.basic_blocks.iter() {
        let mut absent = FxHashSet::default();
        for stmt in &data.statements {
            let a = match &stmt.kind {
                StatementKind::StorageLive(_)
                | StatementKind::StorageDead(_)
                | StatementKind::Nop => continue,
                StatementKind::Assign(a) => a,
                _ => return None,
            };
            let dst = a.0.as_local()?;
            let ty = body.local_decls[dst].ty;
            absent.remove(&dst);
            match &a.1 {
                Rvalue::Aggregate(kind, ops) if ty == list => {
                    if !matches!(&**kind,AggregateKind::Adt(id,..) if *id==owner)
                        || ![shape.head, shape.tail].iter().all(|i| {
                            ops.get(rustc_abi::FieldIdx::from_usize(*i))
                                .and_then(Operand::place)
                                .and_then(|p| p.as_local())
                                .is_some_and(|l| absent.contains(&l))
                        })
                    {
                        return None;
                    }
                    empty = true;
                }
                Rvalue::Aggregate(_, ops)
                    if builder::link_target(tcx, ty) == Some(node) && ops.is_empty() =>
                {
                    absent.insert(dst);
                }
                Rvalue::Use(op, ..)
                    if op
                        .place()
                        .is_some_and(|p| p.ty(&body.local_decls, tcx).ty == ty) => {}
                Rvalue::Ref(_, _, p) if p.as_local().is_some() || !protected(ty) => {}
                Rvalue::Ref(_, BorrowKind::Mut { .. }, p)
                    if matches!(&p.projection[..], [ProjectionElem::Deref])
                        && ty.peel_refs() == list => {}
                Rvalue::RawPtr(_, p)
                    if !protected(ty) && !protected(p.ty(&body.local_decls, tcx).ty) => {}
                Rvalue::Discriminant(_)
                | Rvalue::BinaryOp(..)
                | Rvalue::Use(Operand::Constant(_), ..)
                    if !protected(ty) => {}
                Rvalue::Aggregate(_, ops)
                    if !protected(ty)
                        && ops
                            .iter()
                            .all(|op| !protected(op.ty(&body.local_decls, tcx))) => {}
                Rvalue::Aggregate(_, ops)
                    if ty.ty_adt_def().is_some_and(|a| a.is_phantom_data()) && ops.is_empty() => {}
                _ => return None,
            }
        }
        match &data.rapx_terminator().kind {
            TerminatorKind::Call {
                func,
                args,
                destination,
                ..
            } => {
                destination.as_local()?;
                let id = func.const_fn_def()?.0;
                if protected(body.local_decls[destination.local].ty)
                    || args
                        .iter()
                        .any(|a| protected(a.node.ty(&body.local_decls, tcx)))
                {
                    if !nonnull_method(tcx, id, "as_ref")
                        && !(id.is_local()
                            && tcx.inherent_impl_of_assoc(id).is_some_and(|imp| {
                                tcx.type_of(imp).instantiate_identity().skip_norm_wip() == list
                            })
                            && tcx.is_mir_available(id))
                    {
                        return None;
                    }
                }
            }
            TerminatorKind::Drop { place, .. }
                if place.as_local().is_some()
                    && !mentions(body.local_decls[place.local].ty, element) => {}
            TerminatorKind::SwitchInt { .. }
            | TerminatorKind::Goto { .. }
            | TerminatorKind::Return
            | TerminatorKind::UnwindResume
            | TerminatorKind::Unreachable => {}
            _ => return None,
        }
    }
    Some(empty)
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Source {
    EndTag(usize),
    End,
    Raw,
    Boxed,
    Node,
    Adjacent,
    AdjacentTag,
    Neighbor,
    Borrow,
    View,
    Empty,
    BoxBorrow,
    Other,
}

/// Check a complete removal path in either direction. The only permitted
/// link stores advance the chosen end and clear its new outward link (or
/// clear the opposite end when the removed node was the last).
fn remove_end<'tcx>(graph: &PathGraph<'tcx>, path: &[usize], shape: BuilderChain) -> Option<()> {
    use Source::*;
    let tcx = graph.tcx();
    let body = graph.cfg.body();
    let root = Local::from_usize(1);
    let mut locals = FxHashMap::default();
    let mut direction = None;
    let mut adjacent = None;
    let mut removed = false;
    let mut released = false;
    let mut updated = false;
    let mut repaired = false;
    for (pos, &bb) in path.iter().enumerate() {
        let data = &body.basic_blocks[BasicBlock::from_usize(bb)];
        if data.is_cleanup {
            return None;
        }
        for stmt in &data.statements {
            let a = match &stmt.kind {
                StatementKind::StorageLive(_)
                | StatementKind::StorageDead(_)
                | StatementKind::Nop => continue,
                StatementKind::Assign(a) => a,
                _ => return None,
            };
            let (dst, rhs) = &**a;
            if dst.is_indirect() {
                let (end, opposite, _, reverse) = direction?;
                let i = deref_field(dst)?;
                let Rvalue::Use(op, ..) = rhs else {
                    return None;
                };
                if dst.local == root && dst.ty(&body.local_decls, tcx).ty.is_usize() && repaired {
                    continue;
                }
                match *locals.get(&op.place()?.as_local()?)? {
                    Adjacent if dst.local == root && i == end && !updated => updated = true,
                    Empty
                        if updated
                            && !repaired
                            && match adjacent? {
                                true => locals.get(&dst.local) == Some(&View) && i == reverse,
                                false => dst.local == root && i == opposite,
                            } =>
                    {
                        repaired = true
                    }
                    _ => return None,
                }
                continue;
            }
            let dst = dst.as_local()?;
            if dst == root || locals.contains_key(&dst) {
                return None;
            }
            let ty = body.local_decls[dst].ty;
            let origin = match rhs {
                Rvalue::Discriminant(p) if p.local == root => EndTag(deref_field(p)?),
                Rvalue::Discriminant(p) if locals.get(&p.as_local()?) == Some(&Adjacent) => {
                    AdjacentTag
                }
                Rvalue::Use(op, ..) if op.place().is_some() => {
                    let p = op.place()?;
                    if let Some(l) = p.as_local() {
                        *locals.get(&l)?
                    } else if p.local == root
                        && matches!(&p.projection[..],
                        [ProjectionElem::Deref,ProjectionElem::Field(i,_),ProjectionElem::Downcast(_,v),ProjectionElem::Field(k,_)]
                        if i.as_usize()==direction?.0 && v.as_usize()==1 && k.as_usize()==0)
                    {
                        End
                    } else if locals.get(&p.local) == Some(&Node)
                        && deref_field(&p) == Some(direction?.2)
                    {
                        Adjacent
                    } else if is_some_payload(&p)
                        && locals.get(&p.local) == Some(&Adjacent)
                        && adjacent == Some(true)
                    {
                        Neighbor
                    } else if matches!(ty.kind(), TyKind::Param(_)) {
                        Other
                    } else {
                        return None;
                    }
                }
                Rvalue::Cast(rustc_middle::mir::CastKind::BoxDerefTransmute, op, _)
                    if locals.get(&op.place()?.local) == Some(&Boxed) =>
                {
                    Node
                }
                Rvalue::Ref(_, BorrowKind::Mut { .. }, p) => match locals.get(&p.as_local()?)? {
                    Neighbor => Borrow,
                    Boxed => BoxBorrow,
                    _ => return None,
                },
                Rvalue::Aggregate(_, ops)
                    if builder::link_target(tcx, ty).is_some() && ops.is_empty() =>
                {
                    Empty
                }
                Rvalue::Cast(..)
                | Rvalue::Use(Operand::Constant(_), ..)
                | Rvalue::Aggregate(..)
                | Rvalue::BinaryOp(..)
                | Rvalue::UnaryOp(..) => Other,
                _ => return None,
            };
            locals.insert(dst, origin);
        }
        let next = path.get(pos + 1).copied().map(BasicBlock::from_usize);
        match &data.rapx_terminator().kind {
            TerminatorKind::SwitchInt { discr, targets, .. } => {
                let present = if targets.target_for_value(1) == targets.target_for_value(0) {
                    return None;
                } else if next == Some(targets.target_for_value(1)) {
                    true
                } else if next == Some(targets.target_for_value(0)) {
                    false
                } else {
                    return None;
                };
                match *locals.get(&discr.place()?.as_local()?)? {
                    EndTag(i) if direction.is_none() && present && i == shape.head => {
                        direction = Some((i, shape.tail, shape.next, shape.prev?))
                    }
                    EndTag(i) if direction.is_none() && present && i == shape.tail => {
                        direction = Some((i, shape.head, shape.prev?, shape.next))
                    }
                    EndTag(_) if !present && direction.is_none() => {}
                    AdjacentTag if updated && adjacent.is_none() => adjacent = Some(present),
                    _ => return None,
                }
            }
            TerminatorKind::Call {
                func,
                args,
                destination,
                target,
                ..
            } if *target == next => {
                let [arg] = &args[..] else { return None };
                let did = func.const_fn_def()?.0;
                let dst = destination.as_local()?;
                if dst == root || locals.contains_key(&dst) {
                    return None;
                }
                let source = match *locals.get(&arg.node.place()?.as_local()?)? {
                    End if nonnull_method(tcx, did, "as_ptr") => Raw,
                    Raw if !removed && other_api::is_box_method(tcx, did, &["from_raw"]) => {
                        removed = true;
                        Boxed
                    }
                    Borrow if nonnull_method(tcx, did, "as_mut") => View,
                    BoxBorrow
                        if !released && repaired && global_box_deallocation(graph, func, args) =>
                    {
                        released = true;
                        Other
                    }
                    _ => return None,
                };
                locals.insert(dst, source);
            }
            TerminatorKind::Goto { .. } => {}
            TerminatorKind::Assert { target, unwind, .. }
                if next == Some(*target)
                    && (!removed || repaired || *unwind == UnwindAction::Unreachable) => {}
            TerminatorKind::Return
                if next.is_none() && (!removed || updated && repaired && released) =>
            {
                return Some(());
            }
            _ => return None,
        }
    }
    None
}
