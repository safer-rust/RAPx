//! Infer a predecessor check and a final endpoint comparison from one loop step.
use super::*;
use rustc_middle::mir::{BinOp, Place, RETURN_PLACE};

#[derive(Clone, Copy)]
pub(crate) struct Links<T> {
    pub ends: [T; 2],
    pub edges: [usize; 2], // predecessor, successor
}

pub(crate) fn field(p: Place<'_>) -> Option<usize> {
    match &p.projection[..] {
        [ProjectionElem::Deref, ProjectionElem::Field(i, _)] => Some(i.as_usize()),
        _ => None,
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Symbol<'tcx> {
    Current,
    Prior,
    Neighbor(usize),
    Endpoint(Place<'tcx>),
    Final(Place<'tcx>),
    Test(bool),
}

pub(crate) fn infer<'tcx>(tcx: TyCtxt<'tcx>, id: DefId) -> Option<Links<Place<'tcx>>> {
    use Symbol::*;
    if !eligible(tcx, id) {
        return None;
    }
    let body = tcx.optimized_mir(id);
    let receiver = Local::from_usize(1);
    let by_ref = body.arg_count == 1
        && matches!(
            body.local_decls[receiver].ty.kind(),
            TyKind::Ref(_, _, Mutability::Not)
        );
    let by_value = body.arg_count >= 2
        && body
            .args_iter()
            .all(|arg| body.local_decls[arg].ty.is_raw_ptr());
    if !body.return_ty().is_bool() || !(by_ref || by_value) {
        return None;
    }
    let is_arg = |local: Local| (1..=body.arg_count).contains(&local.as_usize());
    let endpoint = |p: Place<'tcx>| {
        if by_ref {
            p.local == receiver && field(p).is_some()
        } else {
            p.as_local().is_some_and(is_arg)
        }
    };
    let start = &body.basic_blocks[START_BLOCK];
    let TerminatorKind::Call {
        func,
        destination,
        target: Some(init),
        ..
    } = &start.rapx_terminator().kind
    else {
        return None;
    };
    if !diagnostic_api::is_ptr_null_mut(tcx, func.const_fn_def()?.0) {
        return None;
    }
    let prior = destination.as_local()?;
    let init = &body.basic_blocks[*init];
    let TerminatorKind::Goto { target: header, .. } = init.rapx_terminator().kind else {
        return None;
    };
    let mut binding = None;
    for s in start.statements.iter().chain(&init.statements) {
        match &s.kind {
            StatementKind::StorageLive(_) | StatementKind::StorageDead(_) | StatementKind::Nop => {
                ()
            }
            StatementKind::Assign(pair) if binding.is_none() => {
                let Rvalue::Use(op, ..) = &pair.1 else {
                    return None;
                };
                binding = Some((pair.0.as_local()?, op.place()?));
            }
            _ => return None,
        }
    }
    let (cursor, head) = binding?;
    let ptr = body.local_decls[cursor].ty;
    if !endpoint(head)
        || is_arg(cursor)
        || is_arg(prior)
        || prior == cursor
        || !ptr.is_raw_ptr()
        || !mir_utils::pointee_ty(ptr)?.ty_adt_def()?.is_struct()
    {
        return None;
    }
    let mut tail = None;
    let mut next = None;
    let mut prev = None;
    for (null, matches_prev) in [(true, false), (false, false), (false, true)] {
        let mut locals = FxHashMap::default();
        locals.insert(cursor, Current);
        locals.insert(prior, Prior);
        let mut bb = header;
        let mut checked = None;
        let mut visited = FxHashSet::default();
        loop {
            if verify_budget_expired()
                || visited.len() >= CONTRACT_RETURN_VISITS
                || !visited.insert(bb)
            {
                return None;
            }
            let block = &body.basic_blocks[bb];
            for s in &block.statements {
                let pair = match &s.kind {
                    StatementKind::Assign(pair) => pair,
                    StatementKind::StorageLive(l) | StatementKind::StorageDead(l) => {
                        locals.remove(l);
                        continue;
                    }
                    StatementKind::Nop => continue,
                    _ => return None,
                };
                let dest = pair.0.as_local()?;
                if is_arg(dest) {
                    return None;
                }
                let read = |op: &Operand<'tcx>| {
                    let p = op.place()?;
                    if endpoint(p) {
                        return Some(Endpoint(p));
                    }
                    if p.as_local().is_some() {
                        return locals.get(&p.local).copied();
                    }
                    let i = field(p)?;
                    if !null && locals.get(&p.local) == Some(&Current) {
                        Some(Neighbor(i))
                    } else {
                        None
                    }
                };
                let v = match &pair.1 {
                    Rvalue::Use(Operand::Constant(c), ..) if c.const_.ty().is_unit() => continue,
                    Rvalue::Use(Operand::Constant(c), ..) if c.const_.ty().is_bool() => {
                        Test(mir_utils::eval_const_bits(tcx, id, c.const_)? != 0)
                    }
                    Rvalue::Use(op, ..) => read(op)?,
                    Rvalue::BinaryOp(op @ (BinOp::Eq | BinOp::Ne), args) => {
                        match (read(&args.0)?, read(&args.1)?) {
                            (Prior, Endpoint(p)) | (Endpoint(p), Prior) if *op == BinOp::Eq => {
                                Final(p)
                            }
                            (Prior, Neighbor(i)) | (Neighbor(i), Prior) if checked.is_none() => {
                                checked = Some(i);
                                Test(matches_prev == (*op == BinOp::Eq))
                            }
                            _ => return None,
                        }
                    }
                    _ => return None,
                };
                locals.insert(dest, v);
            }
            bb = match &block.rapx_terminator().kind {
                TerminatorKind::Goto { target, .. } => *target,
                TerminatorKind::SwitchInt { discr, targets } => {
                    let Test(b) = *locals.get(&discr.place()?.as_local()?)? else {
                        return None;
                    };
                    targets.target_for_value(b as u128)
                }
                TerminatorKind::Call {
                    func,
                    args,
                    destination,
                    target: Some(target),
                    ..
                } if diagnostic_api::is_ptr_is_null(tcx, func.const_fn_def()?.0)
                    && locals.get(&args.first()?.node.place()?.as_local()?) == Some(&Current) =>
                {
                    locals.insert(destination.as_local()?, Test(null));
                    *target
                }
                TerminatorKind::Return => {
                    match *locals.get(&RETURN_PLACE)? {
                        Final(p) if null => tail = Some(p),
                        Test(false) if !null && !matches_prev => prev = Some(checked?),
                        _ => return None,
                    }
                    break;
                }
                _ => return None,
            };
            if bb == header {
                if !matches_prev || checked != prev || locals.get(&prior) != Some(&Current) {
                    return None;
                }
                let Neighbor(i) = *locals.get(&cursor)? else {
                    return None;
                };
                next = Some(i);
                break;
            }
        }
    }
    let tail = tail?;
    (head != tail && prev? != next?).then_some(Links {
        ends: [head, tail],
        edges: [prev?, next?],
    })
}
