//! Effects of publishing a freshly allocated node. Shared by iterator
//! builders, allocation-order proofs and traversal preservation.
use crate::{
    analysis::path::{graph::PathGraph, prefix::entry_paths_to},
    compat::{FxHashMap, FxHashSet, MirTerminatorExt as _},
    def_ids::{diagnostic_api, lang_api, other_api},
    limit::TargetTimeBudget,
    util::mir_utils::{self, deref_field},
};
use rustc_middle::{
    mir::{
        AggregateKind, BasicBlock, BinOp, Body, BorrowKind, Operand, Place, ProjectionElem, Rvalue,
        StatementKind, TerminatorKind,
    },
    ty::{Ty, TyCtxt},
};

#[derive(Clone, Copy, PartialEq, Eq)]
enum Origin {
    Constructed,
    Boxed,
    Leaked,
    Fresh,
    Link,
    Old,
    Borrow,
    Node,
    Tag,
    Increment,
    Checked,
    EmptyLink,
    Endpoint(usize),
    Other,
}

#[derive(Clone, Copy)]
pub(in crate::proof) enum LinkRule {
    // Allocation order requires all new edges to point from old to fresh.
    Terminal(usize),
    Acyclic { root: usize, field: usize },
}

/// Check every return path and reject effects outside the covered paths.
pub(in crate::proof) fn only_inserts<'tcx>(
    tcx: TyCtxt<'tcx>,
    body: &Body<'tcx>,
    owner: Ty<'tcx>,
    endpoints: &FxHashMap<usize, Ty<'tcx>>,
    rule: LinkRule,
    raw: bool,
    limit: usize,
    budget: TargetTimeBudget,
) -> Option<()> {
    if body.local_decls[body.args_iter().next()?].ty.peel_refs() != owner
        || !body.return_ty().is_unit()
    {
        return None;
    }
    let writer = PathGraph::new(tcx, body.source.def_id());
    let mut created = false;
    let mut covered = FxHashSet::default();
    let mut remaining = limit;
    for (bb, data) in body.basic_blocks.iter_enumerated() {
        if matches!(data.rapx_terminator().kind, TerminatorKind::Return) {
            let paths = entry_paths_to(&writer, bb.as_usize(), remaining, budget)?;
            remaining -= paths.len();
            for path in paths {
                append_effect(&writer, &path, endpoints, Some(rule), true)?;
                covered.extend(path);
                created = true;
            }
        }
    }
    for (bb, data) in body.basic_blocks.iter_enumerated() {
        if covered.contains(&bb.as_usize()) {
            continue;
        }
        if !data.statements.is_empty() {
            return None;
        }
        match &data.rapx_terminator().kind {
            TerminatorKind::UnwindResume | TerminatorKind::Unreachable => {}
            // The null constructor before Box::new has an unwind edge
            // that drops the payload before the node is allocated.
            TerminatorKind::Drop { place, .. }
                if raw
                    && data.is_cleanup
                    && place
                        .as_local()
                        .is_some_and(|l| body.args_iter().skip(1).any(|arg| arg == l)) => {}
            _ => return None,
        }
    }

    (created && !budget.expired()).then_some(())
}

// The only allowed indirect store outside the receiver installs a freshly
// allocated link through an endpoint selected on its Some branch.
pub(in crate::proof) fn append_effect<'tcx>(
    graph: &PathGraph<'tcx>,
    path: &[usize],
    endpoints: &FxHashMap<usize, Ty<'tcx>>,
    rule: Option<LinkRule>,
    allow_wrapping_count: bool,
) -> Option<usize> {
    use Origin::*;
    let tcx = graph.tcx();
    let body = graph.cfg.body();
    let mut args = body.args_iter();
    let root = args.next()?;
    let mut locals = FxHashMap::default();
    // Payloads can be concrete or generic. Only an aggregate whose links
    // were checked below can serve as a new node.
    locals.extend(args.map(|arg| (arg, Other)));
    let mut tested = None;
    let mut present = None;
    let mut count = None;
    let mut increment = None;
    let mut allocated = false;
    let mut borrowed = false;
    let mut published = false;
    let mut protected_field = None;
    let raw = rule.is_some()
        && endpoints.keys().any(|&index| {
            mir_utils::projected_field_ty(tcx, body.local_decls[root].ty, &[index])
                .is_some_and(|ty| ty.is_raw_ptr())
        });
    let field = |p: &Place<'tcx>| deref_field(p).filter(|_| p.local == root);
    for (pos, &index) in path.iter().enumerate() {
        let data = &body.basic_blocks[BasicBlock::from_usize(index)];
        if data.is_cleanup {
            return None;
        }
        for stmt in &data.statements {
            if matches!(
                stmt.kind,
                StatementKind::StorageLive(_) | StatementKind::StorageDead(_) | StatementKind::Nop
            ) {
                continue;
            }
            let StatementKind::Assign(assign) = &stmt.kind else {
                return None;
            };
            let (dest, value) = &**assign;
            let dst_ty = dest.ty(&body.local_decls, tcx).ty;
            if dest.is_indirect() {
                if allow_wrapping_count
                    && count.is_none()
                    && dst_ty.is_usize()
                    && dest.local == root
                    && let Rvalue::BinaryOp(BinOp::Add, args) = value
                    && args.0.place()? == *dest
                    && let Operand::Constant(step) = &args.1
                    && mir_utils::eval_const_bits(tcx, graph.def_id(), step.const_) == Some(1)
                {
                    count = Some(field(dest)?);
                    continue;
                }
                let Rvalue::Use(op, ..) = value else {
                    return None;
                };
                let source = op.place()?;
                if locals.get(&source.local) == Some(&Checked)
                    && matches!(&source.projection[..], [ProjectionElem::Field(f,_)] if f.as_usize() == 0)
                    && Some(field(dest)?) == increment
                    && count.is_none()
                {
                    count = increment;
                } else if source.as_local().is_some()
                    && locals.get(&source.local) == Some(&Link)
                    && (mir_utils::option_nonnull_target(tcx, dst_ty).is_some()
                        || (raw && dst_ty.is_raw_ptr()))
                    && let Some(index) = deref_field(dest)
                    && (dest.local == root
                        || locals.get(&dest.local) == Some(&Node)
                        || (raw
                            && !published
                            && matches!(locals.get(&dest.local), Some(Endpoint(_)))))
                {
                    if dest.local == root {
                        published = true;
                        present = None;
                    } else if protected_field == Some(index) {
                        // A link back to the fresh prefix could close a cycle.
                        return None;
                    }
                } else {
                    return None;
                }
                continue;
            }
            let dst = dest.as_local()?;
            if dst == root || locals.contains_key(&dst) {
                return None;
            }
            let origin = match value {
                Rvalue::Use(Operand::Constant(_), ..) if dst_ty.is_unit() => Other,
                Rvalue::Use(op, ..) => {
                    let p = op.place()?;
                    if let Some(l) = p.as_local() {
                        *locals.get(&l)?
                    } else if let Some(index) = field(&p).filter(|i| endpoints.contains_key(i)) {
                        Endpoint(index)
                    } else if p.local == root
                        && (rule.is_none() || !published)
                        && matches!(&p.projection[..],
                        [ProjectionElem::Deref, ProjectionElem::Field(f,_), payload @ ..]
                        if Some(f.as_usize()) == present && mir_utils::is_some_payload(tcx, payload))
                    {
                        Old
                    } else {
                        return None;
                    }
                }
                Rvalue::Aggregate(kind, ops) => {
                    let AggregateKind::Adt(id, variant, ..) = &**kind else {
                        return None;
                    };
                    if mir_utils::option_nonnull_target(tcx, dst_ty).is_some() {
                        let (_, some, none) = lang_api::option_variants(tcx)?;
                        if *variant == some
                            && ops.len() == 1
                            && locals.get(&ops.iter().next()?.place()?.as_local()?) == Some(&Fresh)
                        {
                            Link
                        } else if *variant == none && ops.is_empty() {
                            EmptyLink
                        } else {
                            return None;
                        }
                    } else if tcx.adt_def(*id).is_struct()
                        && ops.iter().all(|op| {
                            op.place().and_then(|p| p.as_local()).is_some_and(|l| {
                                matches!(locals.get(&l), Some(Other | EmptyLink | Endpoint(_)))
                            })
                        })
                    {
                        if let Some(rule) = rule {
                            let (field, allowed_root) = match rule {
                                LinkRule::Terminal(field) => (field, None),
                                LinkRule::Acyclic { field, root } => (field, Some(root)),
                            };
                            let edge = ops
                                .get(rustc_abi::FieldIdx::from_usize(field))?
                                .place()?
                                .as_local()?;
                            match locals.get(&edge)? {
                                EmptyLink => {}
                                // A fresh prefix may reuse the proven chain at its own
                                // root, provided no old traversal edge is rewritten.
                                Endpoint(i) if raw && Some(*i) == allowed_root => {
                                    protected_field = Some(field);
                                }
                                _ => return None,
                            }
                        }
                        Constructed
                    } else {
                        return None;
                    }
                }
                Rvalue::Ref(_, BorrowKind::Mut { .. }, p)
                    if !borrowed && locals.get(&p.as_local()?) == Some(&Old) =>
                {
                    borrowed = true;
                    Borrow
                }
                Rvalue::Discriminant(p) if tested.is_none() => {
                    tested = Some(field(p)?);
                    endpoints.get(&tested?)?;
                    Tag
                }
                Rvalue::BinaryOp(BinOp::AddWithOverflow, args)
                    if increment.is_none()
                        && args.0.ty(&body.local_decls, tcx).is_usize()
                        && let Operand::Constant(step) = &args.1
                        && mir_utils::eval_const_bits(tcx, graph.def_id(), step.const_)
                            == Some(1) =>
                {
                    increment = Some(field(&args.0.place()?)?);
                    Increment
                }
                _ => return None,
            };
            locals.insert(dst, origin);
        }
        let next = path.get(pos + 1).copied().map(BasicBlock::from_usize);
        match &data.rapx_terminator().kind {
            TerminatorKind::Goto { .. } => {}
            TerminatorKind::Return if next.is_none() && allocated => {
                return count;
            }
            TerminatorKind::SwitchInt { discr, targets, .. }
                if locals.get(&discr.place()?.as_local()?) == Some(&Tag) =>
            {
                if !raw && Some(mir_utils::option_edges(tcx, targets)?.0) == next {
                    present = tested;
                }
            }
            TerminatorKind::Assert {
                cond,
                expected: false,
                target,
                ..
            } if Some(*target) == next => {
                let p = cond.place()?;
                if locals.get(&p.local) != Some(&Increment)
                    || !matches!(&p.projection[..], [ProjectionElem::Field(f,_)] if f.as_usize() == 1)
                {
                    return None;
                }
                locals.insert(p.local, Checked);
            }
            TerminatorKind::Call {
                func,
                args,
                destination,
                target: Some(target),
                ..
            } if raw
                && Some(*target) == next
                && args.is_empty()
                && diagnostic_api::is_ptr_null_mut(tcx, func.const_fn_def()?.0) =>
            {
                let dst = destination.as_local()?;
                if dst == root || locals.insert(dst, EmptyLink).is_some() {
                    return None;
                }
            }
            TerminatorKind::Call {
                func,
                args,
                destination,
                target: Some(target),
                ..
            } if Some(*target) == next && args.len() == 1 => {
                let callee = func.const_fn_def()?.0;
                let src = args[0].node.place()?.as_local()?;
                let dst = destination.as_local()?;
                if dst == root || locals.contains_key(&dst) {
                    return None;
                }
                let ty = body.local_decls[dst].ty;
                let origin = match *locals.get(&src)? {
                    Endpoint(_) if raw && diagnostic_api::is_ptr_is_null(tcx, callee) => Tag,
                    Boxed
                        if raw
                            && other_api::box_method(tcx, callee)
                                == Some(other_api::BoxMethod::IntoRaw) =>
                    {
                        Link
                    }
                    Constructed
                        if !allocated
                            && other_api::box_method(tcx, callee)
                                == Some(other_api::BoxMethod::New)
                            && endpoints.values().any(|t| *t == body.local_decls[src].ty) =>
                    {
                        allocated = true;
                        Boxed
                    }
                    Boxed
                        if other_api::box_method(tcx, callee)
                            == Some(other_api::BoxMethod::Leak) =>
                    {
                        Leaked
                    }
                    Leaked
                        if other_api::is_non_null_from(tcx, callee, ty)
                            && mir_utils::pointee_ty(ty)
                                == mir_utils::pointee_ty(body.local_decls[src].ty) =>
                    {
                        Fresh
                    }
                    Borrow
                        if other_api::non_null_method(tcx, callee)
                            == Some(other_api::NonNullMethod::AsMut) =>
                    {
                        Node
                    }
                    _ => return None,
                };
                locals.insert(dst, origin);
            }
            _ => return None,
        }
    }
    None
}
