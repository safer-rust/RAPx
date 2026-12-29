//! Transport a successful traversal across structural edits. The obligation
//! is conditional on the same predicate holding at entry.
use super::{builder, deref_field, field_bound};
use crate::{
    analysis::recursive::traversal::Traversal,
    compat::{FxHashMap, MirTerminatorExt as _},
    def_ids::{diagnostic_api, other_api},
    limit::{PATH_LIMIT, TargetTimeBudget},
    util::mir_utils,
};
use rustc_hir::def_id::DefId;
use rustc_middle::{
    mir::{
        Body, BorrowKind, CastKind, Local, Operand, Rvalue, START_BLOCK, StatementKind,
        TerminatorKind,
    },
    ty::{Mutability, TyCtxt, TyKind},
};

pub(crate) fn preserves_traversal<'tcx>(
    tcx: TyCtxt<'tcx>,
    target: DefId,
    root: usize,
    summary: Traversal,
    budget: TargetTimeBudget,
) -> bool {
    // This pair of base cases implies that entry denotes a finite chain of
    // distinct nodes. The other truth tables do not establish that premise.
    if !summary.on_null || summary.on_repeat || budget.expired() {
        return false;
    }
    let body = tcx.optimized_mir(target);
    let receiver = body.local_decls[Local::from_usize(1)].ty;
    if !matches!(receiver.kind(), TyKind::Ref(_, _, Mutability::Mut)) {
        return false;
    }
    let owner = receiver.peel_refs();
    let TyKind::Adt(container, args) = owner.kind() else {
        return false;
    };
    if !container.is_struct() {
        return false;
    }
    let Some(pointer) = mir_utils::projected_field_ty(tcx, owner, &[root]) else {
        return false;
    };
    let Some(node) = mir_utils::pointee_ty(pointer) else {
        return false;
    };
    if !pointer.is_raw_ptr()
        || !node
            .ty_adt_def()
            .is_some_and(|adt| adt.is_struct() && !adt.has_dtor(tcx))
        || mir_utils::projected_field_ty(tcx, node, &[summary.field]) != Some(pointer)
        || !other_api::uses_default_global_allocator(tcx)
    {
        return false;
    }
    if body.arg_count == 1 {
        return suffix(tcx, body, root, summary.field, budget).is_some();
    }
    // A fresh node can terminate the traversal or precede its old root.
    let endpoints = container
        .non_enum_variant()
        .fields
        .iter()
        .enumerate()
        .filter_map(|(i, f)| (mir_utils::field_ty(tcx, f, args) == pointer).then_some((i, node)))
        .collect();
    builder::only_inserts(
        tcx,
        body,
        owner,
        &endpoints,
        builder::LinkRule::Acyclic {
            root,
            field: summary.field,
        },
        true,
        PATH_LIMIT,
        budget,
    )
    .is_some()
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Source {
    Head,
    Successor,
    Empty,
    Boxed,
    Borrow,
    Other,
}

/// Unfold one node. The successor's suffix cannot contain the old head, so
/// releasing only that allocation leaves every traversal read valid.
fn suffix<'tcx>(
    tcx: TyCtxt<'tcx>,
    body: &Body<'tcx>,
    root: usize,
    link: usize,
    budget: TargetTimeBudget,
) -> Option<()> {
    use Source::*;
    let receiver = Local::from_usize(1);
    let mut pending = vec![(START_BLOCK, FxHashMap::default(), Head, false)];
    let mut exits = 0;
    for _ in 0..PATH_LIMIT {
        if budget.expired() {
            return None;
        }
        let Some((bb, mut locals, mut current, mut released)) = pending.pop() else {
            return (exits > 0).then_some(());
        };
        let block = &body.basic_blocks[bb];
        for stmt in &block.statements {
            let a = match &stmt.kind {
                StatementKind::Assign(a) => a,
                StatementKind::StorageLive(l) | StatementKind::StorageDead(l) if *l != receiver => {
                    locals.remove(l);
                    continue;
                }
                StatementKind::Nop => continue,
                _ => return None,
            };
            let (dst, value) = &**a;
            let source = match value {
                Rvalue::Use(op, ..) => match op.place() {
                    Some(p) if p.local == receiver && deref_field(&p) == Some(root) => current,
                    Some(p)
                        if locals.get(&p.local) == Some(&Head)
                            && deref_field(&p) == Some(link)
                            && !released =>
                    {
                        Successor
                    }
                    Some(p) if p.as_local().is_some() => *locals.get(&p.local).unwrap_or(&Other),
                    Some(p)
                        if p.is_indirect()
                            && matches!(op, Operand::Move(..))
                            && locals.get(&p.local) != Some(&Head) =>
                    {
                        return None;
                    }
                    _ => Other,
                },
                Rvalue::Cast(CastKind::BoxDerefTransmute, op, _)
                    if locals.get(&op.place()?.local) == Some(&Boxed) =>
                {
                    Head
                }
                Rvalue::Ref(_, BorrowKind::Mut { .. }, p)
                    if locals.get(&p.as_local()?) == Some(&Boxed) =>
                {
                    Borrow
                }
                Rvalue::Cast(CastKind::Transmute, ..)
                | Rvalue::Aggregate(..)
                | Rvalue::BinaryOp(..) => Other,
                _ => return None,
            };
            if let Some(local) = dst.as_local() {
                if local == receiver {
                    return None;
                }
                locals.insert(local, source);
            } else if dst.local == receiver {
                if deref_field(dst)? == root {
                    if !matches!(source, Successor | Empty) {
                        return None;
                    }
                    current = source;
                } else if source != Empty && !dst.ty(body, tcx).ty.is_usize() {
                    // Replacing an embedded object could invalidate links.
                    return None;
                }
            } else if locals.get(&dst.local) != Some(&Successor)
                || deref_field(dst)? == link
                || source != Empty
            {
                return None;
            }
        }
        match &block.rapx_terminator().kind {
            TerminatorKind::Return => {
                if released && current == Head {
                    return None;
                }
                exits += 1;
            }
            TerminatorKind::Goto { target, .. } => {
                pending.push((*target, locals, current, released))
            }
            TerminatorKind::SwitchInt { targets, .. } => {
                for target in targets.all_targets() {
                    pending.push((*target, locals.clone(), current, released));
                }
            }
            TerminatorKind::Call {
                func,
                args,
                destination,
                target: Some(next),
                ..
            } => {
                let id = func.const_fn_def()?.0;
                let dest = destination.as_local()?;
                if dest == receiver {
                    return None;
                }
                let arg = args
                    .first()
                    .and_then(|arg| arg.node.place()?.as_local())
                    .and_then(|l| locals.get(&l));
                // These pointer primitives and global deallocation have no
                // unwinding implementation. Reject all other calls and drops.
                let origin = if diagnostic_api::is_ptr_is_null(tcx, id) {
                    Other
                } else if diagnostic_api::is_ptr_null_mut(tcx, id) {
                    Empty
                } else if other_api::box_method(tcx, id) == Some(other_api::BoxMethod::FromRaw)
                    && arg == Some(&Head)
                    && !released
                {
                    Boxed
                } else if arg == Some(&Borrow)
                    && !released
                    && current != Head
                    && field_bound::global_box_deallocation(tcx, body, func, args)
                {
                    released = true;
                    Other
                } else {
                    return None;
                };
                locals.insert(dest, origin);
                pending.push((*next, locals, current, released));
            }
            _ => return None,
        }
    }
    None
}
