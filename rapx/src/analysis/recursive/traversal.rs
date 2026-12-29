//! Summarize a traversal by symbolically executing one step. A tail call and
//! a loop backedge must forward the same visited set and a direct successor.
//! No input from an earlier iteration may be used implicitly.
pub(crate) mod links;
use crate::{
    analysis::callgraph::has_static_cycle,
    compat::{FxHashMap, FxHashSet, MirTerminatorExt as _, typing_env_post_analysis},
    def_ids::{
        diagnostic_api,
        other_api::{self, BorrowedStringSetApi},
    },
    limit::{CONTRACT_RETURN_VISITS, verify_budget_expired},
    util::mir_utils,
};
use rustc_hir::{def::DefKind, def_id::DefId};
use rustc_middle::{
    mir::{
        BasicBlock, Body, Local, Operand, ProjectionElem, Rvalue, START_BLOCK, StatementKind,
        TerminatorKind,
    },
    ty::{Mutability, TyCtxt, TyKind},
};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct Traversal {
    pub field: usize,
    pub helper: Option<DefId>,
    pub on_null: bool,
    pub on_repeat: bool,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Value {
    Cursor,
    Next(usize),
    Set,
    Borrow,
    Bool(bool),
    Forward(DefId, usize),
    Wrapper(DefId),
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Case {
    Null,
    Repeat,
    Fresh,
}

#[derive(Clone, Copy)]
struct Frame {
    start: BasicBlock,
    cursor: Local,
    set: Local,
}

enum Exit {
    Return(Value),
    Backedge(Frame, usize),
}

fn eligible(tcx: TyCtxt<'_>, id: DefId) -> bool {
    id.is_local()
        && matches!(tcx.def_kind(id), DefKind::Fn | DefKind::AssocFn)
        && tcx.is_mir_available(id)
        && !tcx.fn_sig(id).skip_binder().safety().is_unsafe()
        && !crate::compat::get_all_attrs(tcx, id)
            .iter()
            .any(crate::contract::attr::has_requirement)
}

/// Derive both base cases and the step before using any recursive result.
/// A helper is restricted to the same pointer type and one borrowed local set.
pub(crate) fn infer<'tcx>(tcx: TyCtxt<'tcx>, id: DefId) -> Option<Traversal> {
    if !eligible(tcx, id) {
        return None;
    }
    let body = tcx.optimized_mir(id);
    let ptr = Local::from_usize(1);
    if body.arg_count != 1 || !body.return_ty().is_bool() || !body.local_decls[ptr].ty.is_raw_ptr()
    {
        return None;
    }
    let (method, frame, field) = match run(tcx, body, None, Case::Fresh)? {
        Exit::Backedge(frame, field) => (id, frame, field),
        Exit::Return(Value::Wrapper(helper)) => {
            if !eligible(tcx, helper) || tcx.parent(helper) != id {
                return None;
            }
            let inner = tcx.optimized_mir(helper);
            let set = Local::from_usize(2);
            if inner.arg_count != 2
                || !inner.return_ty().is_bool()
                || inner.local_decls[ptr].ty != body.local_decls[ptr].ty
                || !matches!(
                    inner.local_decls[set].ty.kind(),
                    TyKind::Ref(_, _, Mutability::Mut)
                )
                || !has_static_cycle(helper, |callee| (callee == helper).then_some(inner))
            {
                return None;
            }
            let frame = Frame {
                start: START_BLOCK,
                cursor: ptr,
                set,
            };
            let Exit::Return(Value::Forward(next, field)) =
                run(tcx, inner, Some(frame), Case::Fresh)?
            else {
                return None;
            };
            if next != helper {
                return None;
            }
            (helper, frame, field)
        }
        _ => return None,
    };
    let step = |case| run(tcx, tcx.optimized_mir(method), Some(frame), case);
    if method == id {
        let Exit::Backedge(next, index) = step(Case::Fresh)? else {
            return None;
        };
        if next.start != frame.start
            || next.cursor != frame.cursor
            || next.set != frame.set
            || index != field
        {
            return None;
        }
    }
    let Exit::Return(Value::Bool(on_null)) = step(Case::Null)? else {
        return None;
    };
    let Exit::Return(Value::Bool(on_repeat)) = step(Case::Repeat)? else {
        return None;
    };
    Some(Traversal {
        field,
        helper: (id != method).then_some(method),
        on_null,
        on_repeat,
    })
}

fn run<'tcx>(
    tcx: TyCtxt<'tcx>,
    body: &Body<'tcx>,
    frame: Option<Frame>,
    case: Case,
) -> Option<Exit> {
    use Value::*;
    let id = body.source.def_id();
    let ptr = Local::from_usize(1);
    let ptr_ty = body.local_decls[ptr].ty;
    let recursive = body.arg_count == 2;
    let mut values = FxHashMap::default();
    let mut set = frame.map(|f| f.set);
    if let Some(slot) = set {
        values.insert(slot, if recursive { Borrow } else { Set });
    }
    let cursor = frame.map_or(ptr, |f| f.cursor);
    values.insert(cursor, Cursor);
    let mut block = frame.map_or(START_BLOCK, |f| f.start);
    let mut incoming = FxHashMap::default();
    let mut inserted = false;
    let mut tested = false;
    let mut forwarded = false;
    let mut visited = FxHashSet::default();
    for _ in 0..CONTRACT_RETURN_VISITS {
        if verify_budget_expired() {
            return None;
        }
        if !visited.insert(block) {
            if recursive || case != Case::Fresh || !inserted || forwarded {
                return None;
            }
            let set = set?;
            let mut changed = values.iter().filter_map(|(&l, &v)| match v {
                Next(field) if incoming.get(&(block, l)) == Some(&Cursor) => Some((l, field)),
                _ => None,
            });
            let (cursor, field) = changed.next()?;
            if changed.next().is_some()
                || incoming.get(&(block, set)) != Some(&Set)
                || values.get(&set) != Some(&Set)
            {
                return None;
            }
            return Some(Exit::Backedge(
                Frame {
                    start: block,
                    cursor,
                    set,
                },
                field,
            ));
        }
        let data = &body.basic_blocks[block];
        for (&l, &v) in &values {
            if !tested && !inserted && matches!(v, Cursor | Set) {
                incoming.insert((block, l), v);
            }
        }
        for stmt in &data.statements {
            let pair = match &stmt.kind {
                StatementKind::Assign(pair) => pair,
                StatementKind::StorageLive(l) | StatementKind::StorageDead(l) => {
                    values.remove(l);
                    continue;
                }
                StatementKind::Nop => continue,
                _ => return None,
            };
            let dest = pair.0.as_local()?;
            let v = match &pair.1 {
                Rvalue::Ref(_, _, p) => match (&p.projection[..], values.get(&p.local)?) {
                    ([], Set) | ([ProjectionElem::Deref], Borrow) => Borrow,
                    _ => return None,
                },
                Rvalue::Use(Operand::Constant(c), ..) if c.const_.ty().is_unit() => continue,
                Rvalue::Use(Operand::Constant(c), ..) if c.const_.ty().is_bool() => {
                    Bool(mir_utils::eval_const_bits(tcx, id, c.const_)? != 0)
                }
                Rvalue::Use(op, ..) => {
                    let p = op.place()?;
                    match (&p.projection[..], *values.get(&p.local)?) {
                        ([], v @ (Cursor | Next(_) | Bool(_) | Forward(..) | Wrapper(_))) => v,
                        ([ProjectionElem::Deref, ProjectionElem::Field(index, _)], Cursor)
                            if case == Case::Fresh
                                && inserted
                                && body.local_decls[dest].ty == ptr_ty =>
                        {
                            Next(index.as_usize())
                        }
                        _ => return None,
                    }
                }
                _ => return None,
            };
            values.insert(dest, v);
        }
        let read = |op: &Operand<'tcx>| values.get(&op.place()?.as_local()?).copied();
        block = match &data.rapx_terminator().kind {
            TerminatorKind::Return => {
                return Some(Exit::Return(*values.get(&Local::from_usize(0))?));
            }
            TerminatorKind::Goto { target, .. } => *target,
            TerminatorKind::Drop { place, target, .. } => {
                if values.remove(&place.as_local()?) != Some(Set) {
                    return None;
                }
                *target
            }
            TerminatorKind::SwitchInt { discr, targets } => {
                let Bool(value) = read(discr)? else {
                    return None;
                };
                targets.target_for_value(value as u128)
            }
            TerminatorKind::Call {
                func,
                args,
                destination,
                target: Some(next),
                ..
            } => {
                let dest = destination.as_local()?;
                let (callee, _) = func.const_fn_def()?;
                if forwarded {
                    return None;
                }
                let v = match &args[..] {
                    [] if frame.is_none()
                        && set.is_none()
                        && matches!(
                            other_api::borrowed_string_set_api(tcx, callee),
                            Some(BorrowedStringSetApi::New)
                        ) =>
                    {
                        let pointee =
                            other_api::pointer_set_pointee(tcx, body.local_decls[dest].ty)?;
                        if !pointee.is_sized(tcx, typing_env_post_analysis(tcx, id)) {
                            return None;
                        }
                        set = Some(dest);
                        Set
                    }
                    [arg]
                        if diagnostic_api::is_ptr_is_null(tcx, callee)
                            && read(&arg.node)? == Cursor =>
                    {
                        tested = true;
                        Bool(case == Case::Null)
                    }
                    [s, p]
                        if !inserted
                            && tested
                            && case != Case::Null
                            && read(&s.node)? == Borrow
                            && read(&p.node)? == Cursor
                            && matches!(
                                other_api::borrowed_string_set_api(tcx, callee),
                                Some(BorrowedStringSetApi::Insert)
                            ) =>
                    {
                        inserted = true;
                        Bool(case == Case::Fresh)
                    }
                    [p, s] if read(&s.node)? == Borrow => {
                        forwarded = true;
                        match read(&p.node)? {
                            Cursor if frame.is_none() && !tested && !inserted => Wrapper(callee),
                            Next(i) if recursive && inserted && callee == id => Forward(callee, i),
                            _ => return None,
                        }
                    }
                    _ => return None,
                };
                values.insert(dest, v);
                *next
            }
            _ => return None,
        };
    }
    None
}
