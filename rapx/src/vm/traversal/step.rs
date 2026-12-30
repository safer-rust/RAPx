//! Symbolically execute one advancing path, a null exit and early returns.
//! A recursive helper forwards the cursor and visited set just like a loop
//! backedge. Only the entry bindings and the way we reach the backedge differ.
use super::*;
use crate::{
    analysis::path::loops::natural_headers,
    compat::{FxHashMap, MirTerminatorExt as _},
    def_ids::{
        diagnostic_api,
        other_api::{self, BorrowedStringSetApi},
    },
    limit::{CONTRACT_RETURN_VISITS, verify_budget_expired},
    util::mir_utils,
};
use Term::*;
use Value::*;
use rustc_middle::{
    mir::{
        BasicBlock, BinOp, Body, Operand, ProjectionElem, RETURN_PLACE, Rvalue, START_BLOCK,
        StatementKind, TerminatorKind, UnOp,
    },
    ty::{Mutability, TyKind},
};

#[derive(Clone, Copy)]
enum Value {
    Set,
    Borrow,
    Fresh,
    Wrapper(DefId),
    Forward(usize),
    Ptr(Term),
    Condition(Test),
}

impl Value {
    fn ptr(self) -> Option<Term> {
        match self {
            Self::Ptr(p) => Some(p),
            _ => None,
        }
    }
}

#[derive(Clone, Default)]
struct Path {
    locals: FxHashMap<Local, Value>,
    actions: Vec<Action>,
    nonnull: Option<bool>,
    inserted: bool,
    repeated: bool,
    forwarded: bool,
}

impl Path {
    fn statements<'tcx>(
        &mut self,
        tcx: TyCtxt<'tcx>,
        body: &Body<'tcx>,
        bb: BasicBlock,
        receiver: bool,
        cursor: Option<Local>,
    ) -> Option<()> {
        let id = body.source.def_id();
        let is_arg = |l: Local| (1..=body.arg_count).contains(&l.as_usize());
        for statement in &body.basic_blocks[bb].statements {
            let pair = match &statement.kind {
                StatementKind::StorageLive(l) | StatementKind::StorageDead(l) => {
                    self.locals.remove(l);
                    continue;
                }
                StatementKind::Nop => continue,
                StatementKind::Assign(pair) => pair,
                _ => return None,
            };
            let dest = pair.0.as_local()?;
            if is_arg(dest) {
                return None;
            }
            let mut read = |op: &Operand<'tcx>| {
                let p = op.place()?;
                let ty = p.ty(&body.local_decls, tcx).ty;
                // Address equality alone cannot compare fat pointer metadata.
                if ty.is_raw_ptr()
                    && !mir_utils::pointee_ty(ty)?
                        .is_sized(tcx, crate::compat::typing_env_post_analysis(tcx, id))
                {
                    return None;
                }
                if p.as_local().is_some()
                    && let Some(&v) = self.locals.get(&p.local)
                {
                    return (!matches!(v, Set)).then_some(v);
                }
                if is_arg(p.local) && !self.locals.contains_key(&p.local) {
                    if !ty.is_raw_ptr() {
                        return None;
                    }
                    return Some(Ptr(Input(if receiver {
                        InputPlace::ReceiverField(mir_utils::deref_field(&p)?)
                    } else {
                        InputPlace::Arg(p.as_local()?)
                    })));
                }
                if self.forwarded || self.repeated {
                    return None;
                }
                if self.nonnull != Some(true) || self.locals.get(&p.local)?.ptr()? != State(cursor?)
                {
                    return None;
                }
                if !ty.is_raw_ptr() {
                    return None;
                }
                let index = mir_utils::deref_field(&p)?;
                self.actions.push(Action::Read(index));
                Some(Ptr(Field(index)))
            };
            let value = match &pair.1 {
                Rvalue::Ref(_, _, p) => match (&p.projection[..], self.locals.get(&p.local)?) {
                    ([], Set) | ([ProjectionElem::Deref], Borrow) => Borrow,
                    _ => return None,
                },
                Rvalue::Use(Operand::Constant(c), ..) if c.const_.ty().is_unit() => continue,
                Rvalue::Use(Operand::Constant(c), ..) if c.const_.ty().is_bool() => Condition(
                    Test::Bool(mir_utils::eval_const_bits(tcx, id, c.const_)? != 0),
                ),
                Rvalue::Use(op, ..) => read(op)?,
                Rvalue::BinaryOp(op @ (BinOp::Eq | BinOp::Ne), args) => Condition(Test::Equal(
                    read(&args.0)?.ptr()?,
                    read(&args.1)?.ptr()?,
                    *op == BinOp::Eq,
                )),
                Rvalue::UnaryOp(UnOp::Not, op) => {
                    let Condition(test) = read(op)? else {
                        return None;
                    };
                    Condition(test.invert())
                }
                _ => return None,
            };
            if matches!(value, Ptr(_)) && !body.local_decls[dest].ty.is_raw_ptr() {
                return None;
            }
            self.locals.insert(dest, value);
        }
        Some(())
    }
    fn split(
        &mut self,
        body: &Body<'_>,
        discr: &Operand<'_>,
        cursor: &mut Option<Local>,
    ) -> Option<Self> {
        let mut other = self.clone();
        if self.forwarded || self.repeated {
            return None;
        }
        let test = match *self.locals.get(&discr.place()?.as_local()?)? {
            Fresh if self.actions.is_empty() => {
                other.repeated = true;

                self.actions.push(Action::Visit { on_repeat: false });
                return Some(other);
            }
            Condition(t) => t,
            _ => return None,
        };

        match self.nonnull {
            None => {
                let Test::Equal(State(local), Null, eq) = test else {
                    return None;
                };
                let ty = body.local_decls[local].ty;
                if !mir_utils::pointee_ty(ty)?.ty_adt_def()?.is_struct() {
                    return None;
                }
                *cursor = Some(local);
                self.nonnull = Some(!eq);
                other.nonnull = Some(eq);
            }
            Some(true) => {
                self.actions.push(Action::Require(test));
                other.actions.push(Action::Require(test.invert()));
            }
            Some(false) => return None,
        }

        Some(other)
    }

    fn call<'tcx>(
        &mut self,
        tcx: TyCtxt<'tcx>,
        body: &Body<'tcx>,
        bb: BasicBlock,
        entry: bool,
        recursive: bool,
        cursor: Option<Local>,
        set: &mut Option<Local>,
    ) -> Option<BasicBlock> {
        let id = body.source.def_id();
        let is_arg = |l: Local| (1..=body.arg_count).contains(&l.as_usize());
        let TerminatorKind::Call {
            func,
            args,
            destination,
            target: Some(target),
            ..
        } = &body.basic_blocks[bb].rapx_terminator().kind
        else {
            return None;
        };
        let callee = func.const_fn_def()?.0;
        let dest = destination.as_local()?;
        if is_arg(dest) {
            return None;
        }
        if self.forwarded || self.repeated {
            return None;
        }
        let read = |op: &Operand<'tcx>| {
            let local = op.place()?.as_local()?;
            self.locals.get(&local).copied().or_else(|| {
                (is_arg(local) && body.local_decls[local].ty.is_raw_ptr())
                    .then_some(Ptr(Input(InputPlace::Arg(local))))
            })
        };
        let value = match &args[..] {
            [] if diagnostic_api::is_ptr_null_mut(tcx, callee) => Ptr(Null),
            [p] if diagnostic_api::is_ptr_is_null(tcx, callee) => {
                Condition(Test::Equal(read(&p.node)?.ptr()?, Null, true))
            }
            [] if entry
                && set.is_none()
                && matches!(
                    other_api::borrowed_string_set_api(tcx, callee),
                    Some(BorrowedStringSetApi::New)
                ) =>
            {
                let ty = other_api::pointer_set_pointee(tcx, body.local_decls[dest].ty)?;
                if !ty.is_sized(tcx, crate::compat::typing_env_post_analysis(tcx, id)) {
                    return None;
                }
                *set = Some(dest);
                Set
            }
            [s, p]
                if self.nonnull == Some(true)
                    && !self.inserted
                    && matches!(
                        other_api::borrowed_string_set_api(tcx, callee),
                        Some(BorrowedStringSetApi::Insert)
                    )
                    && matches!(read(&s.node)?, Borrow)
                    && read(&p.node)?.ptr()? == State(cursor?) =>
            {
                self.inserted = true;
                Fresh
            }
            [p, s] if matches!(read(&s.node)?, Borrow) => {
                self.forwarded = true;
                match read(&p.node)?.ptr()? {
                    Input(InputPlace::Arg(l))
                        if entry && l == Local::from_usize(1) && body.arg_count == 1 =>
                    {
                        Wrapper(callee)
                    }
                    Field(i) if recursive && self.inserted && callee == id => Forward(i),
                    _ => return None,
                }
            }
            _ => return None,
        };
        self.locals.insert(dest, value);
        Some(*target)
    }
}

pub(super) fn extract<'tcx>(tcx: TyCtxt<'tcx>, id: DefId, recursive: bool) -> Option<Summary> {
    let body = tcx.optimized_mir(id);
    let receiver = body.arg_count == 1
        && matches!(
            body.local_decls[Local::from_usize(1)].ty.kind(),
            TyKind::Ref(_, _, Mutability::Not)
        );
    let ptr = Local::from_usize(1);
    let set_arg = Local::from_usize(2);

    if !body.return_ty().is_bool()
        || !(recursive
            || receiver
            || body
                .args_iter()
                .all(|arg| body.local_decls[arg].ty.is_raw_ptr()))
    {
        return None;
    }
    let headers = natural_headers(body);
    if headers.len() > 1 || recursive && !headers.is_empty() {
        return None;
    }
    let header = headers.iter().next().copied();
    let mut entry = Path::default();
    let mut set = None;
    let mut repeat = None;
    if recursive {
        entry.locals.insert(ptr, Ptr(State(ptr)));
        entry.locals.insert(set_arg, Borrow);
    }
    let mut initial = Vec::new();
    let mut cursor = None;
    let mut backedge = None;
    let mut post = None;
    let mut failures = Vec::new();

    if recursive {
        initial.push((ptr, Input(InputPlace::Arg(ptr))));
    }
    let mut pending = vec![(START_BLOCK, entry)];
    let mut entered = recursive;
    let mut budget = CONTRACT_RETURN_VISITS;
    while let Some((bb, mut path)) = pending.pop() {
        budget = budget.checked_sub(1)?;
        if verify_budget_expired() {
            return None;
        }
        if Some(bb) == header {
            if entered {
                if backedge.is_some() || path.nonnull != Some(true) {
                    return None;
                }
                if let Some(l) = set
                    && !matches!(path.locals.get(&l), Some(Set))
                {
                    return None;
                }
                backedge = Some(path);
                continue;
            }
            entered = true;
            for (&local, value) in &mut path.locals {
                if Some(local) == set && matches!(value, Set) {
                    continue;
                }
                initial.push((local, value.ptr()?));
                *value = Ptr(State(local));
            }
            initial.sort_by_key(|(local, _)| *local);
        }
        let block = &body.basic_blocks[bb];
        path.statements(tcx, body, bb, receiver, cursor)?;
        let target = match &block.rapx_terminator().kind {
            TerminatorKind::Goto { target, .. } => *target,
            TerminatorKind::Drop { place, target, .. }
                if place.as_local() == set
                    && matches!(path.locals.remove(&place.as_local()?), Some(Set)) =>
            {
                *target
            }
            TerminatorKind::Call { .. } => {
                path.call(tcx, body, bb, !entered, recursive, cursor, &mut set)?
            }
            TerminatorKind::SwitchInt { discr, targets } if entered => {
                let other = path.split(body, discr, &mut cursor)?;
                pending.push((targets.target_for_value(0), other));
                targets.target_for_value(1)
            }
            TerminatorKind::Return => {
                let result = match *path.locals.get(&RETURN_PLACE)? {
                    Wrapper(inner) if header.is_none() => {
                        if !eligible(tcx, inner) || tcx.parent(inner) != id {
                            return None;
                        }
                        let inner_body = tcx.optimized_mir(inner);
                        if inner_body.arg_count != 2
                            || inner_body.local_decls[ptr].ty != body.local_decls[ptr].ty
                            || !matches!(
                                inner_body.local_decls[set_arg].ty.kind(),
                                TyKind::Ref(_, _, Mutability::Mut)
                            )
                        {
                            return None;
                        }
                        return extract(tcx, inner, true);
                    }
                    Forward(i) if backedge.is_none() => {
                        path.locals.insert(ptr, Ptr(Field(i)));
                        backedge = Some(path);
                        continue;
                    }
                    Condition(Test::Bool(b)) if path.repeated => {
                        repeat = Some(b);
                        continue;
                    }
                    Condition(t) if !path.forwarded && !path.repeated => t,
                    _ => return None,
                };
                match path.nonnull? {
                    false => post = Some(result),
                    true if result == Test::Bool(false) => failures.push(path.actions),
                    _ => return None,
                }
                continue;
            }
            _ => return None,
        };
        pending.push((target, path));
    }
    // Every alternative must stop immediately, without extra reads or effects.
    let Path {
        mut actions,
        locals,
        inserted,
        ..
    } = backedge?;
    let cursor = cursor?;
    let index = initial.iter().position(|(l, _)| *l == cursor)?;
    let (_, Input(start)) = initial.remove(index) else {
        return None;
    };
    let Field(successor) = locals.get(&cursor)?.ptr()? else {
        return None;
    };
    let mut state = Vec::new();
    for (local, init) in initial {
        state.push((local, init, locals.get(&local)?.ptr()?));
    }
    for mut failure in failures {
        let Action::Require(test) = failure.pop()? else {
            return None;
        };
        failure.push(Action::Require(test.invert()));
        if !actions.starts_with(&failure) {
            return None;
        }
    }
    if inserted {
        let Action::Visit { on_repeat } = actions.first_mut()? else {
            return None;
        };
        *on_repeat = repeat?;
    } else if recursive || set.is_some() {
        return None;
    }
    Some(Summary {
        helper: recursive.then_some(id),
        start,
        successor,
        state,
        cursor,
        actions,
        post: post?,
    })
}
