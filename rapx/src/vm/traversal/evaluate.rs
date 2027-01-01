//! Bounded evaluation of read-only pointer traversals.
//! Only follow a branch when its outcome is forced. Unknown memory, unsupported
//! effects and exhausted budgets all leave the invariant unproved.

use super::{Action, InputPlace, Summary, Term, Test, summary};
#[cfg(not(rapx_ty_kind_ref))]
use crate::compat::TyKindRef as _;
use crate::{
    compat::{FxHashMap, MirTerminatorExt as _, Spanned},
    def_ids::{
        diagnostic_api,
        other_api::{self, BorrowedStringSetApi},
    },
    util::mir_utils,
    vm::{
        VmExecutor,
        state::{AllocKind, VmValue},
    },
};
use rustc_hir::def_id::DefId;
use rustc_middle::{
    mir::{Body, Local, Operand, ProjectionElem, Rvalue, StatementKind, TerminatorKind},
    ty::{TyCtxt, TyKind},
};
use z3::{
    SatResult, Solver,
    ast::{Ast, Bool, Int},
};

pub(crate) fn pointer_query<'tcx>(tcx: TyCtxt<'tcx>, method: DefId) -> bool {
    if !method.is_local() || !tcx.is_mir_available(method) {
        return false;
    }
    if summary(tcx, method).is_some() {
        return true;
    }
    let sig = tcx.fn_sig(method).skip_binder();
    if !matches!(sig.inputs().skip_binder(), [arg] if arg.is_raw_ptr() || matches!(arg.kind(), TyKind::Ref(_, _, rustc_middle::ty::Mutability::Not)))
        || !sig.output().skip_binder().is_bool()
    {
        return false;
    }
    let body = tcx.optimized_mir(method);
    let is_set = |ty| other_api::pointer_set_pointee(tcx, ty).is_some();
    // A visited set must be local. Reject effects even on branches not taken
    // during evaluation, so the query can also be preserved across pure reads.
    body.local_decls.iter().any(|decl| is_set(decl.ty))
        && body.basic_blocks.iter().all(|block| {
            block
                .statements
                .iter()
                .all(|statement| match &statement.kind {
                    StatementKind::Assign(pair) => {
                        pair.0.as_local().is_some_and(|dest| dest.index() != 1)
                            && match &pair.1 {
                                // In particular, a set reference cannot be copied
                                // from an argument or loaded through a pointer.
                                Rvalue::Use(..) => {
                                    let ty = body.local_decls[pair.0.local].ty;
                                    ty.is_bool() || ty.is_unit() || ty.is_raw_ptr()
                                }
                                Rvalue::Ref(_, _, place) => place
                                    .as_local()
                                    .is_some_and(|l| is_set(body.local_decls[l].ty)),
                                _ => false,
                            }
                    }
                    StatementKind::StorageLive(_)
                    | StatementKind::StorageDead(_)
                    | StatementKind::Nop => true,
                    _ => false,
                })
                && match &block.rapx_terminator().kind {
                    TerminatorKind::Call {
                        func,
                        args,
                        destination,
                        ..
                    } => destination.as_local().is_some_and(|dest| {
                        QueryCall::decode(tcx, method, body, func, args, dest).is_some()
                    }),
                    TerminatorKind::Drop { place, .. } => place
                        .as_local()
                        .is_some_and(|l| is_set(body.local_decls[l].ty)),
                    TerminatorKind::Goto { .. }
                    | TerminatorKind::SwitchInt { .. }
                    | TerminatorKind::Return
                    | TerminatorKind::UnwindResume => true,
                    _ => false,
                }
        })
}

fn local(op: &Operand<'_>) -> Option<Local> {
    mir_utils::operand_mir_place(op)?.as_local()
}

enum QueryCall {
    New,
    IsNull(Local),
    Insert(Local, Local),
}

impl QueryCall {
    fn decode<'tcx>(
        tcx: TyCtxt<'tcx>,
        method: DefId,
        body: &Body<'tcx>,
        func: &Operand<'tcx>,
        args: &[Spanned<Operand<'tcx>>],
        dest: Local,
    ) -> Option<Self> {
        let id = mir_utils::dep_callee_def_id(func)?;
        let is_set = |ty| {
            other_api::pointer_set_pointee(tcx, ty).is_some_and(|inner| {
                inner.is_sized(tcx, crate::compat::typing_env_post_analysis(tcx, method))
            })
        };
        match args {
            [arg] if diagnostic_api::is_ptr_is_null(tcx, id) => {
                Some(Self::IsNull(local(&arg.node)?))
            }
            [] if is_set(body.local_decls[dest].ty)
                && matches!(
                    other_api::borrowed_string_set_api(tcx, id),
                    Some(BorrowedStringSetApi::New)
                ) =>
            {
                Some(Self::New)
            }
            [set, ptr]
                if matches!(
                    other_api::borrowed_string_set_api(tcx, id),
                    Some(BorrowedStringSetApi::Insert)
                ) =>
            {
                let set = local(&set.node)?;
                is_set(body.local_decls[set].ty.peel_refs())
                    .then_some(Self::Insert(set, local(&ptr.node)?))
            }
            _ => None,
        }
    }
}

impl<'tcx> VmExecutor<'tcx> {
    fn live_box_bases(&self) -> impl Iterator<Item = &Int> {
        // Only simultaneously live, non-ZST boxes have distinct bases.
        // External objects can alias even when their allocation IDs differ.
        self.path_state
            .mem_units
            .iter()
            .map(|unit| &unit.allocation)
            .filter(|a| a.fresh_box && !a.dead && !a.function_var_may_free && !a.drop_may_free)
            .map(|a| &a.base)
    }

    /// Resolve exact allocation bases before asking SMT about expressions
    /// such as offsets. A nonempty live box also cannot have a null base.
    fn same_address(&self, a: &Int, b: &Int) -> Option<bool> {
        if a == b {
            return Some(true);
        }
        let known = |p: &Int| p.as_u64() == Some(0) || self.live_box_bases().any(|base| base == p);
        if known(a) && known(b) {
            return Some(false);
        }
        self.decided(a.eq(b))
    }

    fn decided(&self, condition: Bool) -> Option<bool> {
        if let Some(value) = condition.simplify().as_bool() {
            return Some(value);
        }
        let solver = Solver::new();
        self.assert_all(&solver);
        let live: Vec<_> = self.live_box_bases().collect();
        if live.len() > 1 {
            solver.assert(Int::distinct(&live));
        }
        solver.push();
        solver.assert(&condition);
        if crate::solver::check(&solver) == SatResult::Unsat {
            return Some(false);
        }
        solver.pop(1).ok()?;
        solver.assert(condition.not());
        (crate::solver::check(&solver) == SatResult::Unsat).then_some(true)
    }

    fn query_read(&self, ptr: &VmValue<'tcx>, field: usize) -> Option<VmValue<'tcx>> {
        let TyKind::RawPtr(ty, _) = ptr.ty.kind_ref() else {
            return None;
        };
        let prov = ptr.provenance.as_ref()?;
        let alloc = self.alloc(prov.alloc_id);
        if !matches!(alloc.kind, AllocKind::Object)
            || alloc.element_ty.as_ty() != Some(*ty)
            || alloc.parent.is_some()
            || alloc.dead
            || alloc.function_var_may_free
            || alloc.drop_may_free
            || prov.offset.simplify().as_u64() != Some(0)
            || !self.decided(ptr.z3_term.eq(&alloc.base))?
        {
            return None;
        }
        self.load_value(prov.alloc_id, *ty, &[field]).cloned()
    }

    fn evaluate_traversal(&self, s: &Summary) -> Option<bool> {
        let mut state = FxHashMap::default();
        let input = |place| {
            let place = match place {
                InputPlace::Arg(l) => l.into(),
                InputPlace::ReceiverField(i) => {
                    let receiver = Local::from_usize(1);
                    let ty = self.frame_body().local_decls[receiver].ty;
                    let field_ty = mir_utils::projected_field_ty(self.tcx, ty, &[i])?;
                    rustc_middle::mir::Place::from(receiver).project_deeper(
                        &[
                            ProjectionElem::Deref,
                            ProjectionElem::Field(rustc_abi::FieldIdx::from_usize(i), field_ty),
                        ],
                        self.tcx,
                    )
                }
            };
            self.value_of_place(&place)
        };
        let mut cursor = input(s.start)?;
        for &(local, initial, _) in &s.state {
            let value = match initial {
                Term::Input(p) => input(p)?.z3_term,
                Term::Null => Int::from_u64(0),
                _ => return None,
            };
            state.insert(local, value);
        }
        let mut seen = Vec::<Int>::new();
        for _ in 0..crate::limit::CONTRACT_RETURN_VISITS {
            if crate::limit::verify_budget_expired() {
                return None;
            }
            let mut fields = FxHashMap::<usize, VmValue<'tcx>>::default();
            let term = |t, fields: &FxHashMap<usize, VmValue<'tcx>>| {
                Some(match t {
                    Term::Input(p) => input(p)?.z3_term,
                    Term::Null => Int::from_u64(0),
                    Term::State(l) if l == s.cursor => cursor.z3_term.clone(),
                    Term::State(l) => state.get(&l)?.clone(),
                    Term::Field(i) => fields.get(&i)?.z3_term.clone(),
                })
            };
            let test = |t, fields: &FxHashMap<usize, VmValue<'tcx>>| match t {
                Test::Bool(b) => Some(b),
                Test::Equal(a, b, eq) => {
                    Some(self.same_address(&term(a, fields)?, &term(b, fields)?)? == eq)
                }
            };
            if self.same_address(&cursor.z3_term, &Int::from_u64(0))? {
                return test(s.post, &fields);
            }
            for &action in &s.actions {
                match action {
                    Action::Read(i) => {
                        fields.insert(i, self.query_read(&cursor, i)?);
                    }
                    Action::Require(t) => {
                        if !test(t, &fields)? {
                            return Some(false);
                        }
                    }
                    Action::Visit { on_repeat } => {
                        for address in &seen {
                            if self.same_address(&cursor.z3_term, address)? {
                                return Some(on_repeat);
                            }
                        }
                        seen.push(cursor.z3_term.clone());
                    }
                }
            }
            let mut next = FxHashMap::default();
            for &(local, _, update) in &s.state {
                next.insert(local, term(update, &fields)?);
            }
            cursor = fields.remove(&s.successor)?;
            state = next;
        }
        None
    }

    pub(in crate::vm) fn pointer_query_result(&self, method: DefId) -> Option<Int> {
        if let Some(summary) = summary(self.tcx, method) {
            return self
                .evaluate_traversal(&summary)
                .map(|b| Int::from_u64(b as u64));
        }
        let body = self.tcx.optimized_mir(method);
        let mut sets = FxHashMap::<Local, Vec<Int>>::default();
        let mut borrows = FxHashMap::<Local, Local>::default();
        let mut values = FxHashMap::<Local, VmValue<'tcx>>::default();
        let input = Local::from_usize(1);
        let raw_input = body.local_decls[input].ty.is_raw_ptr();
        if raw_input {
            values.insert(input, self.local_value(input)?.clone());
        }
        let mut block = rustc_middle::mir::START_BLOCK;
        for _ in 0..crate::limit::CONTRACT_RETURN_VISITS {
            if crate::limit::verify_budget_expired() {
                return None;
            }
            let data = &body.basic_blocks[block];
            for statement in &data.statements {
                let (dest, rhs) = match &statement.kind {
                    StatementKind::Assign(pair) => (pair.0.as_local()?, &pair.1),
                    StatementKind::StorageLive(_)
                    | StatementKind::StorageDead(_)
                    | StatementKind::Nop => continue,
                    _ => return None,
                };
                if dest.index() == 1 {
                    return None;
                }
                let value = match rhs {
                    Rvalue::Ref(_, _, place) if sets.contains_key(&place.as_local()?) => {
                        borrows.insert(dest, place.local);
                        continue;
                    }
                    Rvalue::Use(Operand::Constant(c), ..) if c.const_.ty().is_unit() => continue,
                    Rvalue::Use(op @ Operand::Constant(c), ..) if c.const_.ty().is_bool() => {
                        self.value_of_operand(op)
                    }
                    Rvalue::Use(op, ..) => {
                        let place = mir_utils::operand_mir_place(op)?;
                        match place.projection.as_slice() {
                            [] => values.get(&place.local)?.clone(),
                            [ProjectionElem::Deref, ProjectionElem::Field(..)]
                                if place.local == input && !raw_input =>
                            {
                                self.value_of_place(place)?
                            }
                            [ProjectionElem::Deref, ProjectionElem::Field(field, _)] => {
                                self.query_read(values.get(&place.local)?, field.index())?
                            }
                            _ => return None,
                        }
                    }
                    _ => return None,
                };
                values.insert(dest, value);
            }
            block = match &data.rapx_terminator().kind {
                TerminatorKind::Return => {
                    return Some(values.get(&Local::from_usize(0))?.z3_term.clone());
                }
                TerminatorKind::Goto { target, .. } => *target,
                TerminatorKind::Drop { place, target, .. } => {
                    sets.remove(&place.as_local()?)?;
                    *target
                }
                TerminatorKind::SwitchInt { discr, targets } => {
                    let v = values.get(&local(discr)?)?;
                    if !v.ty.is_bool() {
                        return None;
                    }
                    targets.target_for_value(self.decided(v.z3_term.eq(1))? as u128)
                }
                TerminatorKind::Call {
                    func,
                    args,
                    destination,
                    target: Some(next),
                    ..
                } => {
                    let dest = destination.as_local()?;
                    let ty = body.local_decls[dest].ty;
                    let result = match QueryCall::decode(self.tcx, method, body, func, args, dest)?
                    {
                        QueryCall::New => {
                            sets.insert(dest, Vec::new());
                            block = *next;
                            continue;
                        }
                        QueryCall::IsNull(arg) => {
                            self.same_address(&values.get(&arg)?.z3_term, &Int::from_u64(0))?
                        }
                        QueryCall::Insert(set, ptr) => {
                            let addresses = sets.get_mut(borrows.get(&set)?)?;
                            let addr = &values.get(&ptr)?.z3_term;
                            let mut fresh = true;
                            for old in addresses.iter() {
                                if self.same_address(addr, old)? {
                                    fresh = false;
                                    break;
                                }
                            }
                            if fresh {
                                addresses.push(addr.clone());
                            }
                            fresh
                        }
                    };
                    values.insert(dest, VmValue::new(Int::from_u64(result as u64), ty));
                    *next
                }
                _ => return None,
            };
        }
        None
    }
}
