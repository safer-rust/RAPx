//! Induction at one loop head over scalar MIR locals. The prefix supplies the
//! base case and the frame. Only a proved invariant is used on backedges.

use super::cfg::LoopCfg;
use super::formals;
use super::spec::{LoopSpec, Predicate, Term};
use crate::compat::{FxHashMap, FxHashSet, MirTerminatorExt as _};
use crate::contract::{
    ContractExpr, ContractKind, PlaceBase, Property, PropertyArg, PropertyKind, RelOp,
};
use crate::util::mir_scan::get_fn_safety;
use crate::util::mir_utils;
use crate::verify::target::FunctionTarget;
use crate::vm::integer::{IntLayout, binop_with_overflow, u128_term};
use rustc_hir::Safety;
use rustc_middle::{
    mir::{
        AssertKind, BasicBlock, BinOp, Body, Local, Operand, Place, ProjectionElem, Rvalue,
        START_BLOCK, StatementKind, TerminatorKind, UnwindAction,
    },
    ty::{Ty, TyCtxt, TyKind},
};
use z3::{
    Context, SatResult, Solver,
    ast::{Ast, Bool, Int},
};

type Checked<T> = Result<T, String>;

#[derive(Clone)]
enum Value<'z> {
    Number(Int<'z>),
    OverflowPair(Int<'z>, Int<'z>),
    Unit,
}

#[derive(Clone, Default)]
struct State<'z> {
    locals: FxHashMap<Local, Value<'z>>,
    premises: Vec<Bool<'z>>,
}

struct Engine<'a, 'z, 'tcx> {
    tcx: TyCtxt<'tcx>,
    z3: &'z Context,
    body: &'a Body<'tcx>,
    target: &'a FunctionTarget<'tcx>,
    spec: &'a LoopSpec,
    cfg: &'a LoopCfg,
    writes: FxHashSet<Local>,
}

pub(super) fn check<'tcx>(
    tcx: TyCtxt<'tcx>,
    target: &FunctionTarget<'tcx>,
    body: &Body<'tcx>,
    cfg: &LoopCfg,
    spec: &LoopSpec,
    path_limit: usize,
) -> Checked<()> {
    let z3 = crate::vm::session::new_z3_context();
    let mut writes = FxHashSet::default();
    for bb in &cfg.members {
        let data = &body.basic_blocks[*bb];
        for stmt in &data.statements {
            match &stmt.kind {
                StatementKind::Assign(assign) => {
                    writes.insert(assign.0.local);
                }
                StatementKind::StorageLive(l) | StatementKind::StorageDead(l) => {
                    writes.insert(*l);
                }
                _ => {}
            }
        }
        if let TerminatorKind::Call { destination, .. } = &data.rapx_terminator().kind {
            writes.insert(destination.local);
        }
    }
    Engine {
        tcx,
        z3: &z3,
        body,
        target,
        spec,
        cfg,
        writes,
    }
    .run(path_limit)
}

impl<'z, 'tcx> Engine<'_, 'z, 'tcx> {
    fn layout(&self, ty: Ty<'tcx>) -> Option<IntLayout> {
        if ty.is_bool() {
            return IntLayout::new(1, false);
        }
        let signed = match ty.kind() {
            TyKind::Int(_) => true,
            TyKind::Uint(_) => false,
            _ => return None,
        };
        let (_, bytes) = mir_utils::type_layout(self.tcx, self.target.def_id, ty)?;
        IntLayout::new(bytes.checked_mul(8)?.try_into().ok()?, signed)
    }

    fn fresh(&self, state: &mut State<'z>, local: Local) -> Checked<()> {
        let ty = self.body.local_decls[local].ty;
        let layout = self
            .layout(ty)
            .ok_or_else(|| format!("unsupported scalar {local:?}: {ty}"))?;
        let term = Int::fresh_const(self.z3, "loop_local");
        state.premises.push(layout.in_range(self.z3, &term));
        state.locals.insert(local, Value::Number(term));
        Ok(())
    }

    fn bool_int(&self, value: &Bool<'z>) -> Int<'z> {
        value.ite(&Int::from_u64(self.z3, 1), &Int::from_u64(self.z3, 0))
    }

    fn place(&self, state: &State<'z>, place: Place<'tcx>) -> Checked<Value<'z>> {
        let value = state.locals.get(&place.local).ok_or_else(|| {
            let ty = self.body.local_decls[place.local].ty;
            format!("no scalar value for {place:?} (local type {ty})")
        })?;
        if place.projection.is_empty() {
            return Ok(value.clone());
        }
        if place.projection.len() == 1
            && let ProjectionElem::Field(field, _) = place.projection[0].kind()
            && let Value::OverflowPair(result, overflow) = value
        {
            match field.as_usize() {
                0 => return Ok(Value::Number(result.clone())),
                1 => return Ok(Value::Number(overflow.clone())),
                _ => {}
            }
        }
        Err(format!("unsupported scalar projection {place:?}"))
    }

    fn operand(&self, state: &State<'z>, op: &Operand<'tcx>) -> Checked<Value<'z>> {
        match op {
            Operand::Copy(p) | Operand::Move(p) => self.place(state, *p),
            Operand::Constant(c) => {
                let ty = c.const_.ty();
                let val = c
                    .const_
                    .eval(
                        self.tcx,
                        crate::compat::typing_env_post_analysis(self.tcx, self.target.def_id),
                        c.span,
                    )
                    .map_err(|_| format!("unevaluated constant {c:?}"))?;
                if ty.is_unit() {
                    return Ok(Value::Unit);
                }
                let scalar = val
                    .try_to_scalar_int()
                    .ok_or_else(|| format!("unsupported constant {c:?}"))?;
                let layout = self
                    .layout(ty)
                    .ok_or_else(|| format!("unsupported scalar type {ty}"))?;
                let bits = u128_term(self.z3, scalar.to_bits(scalar.size()));
                Ok(Value::Number(layout.wrap(self.z3, &bits).simplify()))
            }
            _ => Err(format!("unsupported operand {op:?}")),
        }
    }

    fn number(&self, state: &State<'z>, op: &Operand<'tcx>) -> Checked<Int<'z>> {
        match self.operand(state, op)? {
            Value::Number(value) => Ok(value),
            _ => Err(format!("expected scalar operand {op:?}")),
        }
    }

    fn rvalue(&self, state: &State<'z>, rhs: &Rvalue<'tcx>) -> Checked<Value<'z>> {
        match rhs {
            Rvalue::Use(op, ..) => self.operand(state, op),
            Rvalue::BinaryOp(op, operands) => {
                let (left, right) = &**operands;
                let a = self.number(state, left)?;
                let b = self.number(state, right)?;
                let layout = self
                    .layout(left.ty(self.body, self.tcx))
                    .ok_or("unsupported integer layout")?;
                let result = match op {
                    BinOp::Eq => self.bool_int(&a._eq(&b)),
                    BinOp::Ne => self.bool_int(&a._eq(&b).not()),
                    BinOp::Lt => self.bool_int(&a.lt(&b)),
                    BinOp::Le => self.bool_int(&a.le(&b)),
                    BinOp::Gt => self.bool_int(&a.gt(&b)),
                    BinOp::Ge => self.bool_int(&a.ge(&b)),
                    BinOp::Add
                    | BinOp::Sub
                    | BinOp::Mul
                    | BinOp::AddWithOverflow
                    | BinOp::SubWithOverflow
                    | BinOp::MulWithOverflow => {
                        let paired_op = match op {
                            BinOp::Add | BinOp::AddWithOverflow => BinOp::AddWithOverflow,
                            BinOp::Sub | BinOp::SubWithOverflow => BinOp::SubWithOverflow,
                            _ => BinOp::MulWithOverflow,
                        };
                        let result = binop_with_overflow(self.z3, layout, paired_op, &a, &b);
                        if *op == paired_op {
                            return Ok(Value::OverflowPair(
                                result.value,
                                self.bool_int(&result.overflow),
                            ));
                        }
                        result.value
                    }
                    _ => return Err(format!("unsupported integer operation {op:?}")),
                };
                Ok(Value::Number(result))
            }
            _ => Err(format!("unsupported scalar rvalue {rhs:?}")),
        }
    }

    fn statement(&self, state: &mut State<'z>, kind: &StatementKind<'tcx>) -> Checked<()> {
        match kind {
            StatementKind::Assign(assign) if assign.0.projection.is_empty() => {
                let value = self.rvalue(state, &assign.1)?;
                state.locals.insert(assign.0.local, value);
            }
            StatementKind::StorageLive(local) | StatementKind::StorageDead(local) => {
                state.locals.remove(local);
            }
            StatementKind::Nop | StatementKind::Coverage(..) | StatementKind::ConstEvalCounter => {}
            _ => return Err(format!("unsupported scalar statement {kind:?}")),
        }
        Ok(())
    }

    fn predicate(&self, state: &State<'z>, predicate: &Predicate) -> Checked<Bool<'z>> {
        let term = |part: &Term| match part {
            Term::Local(l) => match state.locals.get(l) {
                Some(Value::Number(n)) => Ok(n.clone()),
                _ => Err(format!("missing annotation value for {l:?}")),
            },
            Term::Const(i) => Ok(Int::from_str(self.z3, &i.to_string()).expect("integer numeral")),
        };
        Ok(compare(
            predicate.op,
            term(&predicate.lhs)?,
            term(&predicate.rhs)?,
        ))
    }

    fn solver(&self, state: &State<'z>) -> Solver<'z> {
        let solver = Solver::new(self.z3);
        for premise in &state.premises {
            solver.assert(premise);
        }
        solver
    }

    fn prove(&self, state: &State<'z>, goal: Bool<'z>, label: &str, bb: BasicBlock) -> Checked<()> {
        let solver = self.solver(state);
        solver.assert(&goal.not());
        match solver.check() {
            SatResult::Unsat => Ok(()),
            SatResult::Sat => Err(format!(
                "{label} at {bb:?} is not implied by the scalar state"
            )),
            SatResult::Unknown => Err(format!("solver could not discharge {label} at {bb:?}")),
        }
    }

    fn prove_list(
        &self,
        state: &State<'z>,
        list: &[Predicate],
        label: &str,
        bb: BasicBlock,
    ) -> Checked<()> {
        for (index, predicate) in list.iter().enumerate() {
            self.prove(state, self.predicate(state, predicate)?, label, bb)
                .map_err(|reason| format!("{reason} (clause {})", index + 1))?;
        }
        Ok(())
    }

    fn arbitrary_head(&self, state: &mut State<'z>) -> Checked<()> {
        for local in &self.writes {
            // Premises containing the previous SSA symbol still describe only
            // that old value. Frame locals keep their bindings and correlations.
            state.locals.remove(local);
            if self.layout(self.body.local_decls[*local].ty).is_some() {
                self.fresh(state, *local)?;
            }
        }
        for predicate in &self.spec.invariant {
            let fact = self.predicate(state, predicate)?;
            state.premises.push(fact);
        }
        Ok(())
    }

    fn checkpoints(&self, state: &State<'z>, bb: BasicBlock, index: usize) -> Checked<()> {
        for cp in self
            .target
            .all_checkpoints()
            .filter(|cp| cp.block == bb && cp.stmt_index == index)
        {
            let block = &self.body.basic_blocks[bb];
            let Some(callee) = cp.callee else {
                return Err(format!("unresolved scalar checkpoint at {bb:?}[{index}]"));
            };
            let TerminatorKind::Call { func, args, .. } = &block.rapx_terminator().kind else {
                return Err(format!("expected a scalar call at {bb:?}[{index}]"));
            };
            if index != block.statements.len() || mir_utils::dep_callee_def_id(func) != Some(callee)
            {
                return Err(format!(
                    "checkpoint is not the direct call at {bb:?}[{index}]"
                ));
            }
            let declared = formals::declared(self.tcx, callee)?;
            match_contracts(
                &declared,
                self.target.properties_for_callsite(cp),
                args.len(),
            )?;
            let mut formals = State::default();
            for (i, arg) in args.iter().enumerate() {
                let actual = self.number(state, &arg.node)?;
                formals
                    .locals
                    .insert(Local::from_usize(i + 1), Value::Number(actual));
            }
            for predicate in &declared {
                self.prove(state, self.predicate(&formals, predicate)?, "ValidNum", bb)
                    .map_err(|reason| {
                        format!(
                            "{reason} (call to {}, statement {index})",
                            cp.callee_name(self.tcx)
                        )
                    })?;
            }
        }
        Ok(())
    }

    fn run(&self, path_limit: usize) -> Checked<()> {
        let mut initial = State::default();
        for arg in self.body.args_iter() {
            // An unrepresented argument imposes no constraint on the scalar
            // state. A reachable read of it is rejected by `place`.
            let ty = self.body.local_decls[arg].ty;
            if ty.is_integral() || ty.is_bool() {
                self.fresh(&mut initial, arg)?;
            }
        }
        // Safe callers need not establish a safety precondition. A checked
        // input bound in the function body reaches the loop via normal MIR transfer.
        if get_fn_safety(self.tcx, self.target.def_id) == Safety::Unsafe
            && let Ok(declared) = formals::declared(self.tcx, self.target.def_id)
        {
            for predicate in &declared {
                let fact = self.predicate(&initial, predicate)?;
                initial.premises.push(fact);
            }
        }
        let mut work = vec![(START_BLOCK, false, initial)];
        let mut budget = path_limit.saturating_mul(self.body.basic_blocks.len().saturating_add(1));
        while let Some((bb, mut in_loop, mut state)) = work.pop() {
            if budget == 0 {
                return Err("loop proof exhausted its path budget".into());
            }
            budget -= 1;
            if self.solver(&state).check() == SatResult::Unsat {
                continue;
            }
            if bb == self.cfg.header {
                if in_loop {
                    self.prove_list(
                        &state,
                        &self.spec.invariant,
                        "loop_invariant (backedge)",
                        bb,
                    )?;
                    continue;
                }
                self.prove_list(&state, &self.spec.requires, "loop_requires (entry)", bb)?;
                self.prove_list(&state, &self.spec.invariant, "loop_invariant (entry)", bb)?;
                self.arbitrary_head(&mut state)?;
                in_loop = true;
            } else if self.cfg.members.contains(&bb) && !in_loop {
                return Err(format!("unaccounted entry at {bb:?}"));
            }
            let data = &self.body.basic_blocks[bb];
            for (i, stmt) in data.statements.iter().enumerate() {
                self.checkpoints(&state, bb, i)?;
                self.statement(&mut state, &stmt.kind)?;
            }
            self.checkpoints(&state, bb, data.statements.len())?;
            let mut edge = |next, state: State<'z>| -> Checked<()> {
                let exits = in_loop && !self.cfg.members.contains(&next);
                if exits {
                    self.prove_list(&state, &self.spec.ensures, "loop_ensures (exit)", bb)?;
                }
                work.push((next, in_loop && !exits, state));
                Ok(())
            };
            match &data.rapx_terminator().kind {
                TerminatorKind::Goto { target, .. } => edge(*target, state)?,
                TerminatorKind::SwitchInt { discr, targets } => {
                    let value = self.number(&state, discr)?;
                    let layout = self
                        .layout(discr.ty(self.body, self.tcx))
                        .ok_or("unsupported switch discriminant")?;
                    let mut otherwise = state.clone();
                    for (bits, next) in targets.iter() {
                        let guard = value._eq(&layout.wrap(self.z3, &u128_term(self.z3, bits)));
                        let mut arm = state.clone();
                        arm.premises.push(guard.clone());
                        otherwise.premises.push(guard.not());
                        edge(next, arm)?;
                    }
                    edge(targets.otherwise(), otherwise)?;
                }
                TerminatorKind::Assert {
                    cond,
                    expected,
                    target,
                    msg,
                    unwind,
                    ..
                } if matches!(&**msg, AssertKind::Overflow(..))
                    && !matches!(unwind, UnwindAction::Cleanup(_)) =>
                {
                    let condition = self.number(&state, cond)?;
                    state
                        .premises
                        .push(condition._eq(&Int::from_u64(self.z3, u64::from(*expected))));
                    edge(*target, state)?;
                }
                TerminatorKind::Call {
                    func,
                    args,
                    destination,
                    target: Some(next),
                    unwind,
                    ..
                } if destination.projection.is_empty()
                    && mir_utils::dep_callee_def_id(func).is_some()
                    && !matches!(unwind, UnwindAction::Cleanup(_)) =>
                {
                    // The fragment never forms a borrow or raw pointer. With scalar
                    // by-value arguments a returning call can only change its result.
                    for arg in args.iter() {
                        self.number(&state, &arg.node)?;
                    }
                    if self.body.local_decls[destination.local].ty.is_unit() {
                        state.locals.insert(destination.local, Value::Unit);
                    } else {
                        self.fresh(&mut state, destination.local)?;
                    }
                    edge(*next, state)?;
                }
                TerminatorKind::Return if !in_loop => {}
                other => {
                    return Err(format!(
                        "unsupported scalar terminator at {bb:?}: {other:?}"
                    ));
                }
            }
        }
        Ok(())
    }
}

/// Require a one-to-one match, including multiplicity, between the actual
/// safety obligations at this call and the predicates read from its declaration.
/// The shared resolver's output is used only to reject mismatches. All solver
/// terms are built from the independently bound declaration.
fn match_contracts(
    declared: &[Predicate],
    collected: &[Property<'_>],
    arity: usize,
) -> Checked<()> {
    if declared.is_empty() || collected.is_empty() {
        return Err("no direct scalar ValidNum declaration for this checkpoint".into());
    }
    let term = |expr: &ContractExpr<'_>| match expr {
        ContractExpr::Const(c) => i128::try_from(*c).ok().map(Term::Const),
        ContractExpr::Unary {
            op: crate::contract::UnaryOp::Neg,
            expr,
        } => match &**expr {
            ContractExpr::Const(c) => i128::try_from(*c).ok().map(|i| Term::Const(-i)),
            _ => None,
        },
        ContractExpr::Place(p) if p.projections.is_empty() => match p.base {
            PlaceBase::Arg(i) if i < arity => Some(Term::Local(Local::from_usize(i + 1))),
            PlaceBase::Local(i) if (1..=arity).contains(&i) => {
                Some(Term::Local(Local::from_usize(i)))
            }
            _ => None,
        },
        _ => None,
    };
    let mut remaining = declared.to_vec();
    for prop in collected {
        let Property::Atom(atom) = prop else {
            return Err("unsupported compound checkpoint property".into());
        };
        let [PropertyArg::Predicates(predicates)] = atom.args.as_slice() else {
            return Err("expected numeric checkpoint predicates".into());
        };
        if atom.kind != PropertyKind::ValidNum
            || atom.contract_kind != ContractKind::Precond
            || predicates.is_empty()
        {
            return Err(format!("unsupported scalar property {:?}", atom.kind));
        }
        for p in predicates {
            let item = Predicate {
                lhs: term(&p.lhs).ok_or("unsupported checkpoint operand")?,
                op: p.op,
                rhs: term(&p.rhs).ok_or("unsupported checkpoint operand")?,
            };
            let i = remaining
                .iter()
                .position(|x| *x == item)
                .ok_or("checkpoint differs from the declared ValidNum")?;
            remaining.swap_remove(i);
        }
    }
    if remaining.is_empty() {
        Ok(())
    } else {
        Err("incomplete set of checkpoint properties".into())
    }
}

fn compare<'z>(op: RelOp, left: Int<'z>, right: Int<'z>) -> Bool<'z> {
    match op {
        RelOp::Eq => left._eq(&right),
        RelOp::Ne => left._eq(&right).not(),
        RelOp::Lt => left.lt(&right),
        RelOp::Le => left.le(&right),
        RelOp::Gt => left.gt(&right),
        RelOp::Ge => left.ge(&right),
    }
}
