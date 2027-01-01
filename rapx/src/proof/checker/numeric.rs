//! Checker for `ValidNum`: numeric-interval and predicate reasoning.
//!
//! Evaluates each `NumericPredicate` to a Z3 comparison and discharges it with
//! `assert_all` plus guarded Euclidean-division identities for mathematical
//! contract expressions. Machine-integer relations come from the VM itself.

use crate::analysis::dataflow::call_summary;
use crate::contract::{BinOp, ContractExpr, NumericPredicate, PlaceBase, Property, PropertyKind};
use crate::def_ids::intrinsic_api;
use crate::proof::result::{CheckResult, UnknownReason};
use crate::vm::query_context::QueryContext;
use crate::vm::state::VmExecutor;
use rustc_middle::mir::Operand;
use safety_tags::spec::{UnwrapArgs, ValidNum, ValidNumArgs};
use z3::{
    SatResult, Solver, Tactic,
    ast::{Ast, Bool, Int},
};

use super::PropertyChecker;

fn numeric_violation(vm: &VmExecutor<'_>, solver: &Solver) -> CheckResult {
    if crate::proof::recursive::confirm_witness(solver, &vm.recursive_summaries()) {
        CheckResult::Failed
    } else {
        CheckResult::Unknown(UnknownReason::IncompleteInline)
    }
}

impl PropertyChecker {
    /// Resolve variant names and discriminants through rustc, including explicit repr values.
    pub(super) fn check_unwrap<'tcx>(
        &self,
        vm: &VmExecutor<'tcx>,
        query: &QueryContext<'tcx>,
        property: &Property<'tcx>,
    ) -> CheckResult {
        let Some(matches) = UnwrapArgs::from_property(property).and_then(|args| {
            let value = vm.callsite_contract_target_expr(&query.args, args.value.expr()?)?;
            vm.unwrap_condition(&value, args.variant)
        }) else {
            return CheckResult::Unknown(UnknownReason::UnsupportedProperty);
        };
        let solver = Solver::new();
        vm.assert_all(&solver);
        crate::proof::query::check_negated(&solver, &matches.not())
    }

    // When a numeric alternative is false, the remaining obligation
    // must hold under that same valuation. Recheck with a fresh cache.
    pub(super) fn check_guarded_disjunction<'tcx>(
        &self,
        vm: &VmExecutor<'tcx>,
        query: &QueryContext<'tcx>,
        property: &Property<'tcx>,
        results: &[CheckResult],
    ) -> Option<CheckResult> {
        let mut guards = Vec::new();
        let mut obligation = None;
        for (branch, result) in property.disjuncts().iter().zip(results) {
            if branch.contract_kind() != safety_tags::ContractKind::Precond {
                return None;
            }
            if let Some(args) = ValidNumArgs::from_property(branch) {
                let terms = args
                    .condition
                    .iter()
                    .map(|pred| self.numeric_condition(vm, Some(query), pred))
                    .collect::<Option<Vec<_>>>()?;
                guards.push(ValidNum::all(terms)?);
            } else if branch.kind() == Some(PropertyKind::Size)
                && matches!(result, CheckResult::Failed)
            {
                continue;
            } else if obligation.replace(branch).is_some() {
                return None;
            }
        }
        let obligation = obligation?;
        if guards.is_empty() {
            return None;
        }
        let condition = Bool::or(&guards);
        if vm.path_implies(&condition) {
            return Some(CheckResult::ProvedBySmt);
        }
        let mut remaining = vm.clone();
        remaining.push_path_constraint(condition.not());
        Some(self.check_inner(&remaining, query, obligation, &Default::default()))
    }

    /// A boolean return guard and its conclusion must hold on the same model.
    /// Checking the alternatives separately can lose their correlation.
    pub(super) fn check_numeric_disjunction<'tcx>(
        &self,
        vm_state: &VmExecutor<'tcx>,
        query: &QueryContext<'tcx>,
        property: &Property<'tcx>,
    ) -> Option<CheckResult> {
        let enriched = vm_state.with_recursive_const_args(&query.args);
        let vm_state = enriched.as_ref().unwrap_or(vm_state);
        let solver = Solver::new();
        vm_state.assert_all(&solver);
        let mut disjuncts = Vec::new();
        for disjunct in property.disjuncts() {
            let Property::Atom(atom) = disjunct else {
                return None;
            };
            if matches!(
                atom.kind,
                PropertyKind::IndexInBound | PropertyKind::IndicesDisjoint
            ) {
                disjuncts.push(vm_state.index_contract_condition(disjunct, Some(query))?);
                continue;
            }
            let args = ValidNumArgs::from_property(disjunct)?;
            let mut conjuncts = Vec::with_capacity(args.condition.len());
            for pred in args.condition {
                conjuncts.push(self.numeric_condition(vm_state, Some(query), pred)?);
                self.inject_nia_axioms(vm_state, &solver, Some(query), &pred.lhs);
                self.inject_nia_axioms(vm_state, &solver, Some(query), &pred.rhs);
                self.inject_int_range_axioms(vm_state, &solver, Some(query), &pred.lhs);
                self.inject_int_range_axioms(vm_state, &solver, Some(query), &pred.rhs);
            }
            disjuncts.push(ValidNum::all(conjuncts)?);
        }
        let parts: Vec<_> = disjuncts.iter().collect();
        let condition = Bool::or(&parts);
        solver.assert(&condition.not());
        Some(match crate::solver::check(&solver) {
            SatResult::Unsat => CheckResult::ProvedBySmt,
            SatResult::Sat => numeric_violation(vm_state, &solver),
            SatResult::Unknown => CheckResult::Unknown(UnknownReason::from_solver(&solver)),
        })
    }

    pub(super) fn check_valid_num<'tcx>(
        &self,
        vm_state: &VmExecutor<'tcx>,
        query: &QueryContext<'tcx>,
        property: &Property<'tcx>,
    ) -> CheckResult {
        let enriched = vm_state.with_recursive_const_args(&query.args);
        let vm_state = enriched.as_ref().unwrap_or(vm_state);
        // The library contract names Arg_0 so backward slicing keeps the
        // vector construction; the actual requirement is lane mask validity.
        use intrinsic_api::Intrinsic;
        let intrinsic = intrinsic_api::identify(vm_state.tcx, query.callee);
        if matches!(
            intrinsic,
            Some(Intrinsic::SimdReduceAll | Intrinsic::SimdReduceAny)
        ) {
            return self.check_simd_reduction_mask(vm_state, query);
        }
        if intrinsic == Some(Intrinsic::FloatToIntUnchecked)
            && let (Some(input), Some(dest)) = (query.args.first(), query.destination)
            && call_summary::constant_float_to_int(
                vm_state.tcx,
                input,
                vm_state.frame_body().local_decls[dest].ty,
            )
            .is_some()
        {
            return CheckResult::ProvedByRule;
        }
        let solver = Solver::new();
        vm_state.assert_all(&solver);
        for bound in vm_state.size_upper_bounds() {
            solver.assert(&bound);
        }
        if let Some(args) = ValidNumArgs::from_property(property) {
            let predicates = args.condition;
            if self.all_predicates_are_slice_size_invariant(vm_state, query, predicates) {
                return CheckResult::ProvedByRule;
            }
            for pred in predicates {
                match self.eval_numeric_predicate(vm_state, &solver, Some(query), pred) {
                    Some(r) if !r.is_proved() => return r,
                    None => {
                        return CheckResult::Unknown(UnknownReason::Unimplemented);
                    }
                    _ => {}
                }
            }
            return CheckResult::ProvedByRule;
        }
        let Some(value) = self.target_value(vm_state, query, property) else {
            return CheckResult::Unknown(UnknownReason::Unimplemented);
        };
        if let Some(layout) = property
            .try_type_arg_at(1)
            .and_then(|ty| vm_state.integer_layout(ty))
        {
            solver.push();
            solver.assert(&layout.in_range(&value.z3_term).not());
            let result = match crate::solver::check(&solver) {
                SatResult::Unsat => CheckResult::ProvedBySmt,
                SatResult::Sat => numeric_violation(vm_state, &solver),
                _ => CheckResult::Unknown(UnknownReason::from_solver(&solver)),
            };
            solver.pop(1).expect("solver scope was pushed");
            return result;
        }
        CheckResult::ProvedByRule
    }

    /// The mask reductions are defined only for lanes equal to zero or all ones.
    fn check_simd_reduction_mask<'tcx>(
        &self,
        vm_state: &VmExecutor<'tcx>,
        query: &QueryContext<'tcx>,
    ) -> CheckResult {
        let Some(Operand::Copy(place) | Operand::Move(place)) = query.args.first() else {
            return CheckResult::Unknown(UnknownReason::Unimplemented);
        };
        if !place.projection.is_empty() {
            return CheckResult::Unknown(UnknownReason::Unimplemented);
        }
        let Some((elem_ty, len)) =
            vm_state.simd_lane_type(vm_state.frame_body().local_decls[place.local].ty)
        else {
            return CheckResult::Unknown(UnknownReason::Unimplemented);
        };
        let Some(layout) = vm_state.integer_layout(elem_ty) else {
            return CheckResult::Unknown(UnknownReason::Unimplemented);
        };
        let all_ones = if layout.signed {
            Int::from_i64(-1)
        } else {
            layout.max()
        };
        let mut invalid = Vec::with_capacity(len);
        for index in 0..len {
            let Some(lane) = vm_state.simd_lane(place.local, index) else {
                return CheckResult::Unknown(UnknownReason::Unimplemented);
            };
            invalid.push(ValidNum::mask_lane(vm_state, &lane.z3_term, &all_ones).not());
        }
        let solver = Solver::new();
        vm_state.assert_all(&solver);
        let invalid_lanes: Vec<_> = invalid.iter().collect();
        solver.assert(&Bool::or(&invalid_lanes));
        match crate::solver::check(&solver) {
            SatResult::Unsat => CheckResult::ProvedBySmt,
            SatResult::Sat => numeric_violation(vm_state, &solver),
            SatResult::Unknown => CheckResult::Unknown(UnknownReason::from_solver(&solver)),
        }
    }

    /// If `expr` is a `SliceIndex` range parameter (e.g. `..n`), return its
    /// *exclusive* end term, so `ValidNum(index < CAPACITY)` compares `n` (not
    /// the opaque range value).
    fn range_end_of_lhs<'tcx>(
        &self,
        vm_state: &VmExecutor<'tcx>,
        query: Option<&QueryContext<'tcx>>,
        expr: &ContractExpr<'tcx>,
    ) -> Option<Int> {
        let cp = match expr {
            ContractExpr::Place(cp) => cp,
            _ => return None,
        };
        if !cp.projections.is_empty() {
            return None;
        }
        let ck = query?;
        let op: Option<&Operand<'tcx>> = match cp.base {
            PlaceBase::Arg(n) => ck.args.get(n),
            PlaceBase::Local(n) => vm_state.callsite_operand_for_local(ck, n),
            _ => None,
        };
        let op = op?;
        let end = self.extract_range_end(vm_state, op)?;
        Some(end.z3_term.clone())
    }

    fn numeric_condition<'tcx>(
        &self,
        vm_state: &VmExecutor<'tcx>,
        query: Option<&QueryContext<'tcx>>,
        pred: &NumericPredicate<'tcx>,
    ) -> Option<Bool> {
        let (lhs, is_range) = match self.range_end_of_lhs(vm_state, query, &pred.lhs) {
            Some(end) => (end, true),
            None => (self.eval_validnum_expr(vm_state, query, &pred.lhs)?, false),
        };
        let rhs = self.eval_validnum_expr(vm_state, query, &pred.rhs)?;
        let op = pred.op.for_lhs(is_range);
        Some(crate::solver::numeric::compare(op, &lhs, &rhs))
    }

    pub(super) fn eval_numeric_predicate<'tcx>(
        &self,
        vm_state: &VmExecutor<'tcx>,
        solver: &Solver,
        query: Option<&QueryContext<'tcx>>,
        pred: &NumericPredicate<'tcx>,
    ) -> Option<CheckResult> {
        let condition = self.numeric_condition(vm_state, query, pred)?.simplify();
        if condition.as_bool() == Some(true) {
            return Some(CheckResult::ProvedByRule);
        }
        solver.push();
        vm_state.assert_all(solver);
        // A predicate argument can be a boolean, so it cannot be equated with
        // an iterator's numeric offset. Use only relations from the VM path.
        // NIA helper: inject Euclidean division identity for div operands
        // to help Z3 prove (X/N)*N <= X via X = (X/N)*N + X%N, X%N >= 0.
        self.inject_nia_axioms(vm_state, solver, query, &pred.lhs);
        self.inject_nia_axioms(vm_state, solver, query, &pred.rhs);
        // The VM already supplies machine-integer division semantics. Rebuilding
        // its terms with mathematical division would change signed rounding.
        self.inject_int_range_axioms(vm_state, solver, query, &pred.lhs);
        self.inject_int_range_axioms(vm_state, solver, query, &pred.rhs);
        solver.assert(&condition.not());
        let r0 = crate::solver::check(solver);
        let mut unknown_reason =
            (r0 == SatResult::Unknown).then(|| UnknownReason::from_solver(solver));
        let mut r = match r0 {
            SatResult::Unsat => Some(CheckResult::ProvedBySmt),
            SatResult::Sat => Some(numeric_violation(vm_state, solver)),
            _ => None,
        };
        solver.pop(1).expect("solver scope was pushed");
        // If NIA left the check inconclusive and the predicate involves a
        // multiplication, retry with bit-blasting (`nla2bv`), which is decidable
        // for the bounded integer variables the range axioms pin down.
        if r.is_none() && (self.expr_has_mul(&pred.lhs) || self.expr_has_mul(&pred.rhs)) {
            let bv_solver = Tactic::new("nla2bv").solver();
            vm_state.assert_all(&bv_solver);
            self.inject_nia_axioms(vm_state, &bv_solver, query, &pred.lhs);
            self.inject_nia_axioms(vm_state, &bv_solver, query, &pred.rhs);
            self.inject_int_range_axioms(vm_state, &bv_solver, query, &pred.lhs);
            self.inject_int_range_axioms(vm_state, &bv_solver, query, &pred.rhs);
            bv_solver.assert(&condition.not());
            r = match crate::solver::check_original(&bv_solver) {
                SatResult::Unsat => Some(CheckResult::ProvedBySmt),
                SatResult::Sat => Some(numeric_violation(vm_state, &bv_solver)),
                SatResult::Unknown => {
                    unknown_reason = Some(UnknownReason::from_solver(&bv_solver));
                    r
                }
            };
        }
        r.or_else(|| {
            Some(CheckResult::Unknown(
                unknown_reason.unwrap_or(UnknownReason::Unimplemented),
            ))
        })
    }

    fn eval_validnum_expr<'tcx>(
        &self,
        vm_state: &VmExecutor<'tcx>,
        query: Option<&QueryContext<'tcx>>,
        expr: &ContractExpr<'tcx>,
    ) -> Option<Int> {
        match query {
            Some(query)
                if query
                    .callee
                    .is_some_and(|callee| !crate::def_ids::is_std_api(vm_state.tcx, callee)) =>
            {
                vm_state.eval_user_numeric_contract_tree(expr, query)
            }
            _ => self.eval_contract_expr(vm_state, query, expr),
        }
    }

    fn expr_has_mul<'tcx>(&self, expr: &ContractExpr<'tcx>) -> bool {
        match expr {
            ContractExpr::Binary { op: BinOp::Mul, .. } => true,
            ContractExpr::Binary { lhs, rhs, .. } => {
                self.expr_has_mul(lhs) || self.expr_has_mul(rhs)
            }
            ContractExpr::Unary { expr, .. } => self.expr_has_mul(expr),
            ContractExpr::Len(inner, _) | ContractExpr::IsEmpty(inner, _) => {
                self.expr_has_mul(inner)
            }
            ContractExpr::MethodCall { receiver, args, .. } => {
                self.expr_has_mul(receiver) || args.iter().any(|arg| self.expr_has_mul(arg))
            }
            ContractExpr::If {
                then_expr,
                else_expr,
                ..
            } => self.expr_has_mul(then_expr) || self.expr_has_mul(else_expr),
            _ => false,
        }
    }

    /// Inject `T::MIN <= term <= T::MAX` for every integer-typed place in
    /// `expr`, so that range-redundant bounds (e.g. `lhs - rhs <= u32::MAX`
    /// for `unchecked_sub`) become provable from the operands' types alone.
    fn inject_int_range_axioms<'tcx>(
        &self,
        vm_state: &VmExecutor<'tcx>,
        solver: &Solver,
        query: Option<&QueryContext<'tcx>>,
        expr: &ContractExpr<'tcx>,
    ) {
        match expr {
            ContractExpr::Place(_) => {
                let Some(v) = vm_state.eval_contract_expr_to_value(query, expr) else {
                    return;
                };
                let Some(layout) = vm_state.integer_layout(v.ty) else {
                    return;
                };
                let Some(term) = self.eval_contract_expr(vm_state, query, expr) else {
                    return;
                };
                let domain = layout.in_range(&term);
                if domain.as_bool() != Some(true) {
                    solver.assert(&domain);
                }
            }
            ContractExpr::Binary { lhs, rhs, .. } => {
                self.inject_int_range_axioms(vm_state, solver, query, lhs);
                self.inject_int_range_axioms(vm_state, solver, query, rhs);
            }
            ContractExpr::Unary { expr, .. } => {
                self.inject_int_range_axioms(vm_state, solver, query, expr);
            }
            ContractExpr::Len(inner, _) | ContractExpr::IsEmpty(inner, _) => {
                self.inject_int_range_axioms(vm_state, solver, query, inner);
            }
            ContractExpr::MethodCall { receiver, args, .. } => {
                self.inject_int_range_axioms(vm_state, solver, query, receiver);
                for arg in args {
                    self.inject_int_range_axioms(vm_state, solver, query, arg);
                }
            }
            ContractExpr::If {
                then_expr,
                else_expr,
                ..
            } => {
                self.inject_int_range_axioms(vm_state, solver, query, then_expr);
                self.inject_int_range_axioms(vm_state, solver, query, else_expr);
            }
            _ => {}
        }
    }

    pub(super) fn inject_nia_axioms<'tcx>(
        &self,
        vm_state: &VmExecutor<'tcx>,
        solver: &Solver,
        query: Option<&QueryContext<'tcx>>,
        expr: &ContractExpr<'tcx>,
    ) {
        match expr {
            ContractExpr::Binary {
                op: BinOp::Div,
                lhs,
                rhs,
            } => {
                if let (Some(l), Some(r)) = (
                    self.eval_contract_expr(vm_state, query, lhs),
                    self.eval_contract_expr(vm_state, query, rhs),
                ) {
                    let mul_term = Int::mul(&[&l.div(&r), &r]);
                    // Contract division is mathematical Z3 Int division, whose
                    // matching remainder is modulo, including negative divisors.
                    // No identity is valid for a zero divisor.
                    let rem_term = l.modulo(&r);
                    let sum_term = Int::add(&[&mul_term, &rem_term]);
                    let nonzero = r.eq(&vm_state.int(0)).not();
                    solver.assert(&nonzero.implies(&l.eq(&sum_term)));
                    solver.assert(&nonzero.implies(&rem_term.ge(&vm_state.int(0))));
                }
            }
            ContractExpr::Binary {
                op: BinOp::Mul,
                lhs,
                rhs,
            } => {
                self.inject_nia_axioms(vm_state, solver, query, lhs);
                self.inject_nia_axioms(vm_state, solver, query, rhs);
            }
            ContractExpr::Binary { lhs, rhs, .. } => {
                self.inject_nia_axioms(vm_state, solver, query, lhs);
                self.inject_nia_axioms(vm_state, solver, query, rhs);
            }
            ContractExpr::Unary { expr: inner, .. } => {
                self.inject_nia_axioms(vm_state, solver, query, inner);
            }
            _ => {}
        }
    }
}
