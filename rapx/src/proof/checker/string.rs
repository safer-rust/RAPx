//! Checker for `ValidString`: UTF-8 validity of specified byte ranges.

use crate::contract::Property;
use crate::proof::result::{CheckResult, UnknownReason};
use crate::vm::query_context::QueryContext;
use crate::vm::{ByteOrder, state::VmExecutor};
use safety_tags::{spec::ValidString, strings::Utf8Input};
use z3::{
    SatResult, Solver,
    ast::{Ast, Int},
};

use super::PropertyChecker;

impl PropertyChecker {
    /// Use a model value only when every state on this path has the same value.
    pub(super) fn path_unique_u64(solver: &Solver, term: &Int) -> Option<u64> {
        if let Some(value) = term.simplify().as_u64() {
            return Some(value);
        }
        let value = crate::solver::model(solver)?.eval(term, true)?.as_u64()?;
        solver.push();
        solver.assert(&term.eq(&Int::from_u64(value)).not());
        let unique = crate::solver::check(solver) == SatResult::Unsat;
        solver.pop(1).expect("solver scope was pushed");
        unique.then_some(value)
    }

    /// Check whether any feasible input violates UTF-8 validity.
    fn check_utf8_alloc<'tcx>(
        &self,
        vm_state: &VmExecutor<'tcx>,
        solver: &Solver,
        alloc_id: crate::vm::state::AllocId,
        start: &Int,
        len: &Int,
        order: ByteOrder,
    ) -> CheckResult {
        if let Some(result) = ValidString::check_range(
            vm_state.allocation_is_dead(alloc_id),
            order == ByteOrder::Forward,
            || vm_state.is_utf8_trusted(alloc_id, start, len),
        ) {
            return CheckResult::from_evidence(result);
        }
        let (Some(start), Some(len)) = (
            Self::path_unique_u64(solver, start),
            Self::path_unique_u64(solver, len),
        ) else {
            return CheckResult::Unknown(UnknownReason::Unimplemented);
        };
        let (Ok(start), Ok(len)) = (usize::try_from(start), usize::try_from(len)) else {
            return CheckResult::Unknown(UnknownReason::Unimplemented);
        };
        let Some(valid) = vm_state.utf8_validity(alloc_id, start, len, order) else {
            return CheckResult::Unknown(UnknownReason::Unimplemented);
        };

        // Inconsistent VM constraints would make every counterexample query unsatisfiable.
        match crate::solver::check(solver) {
            SatResult::Sat => self.smt_check(solver, &valid.not()),
            SatResult::Unsat => CheckResult::Unknown(UnknownReason::Unimplemented),
            SatResult::Unknown => CheckResult::Unknown(UnknownReason::from_solver(solver)),
        }
    }

    pub(super) fn check_valid_string<'tcx>(
        &self,
        vm_state: &VmExecutor<'tcx>,
        query: &QueryContext<'tcx>,
        property: &Property<'tcx>,
    ) -> CheckResult {
        let solver = Solver::new();
        vm_state.assert_all(&solver);
        let Some(args) = safety_tags::spec::ValidStringArgs::from_property(property) else {
            return CheckResult::Unknown(UnknownReason::Unimplemented);
        };
        let input = match args.n {
            None => Utf8Input::Iterator,
            Some(n) => {
                let Some(count) = self.resolve_operand_term(vm_state, query, n) else {
                    return CheckResult::Unknown(UnknownReason::Unimplemented);
                };
                Utf8Input::Bytes(count)
            }
        };
        if let Utf8Input::Bytes(count) = &input
            && vm_state.path_implies(&count.eq(vm_state.int(0)))
        {
            return CheckResult::ProvedByRule;
        }
        let Some(value) = args
            .p
            .expr()
            .and_then(|p| vm_state.callsite_contract_target_expr(&query.args, p))
        else {
            return CheckResult::Unknown(UnknownReason::Unimplemented);
        };
        if let Utf8Input::Bytes(count) = &input {
            let Some(prov) = value.provenance.as_ref() else {
                return CheckResult::Unknown(UnknownReason::Unimplemented);
            };
            return self.check_utf8_alloc(
                vm_state,
                &solver,
                prov.alloc_id,
                &prov.offset,
                count,
                ByteOrder::Forward,
            );
        }

        // Decode the bytes in the order produced by the iterator.
        if let Some((alloc_id, start, len, order)) = vm_state.iter_byte_range(&value) {
            return self.check_utf8_alloc(vm_state, &solver, alloc_id, &start, &len, order);
        }
        CheckResult::Unknown(UnknownReason::Unimplemented)
    }
}
