//! Checker for `ValidString`: UTF-8 validity of specified byte ranges.

use crate::contract::Property;
use crate::verify::checkpoint::Checkpoint;
use crate::verify::report::{CheckResult, UnknownReason};
use crate::vm::{ByteOrder, state::VmExecutor};
use z3::{
    Context, SatResult, Solver,
    ast::{Ast, Int},
};

use super::PropertyChecker;

impl PropertyChecker {
    /// Use a model value only when every state on this path has the same value.
    fn path_unique_u64<'z3>(
        solver: &Solver<'z3>,
        ctx: &'z3 Context,
        term: &Int<'z3>,
    ) -> Option<u64> {
        if let Some(value) = term.simplify().as_u64() {
            return Some(value);
        }
        if solver.check() != SatResult::Sat {
            return None;
        }
        let value = solver.get_model()?.eval(term, true)?.as_u64()?;
        solver.push();
        solver.assert(&term._eq(&Int::from_u64(ctx, value)).not());
        let unique = solver.check() == SatResult::Unsat;
        solver.pop(1);
        unique.then_some(value)
    }

    /// Check tracked UTF-8 bytes, separating proved validity, proved
    /// invalidity, and unresolved symbolic contents.
    fn check_utf8_alloc<'z3, 'tcx>(
        &self,
        vm_state: &VmExecutor<'z3, 'tcx>,
        solver: &Solver<'z3>,
        alloc_id: crate::vm::state::AllocId,
        start: &Int<'z3>,
        len: &Int<'z3>,
        order: ByteOrder,
    ) -> CheckResult {
        if vm_state.allocation_is_dead(alloc_id) {
            return CheckResult::Failed;
        }
        if order == ByteOrder::Forward && vm_state.is_utf8_trusted(alloc_id, start, len) {
            return CheckResult::ProvedByRule;
        }
        let (Some(start), Some(len)) = (
            Self::path_unique_u64(solver, vm_state.z3_ctx, start),
            Self::path_unique_u64(solver, vm_state.z3_ctx, len),
        ) else {
            return CheckResult::Unknown(UnknownReason::Unimplemented);
        };
        let (Ok(start), Ok(len)) = (usize::try_from(start), usize::try_from(len)) else {
            return CheckResult::Unknown(UnknownReason::Unimplemented);
        };
        let Some(valid) = vm_state.utf8_validity(alloc_id, start, len, order) else {
            return CheckResult::Unknown(UnknownReason::Unimplemented);
        };

        solver.push();
        solver.assert(&valid);
        let r = solver.check();
        let unknown_reason = (r == SatResult::Unknown).then(|| UnknownReason::from_solver(solver));
        solver.pop(1);
        if r == SatResult::Unsat {
            return CheckResult::Failed;
        }
        if r == SatResult::Unknown {
            return CheckResult::Unknown(unknown_reason.unwrap());
        }
        solver.push();
        solver.assert(&valid.not());
        let r = solver.check();
        let unknown_reason = (r == SatResult::Unknown).then(|| UnknownReason::from_solver(solver));
        solver.pop(1);
        match r {
            SatResult::Unsat => CheckResult::ProvedBySmt,
            SatResult::Sat => CheckResult::Unknown(UnknownReason::Unimplemented),
            SatResult::Unknown => CheckResult::Unknown(unknown_reason.unwrap()),
        }
    }

    pub(super) fn check_valid_string<'z3, 'tcx>(
        &self,
        vm_state: &VmExecutor<'z3, 'tcx>,
        checkpoint: &Checkpoint<'tcx>,
        property: &Property<'tcx>,
    ) -> CheckResult {
        let solver = Solver::new(vm_state.z3_ctx);
        vm_state.assert_all(&solver);
        // Empty byte range: trivially valid UTF-8.
        let count = property
            .args()
            .get(2)
            .and_then(|a| self.resolve_arg_term(vm_state, checkpoint, a));
        if count.as_ref().and_then(|count| count.simplify().as_u64()) == Some(0) {
            return CheckResult::ProvedByRule;
        }

        let Some(value) = self.target_value(vm_state, checkpoint, property) else {
            return CheckResult::Unknown(UnknownReason::Unimplemented);
        };
        if property.args().len() == 3 {
            let (Some(prov), Some(count)) = (value.provenance.as_ref(), count.as_ref()) else {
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
