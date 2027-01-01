//! Query caches scoped to one immutable symbolic state.

use crate::compat::FxHashMap;
use std::cell::{Cell, RefCell};
use z3::ast::Bool;

/// Query results for one immutable VM state. Never share across execution steps.
#[derive(Default)]
pub(crate) struct PropertyCache {
    pub(crate) reachability: Cell<Option<z3::SatResult>>,
    /// False includes an inconclusive proof; it never discharges a property.
    pub(crate) absent_variants: RefCell<FxHashMap<Bool, bool>>,
}

impl PropertyCache {
    pub(crate) fn is_unreachable(&self, vm_state: &crate::vm::VmExecutor<'_>) -> bool {
        let reachable = if let Some(result) = self.reachability.get() {
            result
        } else {
            let reachability = z3::Solver::new();
            vm_state.assert_path_constraints(&reachability);
            self.reachability(&reachability)
        };
        reachable == z3::SatResult::Unsat
    }

    pub(super) fn reachability(&self, solver: &z3::Solver) -> z3::SatResult {
        self.reachability.get().unwrap_or_else(|| {
            let result = crate::solver::check(solver);
            if result != z3::SatResult::Unknown {
                self.reachability.set(Some(result));
            }
            result
        })
    }
}
