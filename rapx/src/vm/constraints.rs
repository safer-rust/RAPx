//! Path constraints and caches for symbolic terms.

use rustc_middle::{mir::Local, ty::Ty};
use z3::{SatResult, Solver, ast::{Ast, Bool, Int}};

use crate::compat::{FxHashMap, FxHashSet};
use super::{integer, state::AllocId, value::VmValue, VmExecutor};

/// Accumulated solver state for the current path.
///
/// `assertions` is the assertion stream fed to Z3; `term_caches` holds the
/// per-phenomenon term-provenance caches that keep expressions compact and
/// linear.  Everything is path-scoped and monotonic: it accumulates as the VM
/// steps and is never reset within a path (or across inlined frames).
#[derive(Default, Clone)]
pub(crate) struct Constraints<'z3, 'tcx> {
    /// Path conditions, call preconditions, and layout facts asserted to Z3.
    pub(crate) assertions: Vec<Bool<'z3>>,
    /// Path-scoped term provenance caches used to keep expressions compact.
    pub(crate) term_caches: TermCaches<'z3, 'tcx>,
}

/// Term-provenance caches, one per phenomenon the VM must shape by hand.
///
/// Z3's nonlinear integer solver (NIA) cannot rewrite degree-3 products or
/// deeply-nested pointer chains, so the VM records the *semantic meaning* of a
/// symbol (what it divides, which iterator it indexes, …) and uses that
/// provenance later to emit a compact, degree-≤2 term instead.  Each cache is
/// independent — they share only the path-scoped, monotonic lifetime.
#[derive(Default, Clone)]
pub(crate) struct TermCaches<'z3, 'tcx> {
    /// Shared symbolic `sizeof_T` term for each generic type.
    pub(crate) sizes: FxHashMap<Ty<'tcx>, Int<'z3>>,
    /// Positive size terms already proved on this path. Assertions only accumulate.
    pub(crate) non_zst: FxHashSet<Int<'z3>>,
    /// Shared symbolic `align_T` term for each generic type.
    pub(crate) aligns: FxHashMap<Ty<'tcx>, Int<'z3>>,
    /// Bitwise `Not` terms used to recognize alignment masks.
    pub(crate) not_mask_terms: FxHashSet<Int<'z3>>,
    /// Exact-division quotient mapped to its dividend for later bound proofs.
    pub(crate) exact_div_roots: FxHashMap<Int<'z3>, Int<'z3>>,
    /// Non-exact quotient mapped to its dividend and divisor.
    pub(crate) div_roots: FxHashMap<Int<'z3>, (Int<'z3>, Int<'z3>)>,
    /// Iterator offset and optional length, keyed by backing buffer and pointer.
    pub(crate) iter_ptr_offset:
        FxHashMap<(AllocId, Int<'z3>), (AllocId, Int<'z3>, Option<Int<'z3>>)>,
    /// Shared byte-array sentinel outside the `u8` range.
    pub(crate) uninit_byte: Option<Int<'z3>>,
}

impl<'z3, 'tcx> VmExecutor<'z3, 'tcx> {
    /// Record a Z3 condition that must hold on the current execution path.
    pub(crate) fn push_path_constraint(&mut self, condition: Bool<'z3>) {
        self.path_state.constraints.assertions.push(condition);
    }

    pub(crate) fn cached_size(&self, ty: Ty<'tcx>) -> Option<&Int<'z3>> {
        self.path_state.constraints.term_caches.sizes.get(&ty)
    }

    /// Assert path conditions and invariant constraints into a solver.
    pub(crate) fn assert_all(&self, solver: &z3::Solver<'z3>) {
        self.assert_path_constraints(solver);
        for unit in &self.path_state.mem_units {
            let alloc = &unit.allocation;
            if !alloc.is_raw_storage() {
                solver.assert(&alloc.base._eq(&self.int(0)).not());
            }
            solver.assert(&alloc.size.ge(&self.int(0)));
            if alloc.align.simplify().as_u64() != Some(1) {
                solver.assert(&alloc.base.rem(&alloc.align)._eq(&self.int(0)));
            }
        }

        // Whole values (`path == []`) and field values (`path == [i, ..]`) both
        // live in the memory-contents layer.  Field paths exclude the whole
        // value (see [`Self::field_paths`]), so assert the whole value and the
        // fields separately.
        let local_ids: Vec<Local> = self.path_state.current_frame.local_alloc.keys().copied().collect();
        for local in local_ids {
            if let Some(value) = self.local_value(local) {
                self.assert_value_constraints(solver, value);
            }
            for path in self.field_paths(local) {
                if let Some(value) = self.field_value(local, &path) {
                    self.assert_value_constraints(solver, value);
                }
            }
        }
    }

    pub(crate) fn assert_path_constraints(&self, solver: &z3::Solver<'z3>) {
        for cond in &self.path_state.constraints.assertions {
            solver.assert(cond);
        }
    }

    pub(crate) fn path_implies(&self, condition: &Bool<'z3>) -> bool {
        if condition.simplify().as_bool() == Some(true) {
            return true;
        }
        let solver = Solver::new(self.z3_ctx);
        for assertion in &self.path_state.constraints.assertions {
            solver.assert(assertion);
        }
        solver.assert(&condition.not());
        super::integer::check(&solver) == SatResult::Unsat
    }

    /// Assert a single symbolic value's known invariant constraints.
    fn assert_value_constraints(&self, solver: &z3::Solver<'z3>, value: &VmValue<'z3, 'tcx>) {
        if value.facts.non_null {
            solver.assert(&value.z3_term._eq(&self.int(0)).not());
        }
        if let Some(ref prov) = value.provenance {
            let is_scalar = matches!(
                value.ty.kind(),
                rustc_middle::ty::TyKind::Uint(_)
                    | rustc_middle::ty::TyKind::Int(_)
                    | rustc_middle::ty::TyKind::Bool
                    | rustc_middle::ty::TyKind::Char
            );
            if !is_scalar {
                let alloc = self.alloc(prov.alloc_id);
                let expected = Int::add(self.z3_ctx, &[&alloc.base, &prov.offset]);
                solver.assert(&value.z3_term._eq(&expected));
            }
        }
        if matches!(
            value.ty.kind(),
            rustc_middle::ty::TyKind::Uint(_)
                | rustc_middle::ty::TyKind::Bool
                | rustc_middle::ty::TyKind::Char
        ) {
            if !integer::boost_known_nonnegative(&value.z3_term, 5) {
                solver.assert(&value.z3_term.ge(&self.int(0)).simplify());
            }
        }
        if matches!(value.ty.kind(), rustc_middle::ty::TyKind::Bool) {
            solver.assert(&value.z3_term.le(&self.int(1)).simplify());
        }
        if matches!(value.ty.kind(), rustc_middle::ty::TyKind::Char) {
            let max = self.int(0x10FFFF);
            solver.assert(&value.z3_term.le(&max));
        }
    }
}
