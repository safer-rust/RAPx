//! Path constraints and caches for symbolic terms.

use rustc_middle::{mir::Local, ty::Ty};
use z3::{
    DeclKind, SatResult, Solver,
    ast::{Ast, Bool, Dynamic, Int},
};

use super::{
    VmExecutor, integer,
    state::Allocation,
    value::{Provenance, VmValue},
};
use crate::compat::{FxHashMap, FxHashSet};

/// Accumulated solver state for the current path.
///
/// `assertions` is the assertion stream fed to Z3; `term_caches` holds the
/// per-phenomenon term-provenance caches that keep expressions compact and
/// linear.  Everything is path-scoped and monotonic: it accumulates as the VM
/// steps and is never reset within a path (or across inlined frames).
#[derive(Default, Clone)]
pub(crate) struct Constraints<'tcx> {
    /// Path conditions, call preconditions, and layout facts asserted to Z3.
    pub(crate) assertions: Vec<Bool>,
    /// Disjoint pointer ranges and pairwise disjoint indices from contracts.
    /// Only overlap queries read them, see [`VmExecutor::assert_overlap_query`].
    /// Among the path conditions, a case split per pair would slow every query.
    pub(crate) disjoint_ranges: Vec<Bool>,
    /// Immutable array indices whose selected regions occur in this path.
    pub(super) selected_slots: Vec<(super::slice::IndexValue, Int)>,
    /// Quantified facts for checked disjointness of symbolic index arrays.
    pub(crate) symbolic_disjoint_indices: Vec<Bool>,
    /// Quantified bounds for the elements of symbolic index arrays.
    pub(crate) symbolic_index_bounds: Vec<Bool>,
    /// Session-wide templates only. Concrete bindings stay on this path.
    pub(super) recursive: Option<super::recursive::SummaryCache>,
    pub(super) entry_values: super::entry_value::ProofCache,
    /// Original arguments of the root function for Rust postconditions.
    pub(super) predicate_inputs: Option<std::rc::Rc<[VmValue<'tcx>]>>,
    /// Path-scoped term provenance caches used to keep expressions compact.
    pub(crate) term_caches: TermCaches<'tcx>,
}

/// Term-provenance caches, one per phenomenon the VM must shape by hand.
///
/// Z3's nonlinear integer solver (NIA) cannot rewrite degree-3 products or
/// deeply-nested pointer chains, so the VM records the *semantic meaning* of a
/// symbol (what it divides, which iterator it indexes, …) and uses that
/// provenance later to emit a compact, degree-≤2 term instead.  Each cache is
/// independent — they share only the path-scoped, monotonic lifetime.
#[derive(Default, Clone)]
pub(crate) struct TermCaches<'tcx> {
    /// Return terms bound to proved recursive summaries on this path.
    pub(super) recursive_results: FxHashSet<Int>,
    /// Shared symbolic `sizeof_T` term for each generic type.
    pub(crate) sizes: FxHashMap<Ty<'tcx>, Int>,
    /// Positive size terms already proved on this path. Assertions only accumulate.
    pub(crate) non_zst: FxHashSet<Int>,
    /// A field has the same offset in every instance of a sized type.
    pub(super) field_offsets: FxHashMap<(Ty<'tcx>, usize), Int>,
    /// Shared symbolic `align_T` term for each generic type.
    pub(crate) aligns: FxHashMap<Ty<'tcx>, Int>,
    /// Shared byte-array sentinel outside the `u8` range.
    pub(crate) uninit_byte: Option<Int>,
}

impl<'tcx> VmExecutor<'tcx> {
    /// Record a Z3 condition that must hold on the current execution path.
    pub(crate) fn push_path_constraint(&mut self, condition: Bool) {
        self.path_state.constraints.assertions.push(condition);
    }

    pub(crate) fn cached_size(&self, ty: Ty<'tcx>) -> Option<&Int> {
        self.path_state.constraints.term_caches.sizes.get(&ty)
    }

    pub(crate) fn cached_align(&self, ty: Ty<'tcx>) -> Option<&Int> {
        self.path_state.constraints.term_caches.aligns.get(&ty)
    }

    /// Assert path conditions and invariant constraints into a solver.
    pub(crate) fn assert_all(&self, solver: &Solver) {
        self.assert_path_constraints(solver);
        let zero = self.int(0);
        for unit in &self.path_state.mem_units {
            let alloc = &unit.allocation;
            solver.assert(&alloc.size.ge(&zero));
            assert_address(solver, alloc, &zero, alloc.align.simplify().as_u64());
        }
        self.assert_locals(solver);
    }

    /// [`Self::assert_all`] for a query that asks whether two regions overlap.
    pub(crate) fn assert_overlap_query(&self, solver: &Solver) {
        self.assert_all(solver);
        if self.path_state.constraints.selected_slots.len() > 1 {
            self.assert_symbolic_index_disjointness(solver);
        }
        for fact in &self.path_state.constraints.disjoint_ranges {
            solver.assert(fact);
        }
    }

    pub(crate) fn assert_symbolic_index_disjointness(&self, solver: &Solver) {
        for fact in &self.path_state.constraints.symbolic_disjoint_indices {
            solver.assert(fact);
        }
    }

    pub(crate) fn assert_symbolic_index_bounds(&self, solver: &Solver) {
        for fact in &self.path_state.constraints.symbolic_index_bounds {
            solver.assert(fact);
        }
    }

    /// Only for complete feasibility queries. A later property could refer
    /// to an address that is independent of the current path.
    pub(crate) fn assert_query_constraints(&self, solver: &Solver) {
        self.assert_path_constraints(solver);
        self.assert_locals(solver);
        let zero = self.int(0);
        let aligns = &self.path_state.constraints.term_caches.aligns;
        let mut deferred = Vec::new();
        for unit in &self.path_state.mem_units {
            let alloc = &unit.allocation;
            if alloc.size.as_u64().is_none() {
                solver.assert(&alloc.size.ge(&zero));
            }
            let align = alloc.align.simplify().as_u64();
            // Cached symbolic alignments are constrained to be positive by align_sym.
            let positive = match align {
                Some(n) => n > 0,
                None => aligns.values().any(|a| a == &alloc.align),
            };
            if positive
                && alloc.base.is_const()
                && alloc.base.decl().kind() == DeclKind::Uninterpreted
            {
                deferred.push((alloc, align));
            } else {
                assert_address(solver, alloc, &zero, align);
            }
        }
        // Any omitted integer base can be assigned a positive common
        // multiple of its positive alignments, even if several units share it.
        if deferred.is_empty() {
            return;
        }
        let referenced = crate::solver::referenced_terms(solver);
        for (alloc, align) in deferred {
            if referenced
                .as_ref()
                .is_none_or(|terms| terms.contains(&Dynamic::from_ast(&alloc.base)))
            {
                assert_address(solver, alloc, &zero, align);
            }
        }
    }

    /// Assert only this address's provenance. Facts from other values may
    /// depend on the access currently being checked.
    pub(crate) fn assert_pointer_address(&self, solver: &Solver, address: &Int, prov: &Provenance) {
        let alloc = self.alloc(prov.alloc_id);
        solver.assert(address.eq(&alloc.base + &prov.offset));
        solver.assert(alloc.base.ge(0));
        assert_address(solver, alloc, &self.int(0), alloc.align.simplify().as_u64());
    }

    fn assert_locals(&self, solver: &Solver) {
        // Whole values (`path == []`) and field values (`path == [i, ..]`) both
        // live in the memory-contents layer.  Field paths exclude the whole
        // value (see [`Self::field_paths`]), so assert the whole value and the
        // fields separately.
        let local_ids: Vec<Local> = self
            .path_state
            .current_frame
            .local_alloc
            .keys()
            .copied()
            .collect();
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

    pub(crate) fn assert_path_constraints(&self, solver: &z3::Solver) {
        for cond in &self.path_state.constraints.assertions {
            solver.assert(cond);
        }
    }

    pub(crate) fn path_implies(&self, condition: &Bool) -> bool {
        self.path_implies_with(condition, crate::solver::check)
    }

    pub(crate) fn path_implies_with(
        &self,
        condition: &Bool,
        check: impl FnOnce(&Solver) -> SatResult,
    ) -> bool {
        if condition.simplify().as_bool() == Some(true) {
            return true;
        }
        let solver = Solver::new();
        for assertion in &self.path_state.constraints.assertions {
            solver.assert(assertion);
        }
        solver.assert(&condition.not());
        check(&solver) == SatResult::Unsat
    }

    /// Assert a single symbolic value's known invariant constraints.
    fn assert_value_constraints(&self, solver: &z3::Solver, value: &VmValue<'tcx>) {
        if value.facts.non_null {
            solver.assert(&value.z3_term.eq(&self.int(0)).not());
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
                let expected = Int::add(&[&alloc.base, &prov.offset]);
                solver.assert(&value.z3_term.eq(&expected));
            }
        }
        if matches!(
            value.ty.kind(),
            rustc_middle::ty::TyKind::Uint(_)
                | rustc_middle::ty::TyKind::Bool
                | rustc_middle::ty::TyKind::Char
        ) {
            if !integer::boost_known_nonnegative(&value.z3_term) {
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

fn assert_address(solver: &Solver, alloc: &Allocation<'_>, zero: &Int, align: Option<u64>) {
    if !alloc.is_raw_storage() {
        solver.assert(&alloc.base.eq(zero).not());
    }
    if align != Some(1) {
        solver.assert(&alloc.base.rem(&alloc.align).eq(zero));
    }
}
