//! Checkers for `InBound` and `NonOverlap`.
//!
//! Bounds are discharged from `has_checked_bounds` facts, layout field-offset
//! invariants, or an SMT coverage check over allocation base/size.
//! `NonOverlap` uses provenance-distinctness and range-overlap reasoning.

#[cfg(not(rapx_ty_kind_ref))]
use crate::compat::TyKindRef as _;
use crate::contract::type_invariants::{HeldReference, held_references, must_not_overlap};
use crate::contract::{
    BinOp, ContractExpr, ContractKind, PlaceBase, Property, PropertyArg, PropertyKind, RelOp,
};
use crate::def_ids::type_ids;
use crate::proof::alias::references_overlap;
use crate::proof::result::{CheckResult, UnknownReason};
use crate::util::{def_use::PlaceKey, mir_utils};
use crate::vm::query_context::QueryContext;
use crate::vm::state::{OffsetKind, VmExecutor, VmValue};
use rustc_middle::{
    mir::{Local, Operand, Rvalue, StatementKind},
    ty::{Ty, TyKind},
};
use z3::{
    SatResult, Solver,
    ast::{Ast, Bool, Int},
};

use super::{PropertyChecker, util::variant_conditions};

impl PropertyChecker {
    pub(super) fn check_slice_offset<'tcx>(
        &self,
        vm_state: &VmExecutor<'tcx>,
        _query: &QueryContext<'tcx>,
        property: &Property<'tcx>,
    ) -> CheckResult {
        let locals: Option<Vec<Local>> = property
            .args()
            .iter()
            .map(|arg| {
                let Some(ContractExpr::Place(place)) = arg.expr() else {
                    return None;
                };
                place.projections.is_empty().then(|| place.base.to_local())
            })
            .collect();
        let Some(locals) = locals else {
            return CheckResult::Unknown(UnknownReason::Unimplemented);
        };
        let [dest, base_local, index_local] = locals.as_slice() else {
            return CheckResult::Unknown(UnknownReason::Unimplemented);
        };
        let (Some(actual), Some(base), Some(index)) = (
            vm_state.local_value(*dest),
            vm_state.local_value(*base_local),
            vm_state.local_value(*index_local),
        ) else {
            return CheckResult::Unknown(UnknownReason::Unimplemented);
        };
        let exact_start = vm_state.slice_index_start(index, *index_local).is_some();
        let mut state = vm_state.clone();
        if !state.apply_slice_offset(*dest, base, index, *index_local) {
            return CheckResult::Unknown(UnknownReason::Unimplemented);
        }
        let Some(expected) = state.local_value(*dest) else {
            return CheckResult::Unknown(UnknownReason::Unimplemented);
        };
        match (actual.provenance_alloc_id(), expected.provenance_alloc_id()) {
            (Some(left), Some(right)) if left != right => {
                return CheckResult::Unknown(UnknownReason::Unimplemented);
            }
            (Some(_), Some(_)) => {}
            _ => return CheckResult::Unknown(UnknownReason::Unimplemented),
        }
        if !exact_start {
            return CheckResult::Unknown(UnknownReason::Unimplemented);
        }
        let solver = Solver::new();
        state.assert_all(&solver);
        let address_wrong = actual.z3_term.eq(&expected.z3_term).not();
        let output_is_slice = mir_utils::pointee_ty(actual.ty)
            .is_some_and(|ty| matches!(ty.kind(), TyKind::Slice(_) | TyKind::Str));
        let wrong = if output_is_slice {
            let (Some(actual_len), Some(expected_len)) = (
                actual.slice_metadata_len(),
                vm_state.slice_index_output_len(base, index, *index_local),
            ) else {
                return CheckResult::Unknown(UnknownReason::Unimplemented);
            };
            Bool::or(&[&address_wrong, &actual_len.eq(&expected_len).not()])
        } else {
            address_wrong
        };
        solver.push();
        solver.assert(&wrong);
        match crate::solver::check(&solver) {
            SatResult::Unsat => CheckResult::ProvedBySmt,
            SatResult::Sat
                if actual.z3_term == base.z3_term
                    && matches!(
                        index.ty.kind(),
                        TyKind::Uint(rustc_middle::ty::UintTy::Usize)
                    ) =>
            {
                CheckResult::Failed
            }
            SatResult::Sat if output_is_slice => {
                // A possible mismatch may come from an opaque value. Report
                // failure only if no matching result exists on this path.
                solver.pop(1).expect("solver scope was pushed");
                solver.assert(&wrong.not());
                match crate::solver::check(&solver) {
                    SatResult::Unsat => CheckResult::Failed,
                    SatResult::Sat => CheckResult::Unknown(UnknownReason::Unimplemented),
                    SatResult::Unknown => CheckResult::Unknown(UnknownReason::from_solver(&solver)),
                }
            }
            SatResult::Sat => CheckResult::Unknown(UnknownReason::Unimplemented),
            SatResult::Unknown => CheckResult::Unknown(UnknownReason::from_solver(&solver)),
        }
    }

    pub(super) fn check_index_contract<'tcx>(
        &self,
        state: &VmExecutor<'tcx>,
        query: &QueryContext<'tcx>,
        property: &Property<'tcx>,
    ) -> CheckResult {
        let Some(condition) = state.index_contract_condition(property, Some(query)) else {
            return CheckResult::Unknown(UnknownReason::Unimplemented);
        };
        let solver = Solver::new();
        state.assert_path_constraints(&solver);
        if property.kind() == Some(PropertyKind::NonOverlapPrefix) {
            state.assert_symbolic_index_disjointness(&solver);
        } else {
            state.assert_symbolic_index_bounds(&solver);
        }
        crate::proof::query::check_negated(&solver, &condition.not())
    }

    pub(super) fn check_in_bound<'tcx>(
        &self,
        vm_state: &VmExecutor<'tcx>,
        query: &QueryContext<'tcx>,
        property: &Property<'tcx>,
    ) -> CheckResult {
        let solver = Solver::new();
        if let Some(bound) = property.index_array_bound() {
            return self.check_index_contract(vm_state, query, &bound);
        }
        if property.for_each().is_some() {
            return CheckResult::ProvedByRule;
        }
        vm_state.assert_symbolic_index_bounds(&solver);

        if let Some(ContractExpr::IndexAccess { .. }) =
            property.args().first().and_then(PropertyArg::expr)
        {
            vm_state.assert_all(&solver);
            return self.check_in_bound_slice(vm_state, &solver, query, property);
        }

        if self.zst_guard(vm_state, query, property) {
            return CheckResult::ProvedByRule;
        }

        let Some(value) = self.target_value(vm_state, query, property) else {
            return CheckResult::Unknown(UnknownReason::Unimplemented);
        };
        if let Some(PropertyArg::Ty(ty)) = property.args().get(1)
            && matches!(
                ty.kind(),
                TyKind::Alias(..) | TyKind::Slice(..) | TyKind::Str
            )
        {
            let concrete_ty = if matches!(ty.kind(), TyKind::Alias(..)) {
                mir_utils::pointee_ty(value.ty).unwrap_or(*ty)
            } else {
                *ty
            };
            if let Some(alloc_id) = value.provenance_alloc_id()
                && vm_state.has_bounded_object_span(alloc_id, &value, concrete_ty)
            {
                return CheckResult::ProvedByRule;
            }
            // A concrete `[E]` is measured by its own length below, as for any
            // other slice access. A projection or `str` has no such length
            // there, so its postcondition is only proved by a bounded span.
            if property.contract_kind() == ContractKind::Postcond
                && !matches!(concrete_ty.kind(), TyKind::Slice(_))
            {
                return CheckResult::Unknown(UnknownReason::Unimplemented);
            }
        }
        // A slice access covers its whole length, not one element.
        let slice_len = vm_state.unsized_slice_len(&value, property.try_type_arg_at(1));
        // `in_bounds` records "points at a valid element" (established by a
        // single-element deref/contract), so it only discharges a single-element
        // InBound.  A `count > 1` check still needs the byte-range proof below.
        if value.facts.in_bounds && slice_len.is_none() {
            let count_one = property
                .args()
                .get(2)
                .and_then(|a| self.resolve_arg_term(vm_state, query, a))
                .is_none_or(|c| c.simplify().as_u64() == Some(1));
            if count_one {
                return CheckResult::ProvedByRule;
            }
        }
        // `byte_add(offset_of!(Container, field))` always keeps the pointer
        // within the container allocation, because the byte offset of a field
        // never exceeds `size_of::<Container>()`.  This covers patterns such
        // as `Option::as_slice`.
        if self.count_is_offset_of(vm_state, query, property, &value) {
            return CheckResult::ProvedByRule;
        }
        if self.count_is_zero(vm_state, query, property, 2) {
            return CheckResult::ProvedByRule;
        }
        let access = self.access_bytes(vm_state, property, 1, 2, query, &value);
        let Some(alloc_id) = value.provenance_alloc_id() else {
            return CheckResult::Unknown(UnknownReason::Unimplemented);
        };
        let base = vm_state.allocation_base(alloc_id).clone();
        let size = vm_state.allocation_size(alloc_id).clone();

        let pointer_sub =
            query.callee.and_then(|callee| {
                crate::analysis::dataflow::pointer_offset::pointer_offset_direction(
                    vm_state.tcx,
                    callee,
                )
            }) == Some(crate::analysis::dataflow::pointer_offset::PointerOffsetDirection::Backward);
        let alloc = vm_state.alloc(alloc_id);
        // Element-level bounds fast-path: when the allocation materializes a
        // slice length and the pointer was derived by element-strided arithmetic
        // (its `element_offset` is tracked), check `k + count <= len` linearly.
        // This avoids the non-linear `(k + count)·S <= len·S` byte form for a
        // generic element size `S`, which Z3's NIA solver cannot decide.
        // `sub` walks *backwards* (`[value - access, value)`), so this forward
        // form would mis-classify `end.sub(n)` as out of bounds; the `sub`-aware
        // byte-range proof below handles that direction.
        // A `[E]` access is counted in `E` elements: its count is scaled by
        // its length below.
        let matching_element_ty = property
            .args()
            .get(1)
            .and_then(|arg| match arg {
                PropertyArg::Ty(ty) => Some(vm_state.instantiate_callsite_ty(query, *ty)),
                _ => None,
            })
            .map(|ty| match ty.kind_ref() {
                TyKind::Slice(elem) => *elem,
                _ => ty,
            })
            .is_none_or(|ty| Some(ty) == alloc.element_ty.as_ty());
        if !pointer_sub
            && matching_element_ty
            && let (Some(len), Some(k)) = (
                alloc.slice_len().cloned(),
                value
                    .provenance
                    .as_ref()
                    .and_then(|p| match &p.offset_kind {
                        Some(OffsetKind::Element { index, .. }) => Some(index.clone()),
                        _ => None,
                    }),
            )
        {
            let count_term = property
                .args()
                .get(2)
                .and_then(|a| self.resolve_arg_term(vm_state, query, a))
                .unwrap_or_else(|| vm_state.int(1));
            let count_term = match &slice_len {
                Some(len) => Int::mul(&[&count_term, len]),
                None => count_term,
            };
            let covered = Int::add(&[&k, &count_term]);
            solver.push();
            solver.assert(&z3::ast::Bool::or(&[
                &covered.gt(&len),
                &k.lt(&vm_state.int(0)),
            ]));
            // A zero-sized element covers no bytes, like `zst_guard`. Its
            // index can exceed `isize::MAX` and look negative here.
            if let Some(size) = vm_state.generic_elem_size(alloc_id) {
                solver.assert(&size.gt(&vm_state.int(0)));
            }
            vm_state.assert_query_constraints(&solver);
            let r = match crate::solver::check(&solver) {
                SatResult::Unsat => CheckResult::ProvedBySmt,
                SatResult::Sat => CheckResult::Failed,
                _ => CheckResult::Unknown(UnknownReason::from_solver(&solver)),
            };
            solver.pop(1).expect("solver scope was pushed");
            return r;
        }

        let alloc_elem_is_generic = vm_state
            .alloc(alloc_id)
            .element_ty
            .as_ty()
            .is_some_and(|ty| matches!(ty.kind(), TyKind::Param(_)));
        let fallback_for_generic =
            alloc_elem_is_generic && !size.as_u64().is_some() && !access.as_u64().is_some();

        solver.push();
        // A field-offset pointer (`byte_add(offset_of!())`) is valid within the
        // *field* it addresses: the accessed range must fit in the field's own
        // size.  "The field lies inside its container" is a layout invariant
        // that needs no proof here, so skip the container-coverage check below
        // (whose container layout may be unknown, e.g. `Option<T>`).
        if value
            .provenance
            .as_ref()
            .is_some_and(|prov| matches!(prov.offset_kind, Some(OffsetKind::Field)))
        {
            let field_size = mir_utils::pointee_ty(value.ty)
                .map(|ty| vm_state.size_sym_read(ty))
                .unwrap_or_else(|| vm_state.int(1));
            solver.assert(&access.le(&field_size).not());
            vm_state.assert_query_constraints(&solver);
            let r = match crate::solver::check(&solver) {
                SatResult::Unsat => CheckResult::ProvedBySmt,
                SatResult::Sat => CheckResult::Failed,
                _ => CheckResult::Unknown(UnknownReason::from_solver(&solver)),
            };
            solver.pop(1).expect("solver scope was pushed");
            return r;
        }

        // The legacy unbounded sentinel is not a real allocation size. Do
        // not use it either as a proof or as the bound in the SMT query.
        if alloc.has_unbounded_size() {
            let start = if pointer_sub {
                Int::sub(&[&value.z3_term, &access])
            } else {
                value.z3_term.clone()
            };
            return if vm_state.has_bounded_range(alloc_id, &start, &access) {
                CheckResult::ProvedBySmt
            } else {
                CheckResult::Unknown(UnknownReason::Unimplemented)
            };
        }

        let bound = Int::add(&[&base, &size]);
        // `sub` walks *backwards*: the accessed range is `[value - access, value)`,
        // so the lower bound is `value - access >= base` and the upper bound is
        // `value <= base + size`.  `add` (and everything else) walks forwards.
        let (above_negated, below_negated) = if pointer_sub {
            let walked = Int::sub(&[&value.z3_term, &access]);
            (value.z3_term.gt(&bound), walked.lt(&base))
        } else {
            let covered = Int::add(&[&value.z3_term, &access]);
            (covered.gt(&bound), value.z3_term.lt(&base))
        };
        let negated = z3::ast::Bool::or(&[&above_negated, &below_negated]);

        // Generic element size: discharge by a case split on `S = 0` (ZST) vs
        // `S ≥ 1` (non-ZST) rather than a single nonlinear query.
        if let Some(s) = vm_state.generic_elem_size(alloc_id) {
            solver.pop(1).expect("solver scope was pushed");
            let on_sat = if fallback_for_generic {
                CheckResult::Unknown(UnknownReason::Unimplemented)
            } else {
                CheckResult::Failed
            };
            return Self::smt_check_size_split(vm_state, &s, &negated, on_sat);
        }

        solver.assert(&negated);
        vm_state.assert_query_constraints(&solver);
        let sat_result = crate::solver::check(&solver);
        let r = match sat_result {
            SatResult::Unsat => CheckResult::ProvedBySmt,
            SatResult::Sat if fallback_for_generic => {
                CheckResult::Unknown(UnknownReason::Unimplemented)
            }
            SatResult::Sat => CheckResult::Failed,
            _ => CheckResult::Unknown(UnknownReason::from_solver(&solver)),
        };
        solver.pop(1).expect("solver scope was pushed");
        r
    }

    pub(super) fn count_is_offset_of<'tcx>(
        &self,
        vm_state: &VmExecutor<'tcx>,
        query: &QueryContext<'tcx>,
        property: &Property<'tcx>,
        value: &VmValue<'tcx>,
    ) -> bool {
        let Some(count_arg) = property.args().get(2) else {
            return false;
        };
        let Some(ContractExpr::Place(cp)) = count_arg.expr() else {
            return false;
        };
        let PlaceBase::Arg(n) = cp.base else {
            return false;
        };
        let Some(operand) = query.args.get(n) else {
            return false;
        };
        let Operand::Constant(c) = operand else {
            return false;
        };
        let Some(container) = mir_utils::offset_of_container(vm_state.tcx, &c.const_) else {
            return false;
        };
        // The pointer must be the base of its allocation (offset 0), otherwise
        // adding the field offset could overflow the container end.
        let at_base = value
            .provenance
            .as_ref()
            .is_some_and(|p| p.offset.as_u64() == Some(0));
        if !at_base {
            return false;
        }
        // The allocation must be the same container the offset was computed on.
        mir_utils::pointee_ty(value.ty).is_some_and(|pointee| pointee == container)
    }

    pub(super) fn resolve_index_access_args(
        property: &Property<'_>,
    ) -> (Option<usize>, Option<usize>) {
        if let Some(ContractExpr::IndexAccess { slice, index }) =
            property.args().first().and_then(PropertyArg::expr)
        {
            let slice_idx = Self::extract_place_arg_index(slice);
            let index_idx = Self::extract_place_arg_index(index);
            (slice_idx, index_idx)
        } else {
            (Some(0), Some(1))
        }
    }

    pub(super) fn extract_place_arg_index(expr: &ContractExpr<'_>) -> Option<usize> {
        match expr {
            ContractExpr::Place(cp) => match cp.base {
                PlaceBase::Arg(n) => Some(n),
                _ => None,
            },
            _ => None,
        }
    }

    pub(super) fn check_in_bound_slice<'tcx>(
        &self,
        vm_state: &VmExecutor<'tcx>,
        solver: &Solver,
        query: &QueryContext<'tcx>,
        property: &Property<'tcx>,
    ) -> CheckResult {
        let (slice_arg_idx, index_arg_idx) = Self::resolve_index_access_args(property);

        let slice_val = match slice_arg_idx.and_then(|idx| query.args.get(idx)) {
            Some(op) => vm_state.value_of_operand(op),
            None => return CheckResult::Unknown(UnknownReason::Unimplemented),
        };
        if let Some(index_op) = index_arg_idx.and_then(|idx| query.args.get(idx)) {
            let index_val = vm_state.value_of_operand(index_op);
            if let Some(bound) = vm_state.snapshot_index_bound(&slice_val, &index_val) {
                return crate::proof::query::check_negated(solver, &bound.not());
            }
            if vm_state.has_matching_index_access_fact(&slice_val, &index_val) {
                return CheckResult::ProvedByRule;
            }
        }
        let (index_val, range_start, is_range, inclusive) = match index_arg_idx
            .and_then(|idx| query.args.get(idx))
        {
            Some(op) => {
                if let Some(end_val) = self.extract_range_end(vm_state, op) {
                    let index = vm_state.value_of_operand(op);
                    let (needs_start, inclusive) = match index.ty.kind() {
                        TyKind::Adt(def, _) => {
                            let kind = mir_utils::range_kind(vm_state.tcx, def.did());
                            (
                                matches!(
                                    kind,
                                    mir_utils::RangeKind::Range
                                        | mir_utils::RangeKind::RangeInclusive
                                ) || type_ids::is_index_range(def.did()),
                                matches!(kind, mir_utils::RangeKind::RangeInclusive),
                            )
                        }
                        _ => return CheckResult::Unknown(UnknownReason::Unimplemented),
                    };
                    let start = if needs_start {
                        // An exhausted RangeInclusive starts at its exclusive end.
                        // Use the same offset as the slice pointer and length model.
                        let start = op
                            .place()
                            .and_then(|place| place.as_local())
                            .and_then(|local| vm_state.slice_index_start(&index, local))
                            .or_else(|| {
                                self.extract_range_field(vm_state, op, 0).map(|v| v.z3_term)
                            });
                        match start {
                            Some(start) => Some(start),
                            None => return CheckResult::Unknown(UnknownReason::Unimplemented),
                        }
                    } else {
                        None
                    };
                    (end_val, start, true, inclusive)
                } else {
                    let value = vm_state.value_of_operand(op);
                    match value.ty.kind() {
                        TyKind::Uint(rustc_middle::ty::UintTy::Usize) => {
                            (value, None, false, false)
                        }
                        TyKind::Adt(def, _) => {
                            let did = def.did();
                            let kind = mir_utils::range_kind(vm_state.tcx, did);
                            if matches!(kind, mir_utils::RangeKind::RangeFrom)
                                || crate::def_ids::lang_api::matches(
                                    vm_state.tcx,
                                    did,
                                    crate::def_ids::lang_api::LangItem::RangeToInclusive,
                                )
                            {
                                let Some(field) = self.extract_range_field(vm_state, op, 0) else {
                                    return CheckResult::Unknown(UnknownReason::Unimplemented);
                                };
                                let inclusive = !matches!(kind, mir_utils::RangeKind::RangeFrom);
                                (field, None, true, inclusive)
                            } else if crate::def_ids::lang_api::matches(
                                vm_state.tcx,
                                did,
                                crate::def_ids::lang_api::LangItem::RangeFull,
                            ) {
                                (
                                    VmValue::new(vm_state.int(0), vm_state.tcx.types.usize),
                                    None,
                                    true,
                                    false,
                                )
                            } else {
                                return CheckResult::Unknown(UnknownReason::Unimplemented);
                            }
                        }
                        _ => return CheckResult::Unknown(UnknownReason::Unimplemented),
                    }
                }
            }
            None => return CheckResult::Unknown(UnknownReason::Unimplemented),
        };

        let data_alloc_id = slice_val.provenance_alloc_id();
        let Some(data_alloc_id) = data_alloc_id else {
            return CheckResult::Unknown(UnknownReason::Unimplemented);
        };

        let len = vm_state.len_from_value(&slice_val).unwrap_or_else(|| {
            let size = vm_state.allocation_size(data_alloc_id).clone();
            let elem_sz = vm_state
                .alloc(data_alloc_id)
                .element_ty
                .as_ty()
                .map(|ty| vm_state.size_sym_read(ty))
                .unwrap_or_else(|| vm_state.int(1));
            size.div(&elem_sz)
        });

        solver.push();
        // As in `into_slice_range`, an inclusive end `end` is the exclusive end `end + 1`.
        let end = if is_range && inclusive {
            index_val.z3_term.clone() + &vm_state.int(1)
        } else {
            index_val.z3_term.clone()
        };
        let valid = if let Some(start) = range_start {
            Bool::and(&[&start.le(&end), &end.le(&len)])
        } else if is_range {
            end.le(&len)
        } else {
            index_val.z3_term.lt(&len)
        };
        solver.assert(&valid.not());
        let r = match crate::solver::check(solver) {
            SatResult::Unsat => CheckResult::ProvedBySmt,
            SatResult::Sat => CheckResult::Failed,
            _ => CheckResult::Unknown(UnknownReason::from_solver(&solver)),
        };
        solver.pop(1).expect("solver scope was pushed");
        r
    }

    pub(super) fn extract_range_end<'tcx>(
        &self,
        vm_state: &VmExecutor<'tcx>,
        op: &Operand<'tcx>,
    ) -> Option<VmValue<'tcx>> {
        let place = match op {
            Operand::Copy(p) | Operand::Move(p) => p,
            _ => return None,
        };
        if !place.projection.is_empty() {
            return None;
        }
        let range_local = place.local;
        let ty = vm_state.frame_body().local_decls[range_local].ty;
        let adt_def = match ty.kind_ref() {
            TyKind::Adt(adt_def, _) => *adt_def,
            _ => return None,
        };
        // The `end` field index depends on the range kind: `Range`/`RangeInclusive`
        // store `(start, end)` (end at field 1), while `RangeTo` stores just `end`
        // (field 0). `RangeFrom`/`RangeFull`/`RangeToInclusive` have no usable end
        // field here and fall back to the single-index path.
        let end_idx = match mir_utils::range_kind(vm_state.tcx, adt_def.did()) {
            mir_utils::RangeKind::RangeTo => Some(rustc_abi::FieldIdx::from_usize(0)),
            mir_utils::RangeKind::Range | mir_utils::RangeKind::RangeInclusive => {
                Some(rustc_abi::FieldIdx::from_usize(1))
            }
            mir_utils::RangeKind::Other => {
                // `core::ops::IndexRange` is a private `{ start, end }` struct
                // (no lang item); its `end` lives at field 1 like `Range`.
                if type_ids::is_index_range(adt_def.did()) {
                    Some(rustc_abi::FieldIdx::from_usize(1))
                } else {
                    None
                }
            }
            _ => None,
        };
        self.extract_range_field(vm_state, op, end_idx?.as_usize())
    }

    fn extract_range_field<'tcx>(
        &self,
        vm_state: &VmExecutor<'tcx>,
        op: &Operand<'tcx>,
        field_idx: usize,
    ) -> Option<VmValue<'tcx>> {
        let place = match op {
            Operand::Copy(p) | Operand::Move(p) if p.projection.is_empty() => p,
            _ => return None,
        };
        let range_local = place.local;
        if let Some(value) = vm_state.field_value(range_local, &[field_idx]) {
            return Some(value.clone());
        }
        for block in vm_state.frame_body().basic_blocks.iter() {
            for stmt in &block.statements {
                if let StatementKind::Assign(assign) = &stmt.kind {
                    let (dest, rvalue) = &**assign;
                    if dest.local == range_local
                        && dest.projection.is_empty()
                        && let Rvalue::Aggregate(_kind, operands) = rvalue
                        && let Some(field_op) =
                            operands.get(rustc_abi::FieldIdx::from_usize(field_idx))
                    {
                        return Some(self.trace_value(vm_state, field_op));
                    }
                }
            }
        }
        None
    }

    pub(super) fn check_non_overlap<'tcx>(
        &self,
        vm_state: &VmExecutor<'tcx>,
        query: &QueryContext<'tcx>,
        property: &Property<'tcx>,
    ) -> CheckResult {
        if property.args().len() == 1 {
            return self.check_pairwise_non_overlap(vm_state, query, property);
        }
        let resolve_pointer = |arg: &PropertyArg<'tcx>| {
            vm_state.callsite_contract_operand_value(&query.args, arg.expr()?)
        };
        let [left, right, ..] = property.args() else {
            return CheckResult::Unknown(UnknownReason::Unimplemented);
        };
        let (Some(v1), Some(v2)) = (resolve_pointer(left), resolve_pointer(right)) else {
            return CheckResult::Unknown(UnknownReason::Unimplemented);
        };
        // The provenance shortcut requires two known root allocations.
        // Distinct views of one allocation can still overlap.
        if let (Some(a), Some(b)) = (v1.provenance_alloc_id(), v2.provenance_alloc_id())
            && vm_state.root_alloc(a) != vm_state.root_alloc(b)
        {
            return CheckResult::ProvedByRule;
        }

        let Some(overlap) = vm_state.pointer_ranges_overlap(property, Some(query), &v1, &v2) else {
            return CheckResult::Unknown(UnknownReason::Unimplemented);
        };
        if overlap.simplify().as_bool() == Some(false) {
            return CheckResult::ProvedByRule;
        }
        let solver = Solver::new();
        vm_state.assert_overlap_query(&solver);
        for pointer in [left, right] {
            if let Some(ContractExpr::Place(place)) = pointer.expr() {
                for present in variant_conditions(vm_state, query, place) {
                    solver.assert(&present);
                }
            }
        }
        solver.assert(&overlap);
        match crate::solver::check(&solver) {
            SatResult::Unsat => CheckResult::ProvedBySmt,
            SatResult::Sat => CheckResult::Failed,
            _ => CheckResult::Unknown(UnknownReason::from_solver(&solver)),
        }
    }

    /// `NonOverlap` with one argument: an array of indices, or a tuple or an
    /// array of references.
    fn check_pairwise_non_overlap<'tcx>(
        &self,
        vm_state: &VmExecutor<'tcx>,
        query: &QueryContext<'tcx>,
        property: &Property<'tcx>,
    ) -> CheckResult {
        let Some(place) = property
            .target_place()
            .filter(|place| place.projections.is_empty())
        else {
            return CheckResult::Unknown(UnknownReason::Unimplemented);
        };
        let local = match place.base {
            PlaceBase::Arg(index) => query
                .args
                .get(index)
                .and_then(Operand::place)
                .map(|p| p.local),
            PlaceBase::Local(_) | PlaceBase::Return => Some(place.base.to_local()),
        };
        let Some(local) = local else {
            return CheckResult::Unknown(UnknownReason::Unimplemented);
        };
        let ty = vm_state.frame_body().local_decls[local].ty;
        let references = held_references(vm_state.tcx, ty, place.base);
        let overlaps = if !references.is_empty() {
            reference_pair_overlaps(vm_state, query, references)
        } else if let TyKind::Array(_, len) = ty.kind_ref()
            && mir_utils::eval_array_len(vm_state.tcx, len).is_none()
        {
            // Fewer than two elements do not overlap.
            if vm_state.path_implies(&vm_state.const_len_term(len).lt(&vm_state.int(2))) {
                return CheckResult::ProvedByRule;
            }
            let Some(disjoint) = property.index_array_non_overlap() else {
                return CheckResult::Unknown(UnknownReason::UnsupportedProperty);
            };
            // The symbolic array model can establish disjointness. A model
            // with overlap still needs a concrete replay to confirm it.
            return match self.check_index_contract(vm_state, query, &disjoint) {
                CheckResult::Failed => CheckResult::Unknown(UnknownReason::UnsupportedProperty),
                result => result,
            };
        } else {
            vm_state.index_pair_overlaps(local)
        };
        let Some(overlaps) = overlaps else {
            return CheckResult::Unknown(UnknownReason::Unimplemented);
        };
        if overlaps.is_empty() {
            return CheckResult::ProvedByRule;
        }
        let solver = Solver::new();
        vm_state.assert_overlap_query(&solver);
        solver.assert(&Bool::or(&overlaps.iter().collect::<Vec<_>>()));
        match crate::solver::check(&solver) {
            SatResult::Unsat => CheckResult::ProvedBySmt,
            SatResult::Sat => CheckResult::Failed,
            SatResult::Unknown => CheckResult::Unknown(UnknownReason::from_solver(&solver)),
        }
    }

    pub(super) fn all_predicates_are_slice_size_invariant<'tcx>(
        &self,
        vm_state: &VmExecutor<'tcx>,
        query: &QueryContext<'tcx>,
        predicates: &[crate::contract::NumericPredicate<'tcx>],
    ) -> bool {
        !predicates.is_empty()
            && predicates
                .iter()
                .all(|p| self.predicate_is_slice_size_invariant(vm_state, query, p))
    }

    pub(super) fn predicate_is_slice_size_invariant<'tcx>(
        &self,
        vm_state: &VmExecutor<'tcx>,
        query: &QueryContext<'tcx>,
        pred: &crate::contract::NumericPredicate<'tcx>,
    ) -> bool {
        if !matches!(pred.op, RelOp::Le | RelOp::Lt) {
            return false;
        }
        let ContractExpr::Const(bound) = &pred.rhs else {
            return false;
        };
        if *bound < i64::MAX as u128 {
            return false;
        }
        let ContractExpr::Binary {
            op: BinOp::Mul,
            lhs,
            rhs,
        } = &pred.lhs
        else {
            return false;
        };
        let (size_ty, count_expr) = match (lhs.as_ref(), rhs.as_ref()) {
            (ContractExpr::SizeOf(ty), count) => (*ty, count),
            (count, ContractExpr::SizeOf(ty)) => (*ty, count),
            _ => return false,
        };
        // The size invariant of `[T]` names the slice's own length. Like a
        // count passed with a pointer, a slice that points into an allocation
        // of known size fits in it, and no allocation is larger than
        // `isize::MAX` bytes. Its range is checked where the slice is made,
        // as at `from_raw_parts`.
        if let ContractExpr::Len(slice, _) = count_expr {
            return vm_state
                .eval_contract_expr_to_value(Some(query), slice)
                .and_then(|value| value.provenance_alloc_id())
                .is_some_and(|id| !vm_state.alloc(vm_state.root_alloc(id)).has_unbounded_size());
        }
        let resolved_ty = vm_state.instantiate_callsite_ty(query, size_ty);
        self.count_derives_from_slice_param(vm_state, query, count_expr, resolved_ty)
    }

    pub(super) fn count_derives_from_slice_param<'tcx>(
        &self,
        vm_state: &VmExecutor<'tcx>,
        query: &QueryContext<'tcx>,
        count_expr: &ContractExpr<'tcx>,
        elem_ty: Ty<'tcx>,
    ) -> bool {
        let ContractExpr::Place(cp) = count_expr else {
            return false;
        };
        if !cp.projections.is_empty() {
            return false;
        }
        // A bound contract names the argument directly; an unbound one names
        // the callee's parameter local.
        let arg_idx = match cp.base {
            PlaceBase::Arg(index) => index,
            _ => {
                let Some(local) = cp.local_base() else {
                    return false;
                };
                if local == 0 {
                    return false;
                }
                let Some(callee) = query.callee else {
                    return false;
                };
                let Some(arg_idx) =
                    mir_utils::callee_param_index_for_local(vm_state.tcx, callee, local)
                else {
                    return false;
                };
                arg_idx
            }
        };
        if matches!(query.args.get(arg_idx), Some(Operand::Constant(_))) {
            return false;
        }
        let body = vm_state.frame_body();
        let has_slice_param = (1..=body.arg_count).any(|i| {
            let param_ty = body.local_decls[Local::from_usize(i)].ty;
            self.is_slice_ref_with_elem(param_ty, elem_ty, vm_state, query)
        });
        if has_slice_param {
            return true;
        }
        if let Some(op) = query.args.first() {
            let target_val = vm_state.value_of_operand(op);
            if target_val.provenance.is_some() {
                return true;
            }
        }
        false
    }

    pub(super) fn is_slice_ref_with_elem<'tcx>(
        &self,
        ty: Ty<'tcx>,
        elem_ty: Ty<'tcx>,
        vm_state: &VmExecutor<'tcx>,
        query: &QueryContext<'tcx>,
    ) -> bool {
        let rustc_middle::ty::TyKind::Ref(_, inner, _) = ty.kind() else {
            return false;
        };
        match inner.kind_ref() {
            rustc_middle::ty::TyKind::Slice(slice_elem) => {
                let resolved = vm_state.instantiate_callsite_ty(query, *slice_elem);
                self.same_erased_ty(vm_state, resolved, elem_ty)
            }
            _ => false,
        }
    }

    pub(super) fn same_erased_ty<'tcx>(
        &self,
        vm_state: &VmExecutor<'tcx>,
        a: Ty<'tcx>,
        b: Ty<'tcx>,
    ) -> bool {
        vm_state.size_of_ty(a) > 0
            && vm_state.size_of_ty(b) > 0
            && vm_state.size_of_ty(a) == vm_state.size_of_ty(b)
    }
}

/// For every pair of `references` that must not overlap, the condition that
/// they share a byte. `None` when the VM cannot tell for one pair.
fn reference_pair_overlaps<'tcx>(
    vm_state: &VmExecutor<'tcx>,
    query: &QueryContext<'tcx>,
    references: Vec<HeldReference<'tcx>>,
) -> Option<Vec<Bool>> {
    let root = |value: &Option<VmValue<'tcx>>| {
        let id = value.as_ref()?.provenance_alloc_id()?;
        Some(vm_state.root_alloc(id))
    };
    // The references that this path can return. One with a known address is
    // compared under the condition that its variant is present.
    let held: Vec<_> = references
        .into_iter()
        .filter_map(|reference| {
            let present = variant_conditions(vm_state, query, &reference.0);
            let value = vm_state.callsite_contract_place_value(&query.args, &reference.0);
            let is_absent = root(&value).is_none()
                && present
                    .iter()
                    .any(|condition| vm_state.path_implies(&condition.not()));
            (!is_absent).then_some((reference, value, present))
        })
        .collect();
    let mut overlaps = Vec::new();
    for (i, (left, left_value, left_present)) in held.iter().enumerate() {
        for (right, right_value, right_present) in &held[i + 1..] {
            if !must_not_overlap(left, right) {
                continue;
            }
            let overlap = match (root(left_value), root(right_value)) {
                // References into different allocations do not overlap.
                (Some(a), Some(b)) if a != b => continue,
                (Some(_), Some(_)) => left_value.as_ref().zip(right_value.as_ref()).and_then(
                    |(left_value, right_value)| {
                        references_overlap(vm_state, (left_value, left.1), (right_value, right.1))
                    },
                ),
                _ => None,
            };
            if let Some(overlap) = overlap {
                let conditions = left_present.iter().chain(right_present).chain([&overlap]);
                overlaps.push(Bool::and(&conditions.collect::<Vec<_>>()));
                continue;
            }
            // The borrow checker keeps received references apart, but not one
            // that unsafe code made.
            if ![left, right].into_iter().all(|(place, _)| {
                let key = PlaceKey::from_contract_place(place);
                key.local()
                    .is_some_and(|local| vm_state.is_exclusive_reference(local, &key.fields))
            }) {
                return None;
            }
        }
    }
    Some(overlaps)
}
