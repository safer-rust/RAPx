//! Checkers for `InBound` and `NonOverlap`.
//!
//! Bounds are discharged from `has_checked_bounds` facts, layout field-offset
//! invariants, or an SMT coverage check over allocation base/size.
//! `NonOverlap` uses provenance-distinctness and range-overlap reasoning.

#[cfg(not(rapx_ty_kind_ref))]
use crate::compat::TyKindRef as _;
use crate::contract::MirBase as _;
use crate::contract::type_invariants::{HeldReference, held_references, must_not_overlap};
use crate::contract::{ContractExpr, ContractKind, PlaceBase, Property, PropertyArg, PropertyKind};
use crate::def_ids::type_ids;
use crate::proof::alias::references_overlap;
use crate::proof::result::{CheckResult, UnknownReason};
use crate::util::{def_use::PlaceKey, mir_utils};
use crate::vm::query_context::QueryContext;
use crate::vm::state::{OffsetKind, VmExecutor, VmValue};
use rustc_middle::{
    mir::{Operand, Rvalue, StatementKind},
    ty::TyKind,
};
use safety_tags::formula::MemoryLogic;
use safety_tags::spec::{InBound, InBoundArgs, NonOverlap, NonOverlapArgs, SliceResult};
use z3::{
    SatResult, Solver,
    ast::{Ast, Bool, Int},
};

use super::{
    PropertyChecker,
    util::{MemoryAccess, variant_conditions},
};

/// A mismatch is conclusive if a feasible input admits no matching output.
/// The caller owns the scope for the fixed input constraints.
fn forced_mismatch<'a>(
    solver: &Solver,
    wrong: &Bool,
    inputs: impl Iterator<Item = &'a Int>,
) -> bool {
    solver.push();
    solver.assert(wrong);
    let model = crate::solver::model(solver);
    solver.pop(1).expect("witness scope was pushed");
    let Some(model) = model else { return false };
    for input in inputs {
        let Some(value) = model.eval(input, true).and_then(|v| v.as_u64()) else {
            return false;
        };
        solver.assert(&input.eq(value));
    }
    if crate::solver::check(solver) != SatResult::Sat {
        return false;
    }
    solver.assert(&wrong.not());
    crate::solver::check(solver) == SatResult::Unsat
}

impl PropertyChecker {
    pub(super) fn check_slice_offset<'tcx>(
        &self,
        vm_state: &VmExecutor<'tcx>,
        _query: &QueryContext<'tcx>,
        property: &Property<'tcx>,
    ) -> CheckResult {
        let unknown = || CheckResult::Unknown(UnknownReason::Unimplemented);
        let Some((dest, base_local, index)) = property.slice_offset_operands() else {
            return unknown();
        };
        let dest = dest.to_local();
        let (Some(actual), Some(base), Some((index_local, index))) = (
            vm_state.local_value(dest),
            vm_state.local_value(base_local.to_local()),
            vm_state.slice_offset_index(dest, index),
        ) else {
            return unknown();
        };
        let limit = vm_state.len_from_value(base);
        let Some((start, len)) = vm_state.slice_index_parts(&index, index_local, limit.as_ref())
        else {
            return unknown();
        };
        let Some(shape) = vm_state.slice_result_shape(actual, len.as_ref()) else {
            return unknown();
        };
        let expected_len = match &shape {
            SliceResult::Slice { expected, .. } => Some(*expected),
            SliceResult::Thin => None,
        };
        // Layout resolution may intern a symbolic stride. Never apply the
        // postcondition to the state whose return value we are checking.
        let mut state = vm_state.clone();
        let stride = state.pointer_stride_term(dest, base, None);
        let Some(condition) = vm_state.slice_offset_condition(actual, base, &start, &stride, shape)
        else {
            return unknown();
        };
        let wrong = condition.not();
        let solver = Solver::new();
        state.assert_all(&solver);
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
            SatResult::Sat if expected_len.is_some() => {
                // Only freeze input coordinates. An opaque result must remain
                // free to match the contract for the very same selection.
                solver.pop(1).expect("solver scope was pushed");
                if let (Some(len), Some(limit)) = (expected_len, limit) {
                    solver.push();
                    solver.assert(&InBound::check_slice_span(
                        vm_state,
                        &start,
                        Some(len),
                        &limit,
                    ));
                    let inputs = [&start, len, &limit, &stride].into_iter();
                    if forced_mismatch(&solver, &wrong, inputs) {
                        return CheckResult::Failed;
                    }
                    solver.pop(1).expect("selection scope was pushed");
                }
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
        // The container's bounds say nothing about the pointees of its elements.
        if property.for_each().is_some() {
            return CheckResult::Unknown(UnknownReason::UnsupportedProperty);
        }
        vm_state.assert_symbolic_index_bounds(&solver);

        if matches!(
            InBoundArgs::from_property(property),
            Some(InBoundArgs::Slice(_))
        ) {
            vm_state.assert_all(&solver);
            return self.check_in_bound_slice(vm_state, &solver, query, property);
        }

        let Some(MemoryAccess {
            ty: required_ty,
            count,
        }) = self.memory_access(vm_state, query, property)
        else {
            return CheckResult::Unknown(UnknownReason::Unimplemented);
        };
        if self.is_zst_type(vm_state, required_ty) {
            return CheckResult::ProvedByRule;
        }

        let Some(value) = self.target_value(vm_state, query, property) else {
            return CheckResult::Unknown(UnknownReason::Unimplemented);
        };
        let pointer_sub =
            query.callee.and_then(|callee| {
                crate::analysis::dataflow::pointer_offset::pointer_offset_direction(
                    vm_state.tcx,
                    callee,
                )
            }) == Some(crate::analysis::dataflow::pointer_offset::PointerOffsetDirection::Backward);
        // `byte_add(offset_of!(Container, field))` always keeps the pointer
        // within the container allocation, because the byte offset of a field
        // never exceeds `size_of::<Container>()`.  This covers patterns such
        // as `Option::as_slice`.  `byte_sub` moves the other way, out of it.
        if !pointer_sub && self.count_is_offset_of(vm_state, query, property, &value) {
            return CheckResult::ProvedByRule;
        }
        let Some(count_term) = count else {
            return CheckResult::Unknown(UnknownReason::Unimplemented);
        };
        if count_term.as_u64() == Some(0) {
            return CheckResult::ProvedByRule;
        }
        let Some(alloc_id) = vm_state.allocation(&value) else {
            return CheckResult::Unknown(UnknownReason::Unimplemented);
        };
        if !pointer_sub && vm_state.has_bounded_access(&value, required_ty, &count_term) {
            return CheckResult::ProvedByRule;
        }
        // Unresolved projections and strings need an explicit object bound.
        let accessed = value.access_ty(required_ty);
        if property.contract_kind() == ContractKind::Postcond
            && required_ty.is_some_and(|ty| matches!(ty.kind(), TyKind::Alias(..) | TyKind::Str))
            && !accessed.is_some_and(|ty| matches!(ty.kind(), TyKind::Slice(_)))
        {
            return CheckResult::Unknown(UnknownReason::Unimplemented);
        }
        let slice_len = vm_state.unsized_slice_len(&value, required_ty);
        let access = vm_state.access_bytes(&value, required_ty, count_term.clone());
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
        let matching_element_ty = accessed
            .map(|ty| match ty.kind_ref() {
                TyKind::Slice(elem) => *elem,
                _ => ty,
            })
            .is_some_and(|ty| Some(ty) == alloc.element_ty.as_ty());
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
            let count_term = match &slice_len {
                Some(len) => Int::mul(&[&count_term, len]),
                None => count_term,
            };
            let valid =
                Self::walk_in_bound(vm_state, &vm_state.int(0), &len, &k, &count_term, false);
            // A zero-sized element covers no bytes, like `zst_guard`. Its
            // index can exceed `isize::MAX` and look negative here.
            if let Some(size) = vm_state.generic_elem_size(alloc_id) {
                solver.assert(&size.gt(&vm_state.int(0)));
            }
            vm_state.assert_query_constraints(&solver);
            return crate::proof::query::check_negated(&solver, &valid.not());
        }

        if let Some(size) = Self::field_size(vm_state, &value) {
            vm_state.assert_query_constraints(&solver);
            // The pointer addresses the start of its field.
            let start = vm_state.int(0);
            let valid = Self::walk_in_bound(vm_state, &start, &size, &start, &access, pointer_sub);
            return crate::proof::query::check_negated(&solver, &valid.not());
        }

        let valid = vm_state.allocation(&value).and_then(|allocation| {
            Some(Self::walk_in_bound(
                vm_state,
                vm_state.base(allocation),
                &vm_state.end(allocation)?,
                vm_state.addr(&value),
                &access,
                pointer_sub,
            ))
        });
        let Some(valid) = valid else {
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
        };

        let negated = valid.not();
        Self::check_byte_range(vm_state, alloc_id, &access, &negated, || {
            vm_state.assert_query_constraints(&solver);
            solver
        })
    }

    /// `InBound` takes the direction of a walk apart from its extent, but the
    /// count of `offset` is signed and can turn the walk around. Walking forward
    /// by `n` is walking backward by `-n`, so both checks describe the same
    /// walk. Together they keep both of its ends in `[base, end]`.
    fn walk_in_bound(
        vm_state: &VmExecutor<'_>,
        base: &Int,
        end: &Int,
        pointer: &Int,
        extent: &Int,
        backward: bool,
    ) -> Bool {
        let reversed = Int::sub(&[&vm_state.int(0), extent]);
        InBound::check_between(vm_state, base, end, pointer, extent, backward)
            & InBound::check_between(vm_state, base, end, pointer, &reversed, !backward)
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

    fn check_in_bound_slice<'tcx>(
        &self,
        vm_state: &VmExecutor<'tcx>,
        solver: &Solver,
        query: &QueryContext<'tcx>,
        property: &Property<'tcx>,
    ) -> CheckResult {
        let Some((PlaceBase::Arg(slice), PlaceBase::Arg(index))) = property.index_access_bases()
        else {
            return CheckResult::Unknown(UnknownReason::Unimplemented);
        };
        let (Some(slice_op), Some(index_op)) = (query.args.get(slice), query.args.get(index))
        else {
            return CheckResult::Unknown(UnknownReason::Unimplemented);
        };
        let slice_val = vm_state.value_of_operand(slice_op);
        let index_val = vm_state.value_of_operand(index_op);
        if let Some(bound) = vm_state.snapshot_index_bound(&slice_val, &index_val) {
            return crate::proof::query::check_negated(solver, &bound.not());
        }
        if vm_state.has_matching_index_access_fact(&slice_val, &index_val) {
            return CheckResult::ProvedByRule;
        }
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

        let selection = if VmExecutor::index_depends_on_len(index_val.ty) {
            index_op
                .place()
                .and_then(|p| p.as_local())
                .and_then(|local| {
                    vm_state.slice_selection_at(index_val.ty, &index_val.z3_term, local, &[], &len)
                })
        } else {
            vm_state.slice_selection_with(index_val.ty, &index_val.z3_term, |i| {
                self.extract_range_field(vm_state, index_op, i)
                    .map(|v| v.z3_term)
            })
        };
        let Some(selection) = selection else {
            return CheckResult::Unknown(UnknownReason::Unimplemented);
        };
        let valid = InBound::check_slice(vm_state, &selection, &len);
        crate::proof::query::check_negated(solver, &valid.not())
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
        let Some(args) = NonOverlapArgs::from_property(property) else {
            return CheckResult::Unknown(UnknownReason::Unimplemented);
        };
        let Some(pair) = args.pointers() else {
            return self.check_pairwise_non_overlap(vm_state, query, property);
        };
        let resolve_pointer = |arg: &PropertyArg<'tcx>| {
            vm_state.callsite_contract_operand_value(&query.args, arg.expr()?)
        };
        let (left, right) = (pair.left, pair.right);
        let (Some(v1), Some(v2)) = (resolve_pointer(left), resolve_pointer(right)) else {
            return CheckResult::Unknown(UnknownReason::Unimplemented);
        };
        // The provenance shortcut requires two known root allocations.
        // Distinct views of one allocation can still overlap.
        if NonOverlap::check_distinct_roots(
            v1.provenance_alloc_id().map(|id| vm_state.root_alloc(id)),
            v2.provenance_alloc_id().map(|id| vm_state.root_alloc(id)),
        ) {
            return CheckResult::ProvedByRule;
        }

        let Some(overlap) = vm_state.pointer_ranges_overlap(pair, Some(query), &v1, &v2) else {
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
        crate::proof::query::check_violation(&solver, || CheckResult::Failed)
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
        crate::proof::query::check_violation(&solver, || CheckResult::Failed)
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
