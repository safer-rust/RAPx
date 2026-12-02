use rustc_middle::{mir::Local, ty::Ty};
use z3::ast::{Ast, Bool, Int};

use crate::def_ids::type_ids;
use crate::{
    compat::FxHashSet,
    util::mir_utils,
    contract::{
            ContractExpr, ContractKind, ContractPlace, ContractProjection, PlaceBase,
            Property, PropertyArg, PropertyKind,
        },
};

use crate::contract::place::{index_access_locals, rebind_property_place, slice_offset_literal, slice_offset_locals};
use super::state::{
    AllocId, AllocBoundFact, ElementTy, IndexBoundFact, Provenance, ValueFacts, ValueSource, VmExecutor, VmValue,
};

impl<'z3, 'tcx> VmExecutor<'z3, 'tcx> {
    pub(crate) fn assert_contract_fact(&mut self, property: &Property<'tcx>) {
        if property.contract_kind() == ContractKind::Postcond {
            return;
        }
        // Record the allocations named by every `Alias` atom (hazard like
        // `Alias(self, ret)`, or a `Ptr2Ref` precondition like `Alias(self.0)`),
        // so the alias checker discharges only those — not every alias.
        let mut allocs = FxHashSet::default();
        self.collect_alias_hazard_allocs(property, &mut allocs);
        self.path_state.alias_hazard_allocs.extend(allocs);
        match property {
            Property::Atom(atom) => {
                if atom.contract_kind == ContractKind::Hazard {
                    return;
                }
                self.assert_atom_direct(property);
                for sub in crate::contract::compound::subsumption_closure(atom) {
                    self.assert_atom_direct(&Property::Atom(sub));
                }
            }
            Property::And(and) => {
                for conj in &and.conjuncts {
                    self.assert_contract_fact(conj);
                }
            }
            Property::Or(or) => {
                // Two guard patterns are materialized by asserting the
                // *non-guard* disjuncts (the guard is vacuous for the case the
                // deref actually runs in):
                //   `any(Null(p), (atoms…))`  — nullable pointer.
                //   `Size(T, 0) || Deref`     — ZST vs non-ZST (`ValidPtr`).
                // A general `Or` without such a guard disjunct is left to the
                // checker (only one disjunct holds, so no fact is sound to
                // assert unconditionally).
                let is_guard = |d: &Property<'tcx>| matches!(d, Property::Atom(a) if a.kind == PropertyKind::Null || a.kind == PropertyKind::Size);
                if !or.disjuncts.iter().any(is_guard) {
                    return;
                }
                for disj in &or.disjuncts {
                    if is_guard(disj) {
                        continue;
                    }
                    self.assert_contract_fact(disj);
                }
            }
        }
    }

    fn collect_alias_hazard_allocs(&self, property: &Property<'tcx>, out: &mut FxHashSet<AllocId>) {
        match property {
            Property::Atom(atom) => {
                if atom.kind != PropertyKind::Alias {
                    return;
                }
                let Some(ContractExpr::Place(cp)) = atom.args.first().and_then(PropertyArg::expr) else {
                    return;
                };
                if let Some(alloc_id) = self.place_root_alloc(cp) {
                    out.insert(alloc_id);
                }
            }
            Property::And(and) => {
                for conj in &and.conjuncts {
                    self.collect_alias_hazard_allocs(conj, out);
                }
            }
            Property::Or(or) => {
                for disj in &or.disjuncts {
                    self.collect_alias_hazard_allocs(disj, out);
                }
            }
        }
    }

    fn place_root_alloc(&self, cp: &ContractPlace) -> Option<AllocId> {
        let local = cp.base.to_local();
        let mut field_path: Vec<usize> = Vec::new();
        for proj in &cp.projections {
            match proj {
                ContractProjection::Field { index } => field_path.push(*index),
                _ => return None,
            }
        }
        let val = if field_path.is_empty() {
            self.local_value(local).cloned()
        } else {
            self.field_value(local, &field_path).cloned()
        };
        val.and_then(|v| v.provenance_alloc_id())
            .map(|id| self.root_alloc(id))
    }

    /// Apply a single atom's direct effect (its `match kind` arm), without
    /// recursing into its subsumption consequences.
    fn assert_atom_direct(&mut self, property: &Property<'tcx>) {
        let Property::Atom(atom) = property else {
            return;
        };
        let kind = atom.kind;
        match kind {
            PropertyKind::SliceOffset => {
                let offset = slice_offset_locals(property)
                    .and_then(|(dest, base, index)| self.local_value(index).cloned().map(|value| (dest, base, index, value)))
                    .or_else(|| slice_offset_literal(property).and_then(|(dest, base, index)| {
                        let index = u64::try_from(index).ok()?;
                        Some((dest, base, dest, VmValue::new(Int::from_u64(self.z3_ctx, index), self.tcx.types.usize)))
                    }));
                if let Some((dest, base_local, index_local, index)) = offset
                    && let Some(base) = self.local_value(base_local).cloned()
                {
                    let previous = self.local_value(dest).cloned();
                    if self.apply_slice_offset(dest, &base, &index, index_local) {
                        if let (Some(previous), Some(expected)) = (previous, self.local_value(dest))
                        {
                            self.path_state.constraints
                                .assertions
                                .push(previous.z3_term._eq(&expected.z3_term));
                        }
                        let indexed_in_bounds = self.has_matching_index_access_fact(&base, &index)
                            || self.slice_len_from_value(&base)
                                .is_some_and(|len| self.path_implies(&index.z3_term.lt(&len)));
                        if indexed_in_bounds {
                            self.record_bounded_result_span(dest);
                        }
                    } else {
                        self.record_unsupported("SliceOffset index");
                    }
                }
            }
            PropertyKind::NonNull => {
                if let Some(val) = self.contract_target_value(property) {
                    self.set_non_null_for_value(property, val);
                }
            }
            PropertyKind::Align => {
                if property.for_each().is_none()
                    && let Some(val) = self.contract_target_value(property)
                {
                    self.set_align_for_value(property, val);
                }
                self.record_for_each_align(property);
            }
            PropertyKind::Init => {
                if let Some(val) = self.contract_target_value(property) {
                    self.set_init_for_value(property, val);
                }
            }
            PropertyKind::Owning => {
                if property.for_each().is_none()
                    && let Some(val) = self.contract_target_value(property)
                {
                    self.set_owning_for_value(val);
                }
                self.record_for_each_owning(property);
            }
            PropertyKind::Alive => {
                if let Some(id) = self.contract_alloc_id_field_aware(property) {
                    // The region is bound at parse time (`bind_alive_regions`):
                    // struct invariants against the struct, function `requires`
                    // against the function.
                    if let Some(PropertyArg::Region(region)) = property.args().get(1) {
                        self.alloc_mut(id).liveness = Some(*region);
                    }
                }
            }
            PropertyKind::InBound => {
                self.record_index_access_fact(property);
                if property.for_each().is_none()
                    && let Some(val) = self.contract_target_value(property)
                {
                    if let (Some(alloc_id), Some(ty)) =
                        (val.provenance_alloc_id(), property.try_type_arg_at(1))
                        && let Some(span) = self.bounded_span(&val, ty)
                    {
                        self.alloc_mut(alloc_id).record_bound(span);
                    }
                    self.set_in_bounds_for_value(property, val);
                }
                if let Some(fe_base) = property.for_each() {
                    self.assert_in_bound_for_each(property, fe_base);
                } else {
                    self.assert_in_bound_single(property);
                }
                // A typed pointer bound also guarantees the allocation backs
                // the requested elements — materialize that size so a
                // downstream `ptr.add(n)`/`ptr.sub(n)` can discharge `InBound`
                // against the recorded byte range rather than the coarse
                // `in_bounds` flag (which only covers `count == 1`).
                if property.try_type_arg_at(1).is_some() && property.for_each().is_none() {
                    self.assert_allocated_fact(property);
                }
            }
            PropertyKind::Allocated => {
                if property.for_each().is_none() {
                    self.assert_allocated_fact(property);
                }
                self.record_for_each_allocated(property);
            }
            PropertyKind::Typed => {
                if let Some(val) = self.contract_target_value(property)
                    && let Some(expected_ty) =
                        property.try_type_arg_at(1).or_else(|| mir_utils::pointee_ty(val.ty))
                {
                    if let Some(alloc_id) = val.provenance_alloc_id() {
                        if property.for_each().is_none()
                            && property.args().len() <= 2
                            && let Some(prov) = &val.provenance
                        {
                            self.content_mut(alloc_id)
                                .typed_facts
                                .insert((prov.offset.clone(), expected_ty));
                        }
                        if property.for_each().is_some() {
                            self.content_mut(alloc_id).element_facts.target_ty = Some(expected_ty);
                        }
                        if property.for_each().is_none()
                            && self.alloc(alloc_id).element_ty.is_generic()
                        {
                            self.alloc_mut(alloc_id).element_ty = ElementTy::Typed(expected_ty);
                        }
                    }
                }
            }
            PropertyKind::SplitTransmute => {
                // Anchor the license on the slice's data allocation: the
                // transmute re-interprets *that* allocation's bytes into the
                // destination element type, so `check_split_transmute` finds the
                // license through the receiver slice's provenance.
                let src = property.try_type_arg_at(0);
                let dst = property.try_type_arg_at(1);
                if let (Some(src), Some(dst)) = (src, dst) {
                    // `SplitTransmute([T], [U])` licenses re-interpretation into
                    // the *element* type `U` (the `[U]` slice wrapper unwraps).
                    let dst_elem = match dst.kind() {
                        rustc_middle::ty::TyKind::Slice(e) => *e,
                        _ => dst,
                    };
                    // Find the entry parameter whose pointee slice is `src`
                    // (e.g. `slice: &[T]` for `SplitTransmute([T], [U])`) and
                    // mark its data allocation.
                    let arg_count = self.body().arg_count;
                    for local_idx in 1..=arg_count {
                        let local = Local::from_usize(local_idx);
                        if let Some(val) = self.local_value(local).cloned() {
                            let is_match = match val.ty.kind() {
                                rustc_middle::ty::TyKind::Ref(_, inner, _) => *inner == src,
                                _ => false,
                            };
                            if is_match && let Some(prov) = &val.provenance {
                                self.content_mut(prov.alloc_id).facts.split_transmute_to =
                                    Some(dst_elem);
                            }
                        }
                    }
                }
            }
            PropertyKind::ValidCStr => {
                self.assert_valid_cstr_fact(property);
            }
            PropertyKind::ValidString => {
                let range = if property.args().len() == 3 {
                    self.contract_target_value(property).and_then(|value| {
                        let prov = value.provenance?;
                        let len = self.resolve_contract_count(&property.args()[2])?;
                        Some((prov.alloc_id, prov.offset, len))
                    })
                } else {
                    let iter_range = || {
                        let local = self.contract_target_local(property)?;
                        let value = self.local_value(local)?;
                        let iter_local = self.find_local_by_address(&value.z3_term)?;
                        self.iter_utf8_buffer(iter_local)
                            .map(|(id, start, end)| (id, start.clone(), end - start))
                    };
                    iter_range()
                };
                if let Some((id, start, len)) = range {
                    self.content_mut(id).facts.utf8_trusted.push((start, len));
                }
            }
            PropertyKind::ValidNum => {
                if let Some(PropertyArg::Predicates(predicates)) = property.args().first() {
                    for pred in predicates {
                        if let Some(condition) = self.eval_predicate_as_bool(pred) {
                            self.path_state.constraints.assertions.push(condition);
                        }
                    }
                }
            }
            _ => {}
        }
    }

    pub(crate) fn record_bounded_result_span(&mut self, destination: Local) {
        if let Some(result) = self.local_value(destination)
            && let Some(alloc_id) = result.provenance_alloc_id()
            && let Some(pointee) = mir_utils::pointee_ty(result.ty)
            && let Some(span) = self.bounded_span(result, pointee)
        {
            self.alloc_mut(alloc_id).record_bound(span);
        }
    }

    /// Get the local referenced by a contract property's target.
    fn contract_target_local(&self, property: &Property<'tcx>) -> Option<Local> {
        let cp = property.target_place()?;
        Some(cp.base.to_local())
    }

    fn assert_valid_cstr_fact(&mut self, property: &Property<'tcx>) {
        let id = self.contract_alloc_id_field_aware(property).or_else(|| {
            let local = self.contract_target_local(property)?;
            self.local_value(local)?.provenance_alloc_id()
        });
        let Some(id) = id else { return };
        self.alloc_mut(id).dead = false;
        let region = self.contract_target_local(property).and_then(|local| {
            let ty = if local.as_usize() > 0 && local.as_usize() <= self.body().arg_count {
                super::region::fn_arg_ty(
                    self.tcx,
                    self.path_state.current_frame.current_def_id,
                    local.as_usize() - 1,
                )
            } else {
                self.local_value(local).map(|value| value.ty)
            }?;
            match ty.kind() {
                rustc_middle::ty::TyKind::Ref(region, ..) => Some(*region),
                _ => None,
            }
        });
        if let Some(region) = region
            && !matches!(region.kind(), rustc_middle::ty::RegionKind::ReErased)
        {
            self.alloc_mut(id).liveness = Some(region);
        }
        self.content_mut(id).facts.initialized = true;
        self.content_mut(id).facts.cstr_trusted = true;
        // A valid C string includes at least its terminating byte, even when
        // the explicit length expression could not be resolved.
        let one = Int::from_u64(self.z3_ctx, 1);
        self.path_state.constraints.assertions.push(self.alloc(id).size.ge(&one));
        if let Some(n) = property.args().get(1).and_then(|a| match a {
            PropertyArg::Expr(ContractExpr::Const(_)) | PropertyArg::ForEach(ContractExpr::Const(_)) => None,
            a => self.resolve_contract_count(a),
        }) {
            let one = Int::from_u64(self.z3_ctx, 1);
            self.path_state.constraints.assertions.push(n.ge(&one));
            self.path_state.constraints.assertions.push(self.alloc(id).size.ge(&n));
            let zero = Int::from_u64(self.z3_ctx, 0);
            let terminal = Int::sub(self.z3_ctx, &[&n, &one]);
            self.byte_write(id, &terminal, &zero);
        }
    }

    /// Materialize a fresh external allocation for an `Allocated` contract
    /// fact, returning a value carrying the allocation's provenance.
    /// Mark the target pointer's existing allocation as live (and record its
    /// element type for downstream `Typed` checks).  Returns `true` when the
    /// pointer already carried an allocation, so a fresh external allocation
    /// should *not* be materialized (which would loosen bound checks).
    fn mark_alloc_live_keep(&mut self, val: &VmValue<'z3, 'tcx>, elem_ty: Ty<'tcx>) -> bool {
        let Some(alloc_id) = val.provenance_alloc_id() else {
            return false;
        };
        self.alloc_mut(alloc_id).dead = false;
        if self.alloc(alloc_id).is_raw_storage() {
            self.alloc_mut(alloc_id).liveness = Some(self.tcx.lifetimes.re_static);
        }
        if self.alloc(alloc_id).element_ty.is_generic() {
            self.alloc_mut(alloc_id).element_ty = ElementTy::Typed(elem_ty);
        }
        true
    }

    fn materialize_external_alloc(
        &mut self,
        elem_ty: Ty<'tcx>,
        count_term: Option<Int<'z3>>,
        val_ty: Ty<'tcx>,
        huge: bool,
    ) -> VmValue<'z3, 'tcx> {
        let elem_sz_raw = self.size_of_ty(elem_ty);
        let heap_align = self.align_sym(elem_ty);
        let heap_align_n = Self::non_trivial_align(heap_align.clone());
        let (heap_id, heap_base) = if huge || elem_sz_raw == 0 {
            // Legacy placeholder for struct fields and generic elements.
            // assert_allocated_fact records the contract's finite byte range;
            // the placeholder itself supplies no coverage evidence.
            let max_size = Int::from_u64(self.z3_ctx, i64::MAX as u64);
            self.allocate_external(max_size, heap_align.clone(), Some(elem_ty))
        } else {
            let elem_sz = Int::from_u64(self.z3_ctx, elem_sz_raw);
            let count = count_term.unwrap_or_else(|| Int::from_u64(self.z3_ctx, 1));
            let total = Int::mul(self.z3_ctx, &[&count, &elem_sz]);
            self.allocate_external(total, heap_align, Some(elem_ty))
        };
        self.content_mut(heap_id).facts.initialized = true;
        VmValue {
            z3_term: heap_base,
            ty: val_ty,
            provenance: Some(Provenance {
                alloc_id: heap_id,
                offset: Int::from_u64(self.z3_ctx, 0),
                offset_kind: None,
            }),
            facts: ValueFacts {
                non_null: true,
                read_only: false,
                dangling: false,
                init: true,
                in_bounds: true,
                index_bounds: None,
                align_n: heap_align_n,
                into_raw_id: None,
            },
            source: ValueSource::None,
        }
    }

    /// Assert an `Allocated(p, T, n)` contract fact by materializing a fresh
    /// external allocation for the pointer-typed target.
    ///
    /// - For a whole pointer parameter (`src`), the allocation is sized
    ///   `n * sizeof(T)` so downstream pointer arithmetic stays in bounds.
    /// - For a plain pointer *field* (e.g. `RawVecInner::ptr`), the allocation
    ///   is written back to the field via `set_contract_target_value` and
    ///   retains an unknown extent with a separately recorded covered range.
    /// - For `Downcast` targets, the legacy whole-local behaviour applies.
    fn assert_allocated_fact(&mut self, property: &Property<'tcx>) {
        self.materialize_allocated_fact(property);
        let Some(value) = self.contract_target_value(property) else {
            return;
        };
        let (Some(alloc_id), Some(elem_ty)) = (value.provenance_alloc_id(), property.try_type_arg_at(1))
        else {
            return;
        };
        let count = match property.args().get(2) {
            Some(arg) => match self.resolve_contract_count(arg) {
                Some(count) => count,
                None => return,
            },
            // One `[E]` object covers as many elements as its length.
            None if matches!(elem_ty.kind(), rustc_middle::ty::TyKind::Slice(_)) => match self.slice_len_from_value(&value) {
                Some(len) => len,
                None => return,
            },
            None => Int::from_u64(self.z3_ctx, 1),
        };
        // Preserve only the range supplied by the contract. It does not
        // establish the size of the entire allocation.
        let bytes = Int::mul(self.z3_ctx, &[&count, &self.size_sym(elem_ty)]);
        // The range lies in one allocation, which is at most `isize::MAX` bytes.
        let isize_max = Int::from_i64(self.z3_ctx, i64::MAX);
        self.path_state.constraints.assertions.push(bytes.le(&isize_max));
        let range = AllocBoundFact::Bytes { address: value.z3_term, size: bytes };
        self.alloc_mut(alloc_id).record_bound(range);
    }

    fn materialize_allocated_fact(&mut self, property: &Property<'tcx>) {
        let elem_ty = property.try_type_arg_at(1);
        let count_term = property
            .args()
            .get(2)
            .and_then(|a| self.resolve_contract_count(a));
        let Some(elem_ty) = elem_ty else { return };

        let has_nonfield = property
            .target_place()
            .map(|cp| {
                cp.projections.iter().any(|p| {
                    !matches!(p, crate::contract::ContractProjection::Field { .. })
                })
            })
            .unwrap_or(false);

        if has_nonfield {
            let Some(local) = self.contract_target_local(property) else {
                return;
            };
            let Some(val) = self.local_value(local).cloned() else {
                return;
            };
            if let Some(alloc_id) = val.provenance_alloc_id() {
                self.alloc_mut(alloc_id).dead = false;
            }
            let mut v = self.materialize_external_alloc(elem_ty, count_term, val.ty, false);
            // A new allocation does not change the pointer's metadata.
            v.source = val.source;
            self.set_local(local, v);
        } else {
            let Some((local, field_path)) = self.contract_field_path(property) else {
                return;
            };
            if field_path.is_empty() {
                let Some(val) = self.local_value(local).cloned() else {
                    return;
                };
                if self.mark_alloc_live_keep(&val, elem_ty) {
                    return;
                }
                let mut v = self.materialize_external_alloc(elem_ty, count_term, val.ty, false);
                v.source = val.source;
                self.set_local(local, v);
            } else {
                // Field target. Only a *direct* pointer field (`NonNull<T>` /
                // `*mut T` / `*const T`) to a *simple* element type (primitive or
                // generic param, e.g. `NonNull<u8>`) carries the allocation
                // itself without a nested field decomposition; a wrapped field
                // (`Option<NonNull>`, `Box`) or a pointer-to-ADT (`NonNull<LeafNode>`,
                // whose fields were decomposed by param init) is handled via the
                // legacy whole-local path to avoid losing those relationships.
                let is_direct_simple_ptr = self
                    .field_value(local, &field_path)
                    .map(|val| {
                        (matches!(val.ty.kind(), rustc_middle::ty::TyKind::RawPtr(..))
                            || matches!(val.ty.kind(), rustc_middle::ty::TyKind::Adt(adt, _)
                                if type_ids::is_std_nonnull(adt.did())
                                    || mir_utils::is_raw_ptr_wrapper(self.tcx, adt.did())))
                            && (elem_ty.is_primitive()
                                || matches!(elem_ty.kind(), rustc_middle::ty::TyKind::Param(_)))
                    })
                    .unwrap_or(false);
                let Some(val) = self.field_value(local, &field_path).cloned() else {
                    return;
                };
                if let rustc_middle::ty::TyKind::Adt(adt, _) =
                    self.body().local_decls[local].ty.kind()
                    && (type_ids::is_std_vec(adt.did())
                        || type_ids::is_std_string(adt.did()))
                    && val.provenance_alloc_id().is_some_and(|id| {
                        self.alloc(id).slice_len().is_some()
                            && self.alloc(id).element_ty.as_ty() == Some(elem_ty)
                    })
                {
                    return;
                }
                if let Some(alloc_id) = val.provenance_alloc_id() {
                    self.alloc_mut(alloc_id).dead = false;
                    if self.alloc(alloc_id).size.as_u64().is_some() {
                        return;
                    }
                }
                // A direct simple pointer field carries the allocation itself; a
                // wrapped field / pointer-to-ADT materializes the *field* target
                // (unbounded via `huge`) so a downstream `Allocated` sees the
                // freshly-sized allocation.
                let mut v = self.materialize_external_alloc(
                    elem_ty,
                    count_term,
                    val.ty,
                    is_direct_simple_ptr,
                );
                // The size materialization must not clobber a *stronger*
                // alignment fact already on the field (e.g. `Align(ptr, usize)`
                // set `align_n = 8`, but `Allocated(ptr, u8, n)` re-materializes
                // with `u8`'s align of 1 → `align_n = None`).
                if v.facts.align_n.is_none() {
                    v.facts.align_n = val.facts.align_n.clone();
                }
                v.source = val.source;
                self.set_field_value(local, field_path, v);
            }
        }
    }

    /// Resolve a contract place to `(local, field_path)`. Field projections
    /// are accumulated into `field_path`; `Downcast`/`ForEach` terminate
    /// the path (they unwrap the value in place).
    fn contract_field_path(&self, property: &Property<'tcx>) -> Option<(Local, Vec<usize>)> {
        let cp = property.target_place()?;
        let local = cp.base.to_local();
        let mut path = Vec::new();
        for proj in &cp.projections {
            match proj {
                crate::contract::ContractProjection::Field { index } => {
                    path.push(*index);
                }
                _ => break,
            }
        }
        Some((local, path))
    }

    /// Get the VmValue for a contract property's target, following field
    /// projections so that `Align(self.heap, T)` resolves to the `heap` field
    /// value rather than the whole `self` reference.
    fn contract_target_value(&self, property: &Property<'tcx>) -> Option<VmValue<'z3, 'tcx>> {
        let place = property.target_place()?;
        self.bound_contract_place_value(place)
    }

    /// Write a contract target value back to its (possibly field) location.
    fn set_contract_target_value(&mut self, property: &Property<'tcx>, val: VmValue<'z3, 'tcx>) {
        if let Some((local, path)) = self.contract_field_path(property) {
            if path.is_empty() {
                self.set_local(local, val);
            } else {
                self.set_field_value(local, path, val);
            }
        }
    }

    /// Resolve the alloc_id for a contract property target, following
    /// field projections to locate the actual field value's provenance.
    fn contract_alloc_id_field_aware(&self, property: &Property<'tcx>) -> Option<AllocId> {
        let cp = match property.args().first()?.expr()? {
            ContractExpr::Place(cp) => cp,
            _ => return None,
        };
        cp.plain_field_path()?;
        self.bound_contract_place_value(cp)?
            .provenance_alloc_id()
    }

    /// Resolve a contract count argument to a Z3 term by looking up
    /// the corresponding function parameter in the VM state.
    fn resolve_contract_count(&self, arg: &PropertyArg<'tcx>) -> Option<Int<'z3>> {
        match arg {
            PropertyArg::Expr(expr) | PropertyArg::ForEach(expr) => self.eval_contract_expr_simple(expr),
            _ => None,
        }
    }

    /// Evaluate a numeric predicate to a Z3 Bool for path-condition assertion.
    fn eval_predicate_as_bool(
        &self,
        pred: &crate::contract::NumericPredicate<'tcx>,
    ) -> Option<Bool<'z3>> {
        let lhs = self.eval_contract_expr_simple(&pred.lhs)?;
        let rhs = self.eval_contract_expr_simple(&pred.rhs)?;
        Some(self.contract_relop_bool(pred.op, &lhs, &rhs))
    }

    /// Set non_null invariant on the target value.
    fn set_non_null_for_value(&mut self, property: &Property<'tcx>, mut val: VmValue<'z3, 'tcx>) {
        val.facts.non_null = true;
        self.set_contract_target_value(property, val);
    }

    fn set_in_bounds_for_value(&mut self, property: &Property<'tcx>, mut val: VmValue<'z3, 'tcx>) {
        val.facts.in_bounds = true;
        self.set_contract_target_value(property, val);
    }

    fn assert_in_bound_for_each(
        &mut self,
        property: &Property<'tcx>,
        fe_base: &PlaceBase,
    ) {
        if matches!(fe_base, PlaceBase::Return) {
            return;
        }
        let fe_local = fe_base.to_local();
        let fe_val = match self.local_value(fe_local).cloned() {
            Some(v) => v,
            None => return,
        };
        let fe_alloc_id = match fe_val.provenance_alloc_id() {
            Some(id) => id,
            None => return,
        };
        let byte_vals: Vec<(usize, Int<'z3>)> = self.alloc_byte_values(fe_alloc_id);
        if byte_vals.is_empty() {
            return;
        }
        let slice_local = match property.args().first().and_then(PropertyArg::expr) {
            Some(ContractExpr::IndexAccess { slice, .. }) => {
                match slice.as_ref() {
                    ContractExpr::Place(cp) if !matches!(cp.base, PlaceBase::Return) => Some(cp.base.to_local()),
                    _ => None,
                }
            }
            Some(ContractExpr::Place(cp)) if !matches!(cp.base, PlaceBase::Return) => Some(cp.base.to_local()),
            _ => None,
        };
        let slice_val = slice_local.and_then(|loc| self.local_value(loc));
        let slice_alloc_id = slice_val.and_then(|sl_val| sl_val.provenance_alloc_id());
        let data_size = slice_alloc_id.map(|da_id| self.alloc(da_id).size.clone());
        let elem_sz = slice_alloc_id
            .and_then(|da_id| self.alloc(da_id).element_ty.as_ty())
            .map(|ty| self.size_of_ty(ty))
            .unwrap_or(1)
            .max(1);
        let Some(data_size) = data_size else { return };
        let elem_sz_term = Int::from_u64(self.z3_ctx, elem_sz);
        let len = slice_val
            .and_then(|sl_val| self.slice_len_from_value(sl_val))
            .unwrap_or_else(|| data_size.div(&elem_sz_term));
        let zero = Int::from_u64(self.z3_ctx, 0);
        for (_, term) in &byte_vals {
            self.path_state.constraints.assertions.push(term.ge(&zero));
            self.path_state.constraints.assertions.push(term.lt(&len));
        }
    }

    /// Record the numeric `index < len` bound for a single-index
    /// `InBound(slice, index)`, so a derived index (e.g. `index - 1` guarded by
    /// `index >= 1`) can be discharged by SMT rather than only via the coarse
    /// `in_bounds` flag. Range indices (`start..end`) are left to the checker's
    /// `extract_range_end` (`end <= len`).
    fn assert_in_bound_single(&mut self, property: &Property<'tcx>) {
        let Some(ContractExpr::IndexAccess { slice, index }) = property.args().first().and_then(PropertyArg::expr)
        else {
            return;
        };
        let ContractExpr::Place(index_place) = index.as_ref() else {
            return;
        };
        let index_local = index_place.base.to_local();
        if !matches!(
            self.body().local_decls[index_local].ty.kind(),
            rustc_middle::ty::TyKind::Uint(rustc_middle::ty::UintTy::Usize)
        ) {
            return;
        }
        let slice_local = match slice.as_ref() {
            ContractExpr::Place(cp) if !matches!(cp.base, PlaceBase::Return) => Some(cp.base.to_local()),
            _ => None,
        };
        let Some(slice_local) = slice_local else {
            return;
        };
        let Some(da_id) = self
            .local_value(slice_local)
            .and_then(|v| v.provenance_alloc_id())
        else {
            return;
        };
        let len = self
            .slice_len_of_alloc(da_id)
            .unwrap_or_else(|| self.alloc(da_id).size.clone());
        let Some(index_term) = self.eval_contract_expr_simple(index) else {
            return;
        };
        self.path_state.constraints.assertions.push(index_term.lt(&len));
    }

    fn record_index_access_fact(&mut self, property: &Property<'tcx>) {
        let Some((slice_local, index_local)) = index_access_locals(property) else { return };
        let Some(slice) = self.local_value(slice_local) else { return };
        let Some(slice_len) = self.slice_len_from_value(slice) else { return };
        let slice_term = slice.z3_term.clone();
        let slice_alloc = slice.provenance_alloc_id();
        let Some(mut index) = self.local_value(index_local).cloned() else { return };
        index.facts.index_bounds.get_or_insert_with(|| Box::new(Vec::new())).push(IndexBoundFact {
            slice_term,
            slice_len,
            slice_alloc,
            index_term: index.z3_term.clone(),
        });
        self.set_local(index_local, index);
    }

    /// When a `&T`/`&mut T` reference is created (e.g. via `&*NonNull<T>`), assume
    /// `T`'s `#[rapx::invariant]`s on the new reference local, rebinding the
    /// invariant's `self` place to that reference. This is what lets a struct's
    /// invariants flow through pointer dereferences into the caller's state.
    pub(crate) fn assert_pointee_struct_invariants(
        &mut self,
        dest_ty: Ty<'tcx>,
        dest_local: Local,
    ) {
        let pointee = match dest_ty.kind() {
            rustc_middle::ty::TyKind::Ref(_, inner, _) => *inner,
            _ => return,
        };
        let adt_def = match pointee.kind() {
            rustc_middle::ty::TyKind::Adt(adt_def, _) => *adt_def,
            _ => return,
        };
        let invariants = crate::contract::annotation::get_struct_invariants_from_annotation(self.tcx, adt_def.did());
        for inv in &invariants {
            let mut rebound = inv.clone();
            rebind_property_place(&mut rebound, dest_local);
            self.assert_contract_fact(&rebound);
        }
    }

    /// Assert a pointee ADT's `#[rapx::invariant]` struct invariants directly
    /// against its materialized per-allocation field values.  This is the
    /// pointer-field analogue of [`assert_pointee_struct_invariants`](Self::
    /// assert_pointee_struct_invariants): that helper covers `&T` references,
    /// while this one covers `NonNull<T>` / `Box<T>` pointer *fields* whose
    /// pointee is decomposed by `init_ptr_field` (e.g. `NodeRef.node:
    /// NonNull<LeafNode>` must satisfy `LeafNode`'s `len <= CAPACITY`).
    pub(crate) fn assert_alloc_pointee_invariants(
        &mut self,
        alloc_id: AllocId,
        pointee_ty: Ty<'tcx>,
    ) {
        let rustc_middle::ty::TyKind::Adt(adt_def, _) = pointee_ty.kind() else {
            return;
        };
        let invariants = crate::contract::annotation::get_struct_invariants_from_annotation(self.tcx, adt_def.did());
        for inv in &invariants {
            let Property::Atom(atom) = inv else {
                continue;
            };
            if atom.kind != PropertyKind::ValidNum {
                continue;
            }
            let Some(PropertyArg::Predicates(preds)) = atom.args.first() else {
                continue;
            };
            for pred in preds {
                if let Some(cond) = self.eval_pointee_predicate_as_bool(alloc_id, pointee_ty, pred)
                {
                    self.path_state.constraints.assertions.push(cond);
                }
            }
        }
    }

    /// Evaluate a `ValidNum` predicate against a pointee allocation (not a MIR
    /// local): field places resolve through `MemoryContent::values` keyed by the
    /// pointee type.
    fn eval_pointee_predicate_as_bool(
        &self,
        alloc_id: AllocId,
        view_ty: Ty<'tcx>,
        pred: &crate::contract::NumericPredicate<'tcx>,
    ) -> Option<Bool<'z3>> {
        let lhs = self.eval_pointee_expr(alloc_id, view_ty, &pred.lhs)?;
        let rhs = self.eval_pointee_expr(alloc_id, view_ty, &pred.rhs)?;
        Some(self.contract_relop_bool(pred.op, &lhs, &rhs))
    }

    /// Evaluate a numeric `ContractExpr` against a pointee allocation.
    fn eval_pointee_expr(
        &self,
        alloc_id: AllocId,
        view_ty: Ty<'tcx>,
        expr: &ContractExpr<'tcx>,
    ) -> Option<Int<'z3>> {
        match expr {
            ContractExpr::Const(v) => Some(Int::from_u64(self.z3_ctx, *v as u64)),
            ContractExpr::SizeOf(ty) => Some(self.contract_size_of(*ty)),
            ContractExpr::AlignOf(ty) => Some(self.align_sym_read(*ty)),
            ContractExpr::Place(cp) => {
                let path = cp.plain_field_path()?;
                self.path_state.mem_units[alloc_id.0]
                    .content
                    .values
                    .get(&(view_ty, path))
                    .map(|v| v.z3_term.clone())
            }
            ContractExpr::Binary { op, lhs, rhs } => {
                let l = self.eval_pointee_expr(alloc_id, view_ty, lhs)?;
                let r = self.eval_pointee_expr(alloc_id, view_ty, rhs)?;
                self.contract_binary_term(*op, &l, &r)
            }
            ContractExpr::Len(inner, _) => {
                let val = self.eval_pointee_expr_value(alloc_id, view_ty, inner)?;
                self.slice_len_from_value(&val)
            }
            _ => None,
        }
    }

    /// Resolve a `Place` (or `Len` inner) against a pointee allocation, returning
    /// the materialized `VmValue` so slice-length fallbacks can read provenance.
    fn eval_pointee_expr_value(
        &self,
        alloc_id: AllocId,
        view_ty: Ty<'tcx>,
        expr: &ContractExpr<'tcx>,
    ) -> Option<VmValue<'z3, 'tcx>> {
        let ContractExpr::Place(cp) = expr else {
            return None;
        };
        let path = cp.plain_field_path()?;
        self.path_state.mem_units[alloc_id.0]
            .content
            .values
            .get(&(view_ty, path))
            .cloned()
    }

    /// Set align invariant on the target value.
    fn set_align_for_value(&mut self, property: &Property<'tcx>, mut val: VmValue<'z3, 'tcx>) {
        if let Some(PropertyArg::Ty(ty)) = property.args().get(1) {
            let align = self.align_sym(*ty);
            let align_u64 = align.simplify().as_u64();
            if align_u64 != Some(1) {
                val.facts.align_n = Some(align.clone());
                // For a *concrete* alignment, also record `term % align == 0` as a
                // path condition.  `align_n` is a value invariant that pointer
                // arithmetic (`ptr.add(n)`) drops, but the alignment fact itself
                // persists: a downstream `Align(p, T)` on `p = ptr.add(n)` can then
                // combine `term % align == 0` with the `n % align == 0` mask fact to
                // prove `p % align == 0`.  (A symbolic `align_T` is skipped — the
                // non-linear `% align_T` is not decidable, so `align_n` alone is
                // used for that case.)
                if align_u64.is_some() {
                    self.path_state.constraints
                        .assertions
                        .push(val.z3_term.rem(&align)._eq(&Int::from_u64(self.z3_ctx, 0)));
                }
            }
        }
        self.set_contract_target_value(property, val);
    }

    /// Set init invariant on the target value and its allocation.
    fn set_init_for_value(&mut self, property: &Property<'tcx>, val: VmValue<'z3, 'tcx>) {
        // `Init(p, MaybeUninit<T>, n)` reduces to `Typed(p, MaybeUninit<T>)`: the
        // content carries no validity invariant, so there is nothing to mark
        // initialized — the `Init ⇒ Typed` subsumption records the element type.
        let is_maybe_uninit = property
            .try_type_arg_at(1)
            .map(crate::def_ids::strips_to_maybe_uninit)
            .unwrap_or(false);
        if is_maybe_uninit {
            return;
        }
        if let Some(prov) = &val.provenance {
            self.content_mut(prov.alloc_id).facts.initialized = true;
        }
        if let Some((local, path)) = self.contract_field_path(property) {
            let existing = if path.is_empty() {
                self.local_value(local).cloned()
            } else {
                self.field_value(local, &path).cloned()
            };
            if let Some(mut existing) = existing {
                self.mark_initialized(&mut existing);
                if path.is_empty() {
                    self.set_local(local, existing);
                } else {
                    self.set_field_value(local, path, existing);
                }
            }
        }
    }

    /// Set owning invariant on the target value.
    fn set_owning_for_value(&mut self, val: VmValue<'z3, 'tcx>) {
        if let Some(prov) = &val.provenance {
            self.alloc_mut(prov.alloc_id).owning = Some(val.z3_term.clone());
            self.content_mut(prov.alloc_id).facts.initialized = true;
        }
    }

    fn for_each_target_alloc(&self, property: &Property<'tcx>) -> Option<AllocId> {
        property.for_each()?;
        self.contract_target_value(property)?.provenance_alloc_id()
    }

    /// Record the alignment guaranteed for every pointer element in the contents.
    fn record_for_each_align(&mut self, property: &Property<'tcx>) {
        let Some(ty) = property.try_type_arg_at(1) else {
            return;
        };
        let Some(alloc_id) = self.for_each_target_alloc(property) else {
            return;
        };
        self.content_mut(alloc_id).element_facts.aligned_ty = Some(ty);
    }

    /// Record the allocation capacity guaranteed for every pointer element.
    fn record_for_each_allocated(&mut self, property: &Property<'tcx>) {
        let Some(ty) = property.try_type_arg_at(1) else {
            return;
        };
        let count = property
            .args()
            .get(2)
            .and_then(|a| self.resolve_contract_count(a))
            .unwrap_or_else(|| Int::from_u64(self.z3_ctx, 1));
        let Some(alloc_id) = self.for_each_target_alloc(property) else {
            return;
        };
        self.content_mut(alloc_id).element_facts.allocated = Some((ty, count));
    }

    /// Record trusted ownership for every pointer element in the contents.
    fn record_for_each_owning(&mut self, property: &Property<'tcx>) {
        let Some(alloc_id) = self.for_each_target_alloc(property) else {
            return;
        };
        self.content_mut(alloc_id).element_facts.own_pointees = true;
    }
}
