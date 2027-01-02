//! Symbolic memory model for the VM.

pub(crate) mod initialization;
pub(crate) mod range;
mod valid_view;
mod valid_write;
mod value_copies;
mod whole_copy;

pub(super) use value_copies::ValueCopy;

fn array_read(array: &Array, index: &Int) -> Int {
    array
        .select(index)
        .as_int()
        .expect("integer memory cell")
        .simplify()
}

#[cfg(not(rapx_ty_kind_ref))]
use crate::compat::TyKindRef as _;
use std::{
    cell::{Ref, RefCell},
    ops::Range,
    rc::Rc,
};

use crate::def_ids::{
    other_api::{SizedTypeProperty, sized_type_property},
    type_ids,
};
use crate::limit::{MAX_BYTE_STORES, MAX_FIELD_DEPTH, MAX_INIT_BYTES, MAX_INTERIOR_MUTABLE_RANGES};
use crate::util::{mir_scan, mir_utils};
use rustc_abi::{BackendRepr, VariantIdx};
use rustc_hir::def_id::DefId;
use rustc_middle::{
    mir::{Local, Operand, Place, ProjectionElem, Rvalue},
    ty::{Mutability, Ty, TyKind, UintTy},
};
use safety_tags::spec::NonOverlap;
use z3::{
    FuncDecl, SatResult, Solver, Sort,
    ast::{Array, Ast, Bool, Int},
};

use super::state::{
    ARRAY_INDEX_MAX, AllocBoundFact, AllocId, AllocKind, Allocation, DroppedValue, ElementTy,
    MemoryContent, MemoryEvent, MemoryEventKind, MemoryUnit, OffsetKind, Provenance, ValueFacts,
    ValueSource, VmExecutor, VmValue,
};
use super::{ByteOrder, integer, value::InteriorMutabilityScope};

/// A typed view rooted at a storage allocation. The field path is relative
/// to that root, including any prefix supplied by a field borrow.
pub(super) struct FieldLocation<'tcx> {
    pub(super) id: AllocId,
    pub(super) root: Ty<'tcx>,
    reference: Option<Local>,
    pub(super) path: Vec<usize>,
    pub(super) variants: Vec<(usize, VariantIdx)>,
}

impl MemoryContent<'_> {
    /// Byte writes invalidate typed reads but retain unaffected bytes.
    fn invalidate_typed_views(&mut self) {
        self.values.clear();
        self.indexed_elements.clear();
        self.indexed_elements_modified = true;
    }

    /// Drop all value representations. The caller updates validity and initialization facts.
    fn invalidate_value_views(&mut self) {
        self.invalidate_typed_views();
        self.clear_byte_writes();
    }

    fn clear_write_evidence(&mut self) {
        self.facts.moved_out_owner = None;
        self.facts.cstr_trusted.clear();
        self.facts.utf8_trusted.clear();
        self.typed_facts.clear();
        self.copied_prefix = None;
        self.facts.written_pointee_ty = None;
        self.facts.subslice_transmute_to = None;
    }

    pub(super) fn forget_values(&mut self) {
        self.clear_write_evidence();
        self.element_facts = Default::default();
        self.invalidate_value_views();
    }
}

impl<'tcx> VmExecutor<'tcx> {
    /// Translate a view-relative byte offset to its backing allocation.
    pub(crate) fn storage_location(&self, alloc_id: AllocId, offset: &Int) -> (AllocId, Int) {
        let mut root = alloc_id;
        let mut offset = offset.clone();
        for _ in 0..self.path_state.mem_units.len() {
            let Some(parent) = &self.alloc(root).parent else {
                break;
            };
            offset += &parent.offset;
            root = parent.alloc_id;
        }
        (root, offset.simplify())
    }

    pub(crate) fn record_dropped_value(
        &mut self,
        provenance: &Provenance,
        ty: Ty<'tcx>,
        local: Local,
    ) {
        let Some(site) = self.diagnostics().active_mir else {
            return;
        };
        if self.path_state.memory_events.is_none() || self.allocation_is_dead(provenance.alloc_id) {
            return;
        }
        let env = crate::compat::typing_env_post_analysis(self.tcx, self.current_def_id());
        if !ty.needs_drop(self.tcx, env) || !ty.is_sized(self.tcx, env) {
            return;
        }
        let (root, offset) = self.storage_location(provenance.alloc_id, &provenance.offset);
        let Some(start) = offset.as_u64() else { return };
        let Some(size) = self.known_size_of_ty(ty) else {
            return;
        };
        let Some(end) = start.checked_add(size).filter(|&end| end > start) else {
            return;
        };
        self.record_typed_value_use(provenance, ty, local);
        let key = (start, self.tcx.erase_and_anonymize_regions(ty));
        self.content_mut(root)
            .dropped_values
            .entry(key)
            .or_insert(DroppedValue {
                end,
                site,
                local: local.as_usize(),
            });
    }

    pub(crate) fn record_typed_value_use(
        &self,
        provenance: &Provenance,
        ty: Ty<'tcx>,
        local: Local,
    ) {
        let root = self.root_alloc(provenance.alloc_id);
        if self.content(root).dropped_values.is_empty()
            || self.allocation_is_dead(provenance.alloc_id)
        {
            return;
        }
        let (_, offset) = self.storage_location(provenance.alloc_id, &provenance.offset);
        let Some(start) = offset.as_u64() else { return };
        let key = (start, self.tcx.erase_and_anonymize_regions(ty));
        if let Some(dropped) = self.content(root).dropped_values.get(&key) {
            self.record_memory_event(
                root,
                local,
                MemoryEventKind::UseAfterDrop {
                    drop: dropped.site,
                    local: dropped.local,
                },
            );
        }
    }

    pub(crate) fn invalidate_dropped_values(
        &mut self,
        provenance: &Provenance,
        ty: Ty<'tcx>,
        count: Option<u64>,
    ) {
        let root = self.root_alloc(provenance.alloc_id);
        if self.content(root).dropped_values.is_empty() || count == Some(0) {
            return;
        }
        let (_, offset) = self.storage_location(provenance.alloc_id, &provenance.offset);
        let size = self.known_size_of_ty(ty);
        let range = offset.as_u64().zip(count).and_then(|(start, count)| {
            let size = size?.checked_mul(count)?;
            Some(start..start.checked_add(size)?)
        });
        let values = &mut self.content_mut(root).dropped_values;
        match range {
            _ if size == Some(0) => {}
            Some(range) => values
                .retain(|(start, _), dropped| *start >= range.end || dropped.end <= range.start),
            None => values.clear(),
        }
    }

    fn storage_index(
        &self,
        alloc_id: AllocId,
        index: &Int,
        ty: Ty<'tcx>,
    ) -> Option<(AllocId, Int)> {
        let size = self.known_size_of_ty(ty)?;
        self.storage_index_at_offset(alloc_id, &(index * self.int(size)), size)
    }

    fn storage_index_at_offset(
        &self,
        alloc_id: AllocId,
        offset: &Int,
        size: u64,
    ) -> Option<(AllocId, Int)> {
        if size == 0 {
            return None;
        }
        let stride = self.int(size);
        let (root, offset) = self.storage_location(alloc_id, offset);
        self.path_implies(&offset.rem(&stride).eq(&self.int(0)))
            .then(|| (root, offset.div(&stride).simplify()))
    }

    pub(crate) fn memory_events(&self) -> Option<Ref<'_, Vec<MemoryEvent>>> {
        self.path_state.memory_events.as_ref().map(RefCell::borrow)
    }

    /// Apply the permissions of a newly created shared reference.
    pub(crate) fn restrict_shared_writes(
        &self,
        ty: Ty<'tcx>,
        base: &Int,
        len: Option<Int>,
        facts: &mut ValueFacts,
    ) {
        let TyKind::Ref(_, pointee, Mutability::Not) = ty.kind_ref() else {
            return;
        };
        let env = crate::compat::typing_env_post_analysis(self.tcx, self.current_def_id());
        let element = match pointee.kind_ref() {
            TyKind::Slice(elem) | TyKind::Array(elem, _) => *elem,
            _ => *pointee,
        };
        // A generic element type does not establish an UnsafeCell boundary.
        // Retain the verifier's shared-borrow rule for such elements.
        if pointee.is_freeze(self.tcx, env) || matches!(element.kind_ref(), TyKind::Param(_)) {
            facts.read_only = true;
        } else {
            let ranges = match pointee.kind_ref() {
                TyKind::Slice(elem) => self.writable_slice_range(*elem, len),
                _ => self.interior_mutable_ranges(*pointee, 0).map(|ranges| {
                    ranges
                        .into_iter()
                        .map(|r| self.int(r.start)..self.int(r.end))
                        .collect()
                }),
            };
            let ranges = ranges.map(Rc::from);
            facts
                .interior_mutability_scopes
                .push(InteriorMutabilityScope {
                    base: base.clone(),
                    ranges,
                });
        }
    }

    fn writable_slice_range(&self, elem: Ty<'tcx>, len: Option<Int>) -> Option<Vec<Range<Int>>> {
        let stride = self.known_size_of_ty(elem)?;
        let ranges = self.interior_mutable_ranges(elem, 0)?;
        if ranges.is_empty() {
            return Some(Vec::new());
        }
        if ranges.as_slice() == [0..stride] {
            let end = len? * self.int(stride);
            let mut result = Vec::new();
            result.push(self.int(0)..end);
            return Some(result);
        }
        None
    }

    /// Derive writable byte ranges from the actual layout, including padding.
    /// A missing layout or unsupported type is not treated as an empty range.
    fn interior_mutable_ranges(&self, ty: Ty<'tcx>, depth: usize) -> Option<Vec<Range<u64>>> {
        let caller = self.current_def_id();
        let env = crate::compat::typing_env_post_analysis(self.tcx, caller);
        if ty.is_freeze(self.tcx, env) {
            return Some(Vec::new());
        }
        if depth >= MAX_FIELD_DEPTH || !ty.is_sized(self.tcx, env) {
            return None;
        }

        let layout = mir_utils::layout_of_ty(self.tcx, caller, ty)?;
        let size = layout.size.bytes();
        if size == 0 {
            return Some(Vec::new());
        }
        let mut ranges = Vec::new();
        match ty.kind_ref() {
            TyKind::Adt(adt, _) if type_ids::is_unsafe_cell_type(adt.did()) => {
                ranges.push(0..size);
            }
            TyKind::Adt(adt, _) if adt.is_struct() => {
                for (index, field_ty) in self.aggregate_field_tys(ty).into_iter().enumerate() {
                    let offset = layout.fields.offset(index).bytes();
                    let fields = self.interior_mutable_ranges(field_ty, depth + 1)?;
                    ranges.extend(fields.into_iter().map(|r| offset + r.start..offset + r.end));
                }
            }
            TyKind::Tuple(fields) => {
                for (index, field_ty) in fields.iter().enumerate() {
                    let offset = layout.fields.offset(index).bytes();
                    let fields = self.interior_mutable_ranges(field_ty, depth + 1)?;
                    ranges.extend(fields.into_iter().map(|r| offset + r.start..offset + r.end));
                }
            }
            TyKind::Array(elem, length) => {
                let stride = self.known_size_of_ty(*elem)?;
                let elem_ranges = self.interior_mutable_ranges(*elem, depth + 1)?;
                if elem_ranges.as_slice() == [0..stride] {
                    ranges.push(0..size);
                } else if !elem_ranges.is_empty() {
                    // Avoid expanding a large array of alternating writable and
                    // frozen fields into a large number of solver assertions.
                    let count = length.try_to_target_usize(self.tcx)?;
                    if count.checked_mul(elem_ranges.len() as u64)? > MAX_INTERIOR_MUTABLE_RANGES {
                        return None;
                    }
                    for index in 0..count {
                        let offset = index * stride;
                        ranges.extend(elem_ranges.iter().map(|r| offset + r.start..offset + r.end));
                    }
                }
            }
            _ => return None,
        }
        ranges.sort_unstable_by_key(|range| range.start);
        let mut merged: Vec<Range<u64>> = Vec::new();
        for range in ranges {
            if let Some(last) = merged.last_mut().filter(|last| range.start <= last.end) {
                last.end = last.end.max(range.end);
            } else {
                merged.push(range);
            }
        }
        Some(merged)
    }

    /// Check this pointer's recorded read-only and shared-borrow restrictions.
    /// An unrestricted value passes even if its origin is unknown. A count from
    /// a memory operation counts pointee elements; a slice length is metadata.
    pub(crate) fn permits_write(
        &self,
        pointer: &VmValue<'tcx>,
        count: Option<&Int>,
        caller: DefId,
    ) -> Option<bool> {
        self.permits_write_as(pointer, None, count, caller)
    }

    pub(crate) fn permits_write_as(
        &self,
        pointer: &VmValue<'tcx>,
        element: Option<Ty<'tcx>>,
        count: Option<&Int>,
        caller: DefId,
    ) -> Option<bool> {
        use safety_tags::spec::Writable;
        let is_zero = |term: &Int| self.path_implies(&term.eq(&self.int(0)));
        if count.is_some_and(is_zero) {
            return Some(true);
        }
        let pointee = element.or_else(|| mir_utils::pointee_ty(pointer.ty));
        let layout_size = |ty| {
            mir_utils::layout_of_ty(self.tcx, caller, ty)
                .filter(|layout| layout.is_sized())
                .map(|layout| self.int(layout.size.bytes()))
        };
        let size = pointee.and_then(|ty| match ty.kind_ref() {
            TyKind::Slice(elem) => Some(self.len_from_value(pointer)? * layout_size(*elem)?),
            TyKind::Str => self.len_from_value(pointer),
            _ => layout_size(ty).map(|size| count.map_or_else(|| size.clone(), |n| n * &size)),
        });
        let scopes = pointer
            .facts
            .interior_mutability_scopes
            .iter()
            .map(|scope| {
                let ranges = scope.ranges.as_ref()?;
                let size = size.as_ref()?;
                let start = (&pointer.z3_term - &scope.base).simplify();
                let contained = ranges
                    .iter()
                    .map(|range| Writable::within(self, &start, size, range))
                    .collect::<Vec<_>>();
                let allowed = size.eq(self.int(0)) | Bool::or(&contained);
                if self.path_implies(&allowed) {
                    Some(true)
                } else {
                    self.path_implies(&allowed.not()).then_some(false)
                }
            });
        Writable::check(
            size.as_ref().is_some_and(is_zero),
            pointer.facts.read_only,
            scopes,
        )
    }

    /// The key of a bounded span. Unsized slices and strings also need their length.
    pub(crate) fn bounded_span(
        &self,
        value: &VmValue<'tcx>,
        ty: Ty<'tcx>,
    ) -> Option<AllocBoundFact<'tcx>> {
        let len = match ty.kind_ref() {
            TyKind::Slice(_) | TyKind::Str => Some(self.len_from_value(value)?),
            // A projection such as `I::Output` may be unsized, so its length,
            // when the value has one, is part of the span.
            TyKind::Alias(..) => self.len_from_value(value),
            _ => None,
        };
        Some(AllocBoundFact::Object {
            address: value.z3_term.clone(),
            ty,
            len,
        })
    }

    pub(crate) fn copy_memory_values(
        &mut self,
        source: &VmValue<'tcx>,
        target: &VmValue<'tcx>,
        count: &VmValue<'tcx>,
    ) {
        let concrete_count = count.z3_term.simplify().as_u64();
        if concrete_count == Some(0) {
            return;
        }
        if self
            .copy_whole_elements(source, target, &count.z3_term)
            .is_some()
        {
            return;
        }
        let received = self.track_copy(source, target);
        let Some(pointee_ty) = mir_utils::pointee_ty(target.ty) else {
            self.record_unsupported_effect("CopyMemory pointee type unavailable");
            return;
        };
        self.record_value_copy(source, target, pointee_ty, &count.z3_term);
        if let Some(provenance) = &target.provenance {
            self.invalidate_dropped_values(provenance, pointee_ty, concrete_count);
        }
        if self.copy_allocator_prefix(source, target, count, pointee_ty) {
            return;
        }
        let local_target = self
            .find_local_by_address(&target.z3_term)
            .is_some_and(|local| self.frame_body().local_decls[local].ty == pointee_ty);
        let inline_target =
            self.path_state
                .inline
                .arg_referents
                .iter()
                .enumerate()
                .any(|(i, referent)| {
                    referent.is_some()
                        && self
                            .local_value(Local::from_usize(i + 1))
                            .is_some_and(|value| value.z3_term == target.z3_term)
                });
        let allocated_target = target.provenance.as_ref().is_some_and(|prov| {
            let alloc = self.alloc(prov.alloc_id);
            alloc.element_ty.as_ty() == Some(pointee_ty)
                && match &alloc.kind {
                    AllocKind::Slice { .. } | AllocKind::External { .. } => true,
                    AllocKind::Object => prov.offset.simplify().as_u64() == Some(0),
                    _ => false,
                }
        });
        // A typed field can be a copy destination even when the allocation
        // stores its enclosing aggregate. Resolve the same path as a store.
        let field_target = concrete_count == Some(1)
            && !allocated_target
            && self.field_write_location(target, pointee_ty).is_some();
        let scratch_target_ty = target.provenance.as_ref().and_then(|prov| {
            let alloc = self.alloc(prov.alloc_id);
            let ty = alloc.element_ty.as_ty()?;
            match ty.kind_ref() {
                TyKind::Adt(def, args)
                    if type_ids::is_maybe_uninit_type(def.did())
                        && prov.offset.simplify().as_u64() == Some(0) =>
                {
                    args.first().and_then(|arg| arg.as_type())
                }
                _ => None,
            }
        });
        let scratch_target = scratch_target_ty.is_some();
        if !local_target && !inline_target && !allocated_target && !field_target && !scratch_target
        {
            self.record_unsupported_effect("CopyMemory target unavailable");
            return;
        }
        if concrete_count != Some(1) && target.provenance.is_none() {
            self.record_unsupported_effect("CopyMemory symbolic count without target provenance");
            return;
        }
        let source_value = self
            .find_local_by_address(&source.z3_term)
            .filter(|local| self.frame_body().local_decls[*local].ty == pointee_ty)
            .and_then(|local| self.local_value(local).cloned())
            .or_else(|| {
                source
                    .provenance
                    .as_ref()
                    .and_then(|prov| self.load_value(prov.alloc_id, pointee_ty, &[]).cloned())
            });
        let Some(initialized_base) = self.copy_source_base_initialized(
            source,
            source_value.as_ref(),
            pointee_ty,
            &count.z3_term,
        ) else {
            self.record_unsupported_effect("CopyMemory source initialization unavailable");
            return;
        };
        let bytes = self.access_bytes(source, Some(pointee_ty), count.z3_term.clone());
        let invalid = self.copied_invalid_ranges(source, &bytes);
        let source_initialized = initialized_base && invalid.is_empty();
        let mut copied = if concrete_count == Some(1) {
            source_value.unwrap_or_else(|| VmValue::new(Int::fresh_const("copy_value"), pointee_ty))
        } else {
            VmValue::new(Int::fresh_const("copy_value"), pointee_ty)
        };
        copied.facts.init = source_initialized;
        copied.facts.received |= received;
        copied.facts.read_by = None;
        if scratch_target {
            let alloc_id = target.provenance.as_ref().unwrap().alloc_id;
            self.forget_memory_values(alloc_id);
            if !source_initialized {
                self.content_mut(alloc_id).facts.inner_uninit = true;
            } else if concrete_count == Some(1) && scratch_target_ty == Some(pointee_ty) {
                // The buffer can later be moved out as a value.
                copied.facts.read_by = self.record_value_read(source, pointee_ty);
                self.store_value(alloc_id, pointee_ty, Vec::new(), copied);
                let facts = &mut self.content_mut(alloc_id).facts;
                facts.init = true;
                facts.inner_uninit = false;
                facts.written_pointee_ty = Some(pointee_ty);
            } else {
                self.content_mut(alloc_id).copied_prefix =
                    Some((pointee_ty, count.z3_term.clone()));
            }
            return;
        }
        if let Some(prov) = &target.provenance {
            self.forget_memory_values(prov.alloc_id);
        }
        self.mark_invalid_write(target, &copied, &count.z3_term);
        if concrete_count == Some(1) {
            self.write_through_pointer(target, Vec::new(), copied);
        }
        // An untyped copy may also copy uninitialized memory.
        if !initialized_base {
            self.mark_uninit_write(target, pointee_ty, &count.z3_term);
            return;
        }
        self.mark_init_write(target, pointee_ty, &count.z3_term);
        if !invalid.is_empty() {
            for range in invalid {
                let mut at = target.clone();
                at.z3_term = &target.z3_term + &range.start;
                if let Some(prov) = &mut at.provenance {
                    prov.offset = &prov.offset + &range.start;
                }
                self.mark_uninit_bytes(&at, pointee_ty, &(range.end - range.start));
            }
            return;
        }
        if let Some(prov) = &target.provenance
            && matches!(self.alloc(prov.alloc_id).kind, AllocKind::External { .. })
            && prov.offset.simplify().as_u64() == Some(0)
        {
            self.content_mut(prov.alloc_id).copied_prefix =
                Some((pointee_ty, count.z3_term.clone()));
        }
    }

    /// Initialization before accounting for invalidated byte ranges.
    fn copy_source_base_initialized(
        &self,
        source: &VmValue<'tcx>,
        value: Option<&VmValue<'tcx>>,
        ty: Ty<'tcx>,
        count: &Int,
    ) -> Option<bool> {
        let value_init = value.is_some_and(|value| value.facts.init);
        let Some(prov) = &source.provenance else {
            return value_init.then_some(true);
        };
        let facts = &self.content(prov.alloc_id).facts;
        let single = count.simplify().as_u64() == Some(1);
        if single && value_init || self.initialized_prefix_covers(prov, ty, count) {
            return Some(true);
        }
        let Some(slot_ty) = self.alloc(prov.alloc_id).element_ty.as_ty().filter(|slot| {
            matches!(slot.kind_ref(), TyKind::Adt(def, _) if type_ids::is_maybe_uninit_type(def.did()))
        }) else {
            return Some(facts.init);
        };
        if facts.inner_uninit || crate::def_ids::strips_to_maybe_uninit(ty) {
            return Some(false);
        }
        // `MaybeUninit::new` stores its payload in the `ManuallyDrop` field.
        let layout = self.maybe_uninit_layout(slot_ty)?;
        let payload = self.load_value(prov.alloc_id, slot_ty, &layout.path[..1])?;
        (single
            && prov.offset.simplify().as_u64() == Some(0)
            && payload.facts.init
            && payload.ty == layout.wrapper
            && layout.inner == ty)
            .then_some(true)
    }

    /// `count` values of `ty` as elements that are not arrays themselves.
    fn array_elements(&self, mut ty: Ty<'tcx>, mut count: Int) -> (Ty<'tcx>, Int) {
        while let TyKind::Array(element, len) = ty.kind_ref() {
            count = Int::mul(&[&count, &self.const_len_term(len)]);
            ty = *element;
        }
        (ty, count)
    }

    /// Check a typed access against a guaranteed initialized prefix. Matching
    /// element types avoids treating padding in initialized values as initialized bytes.
    /// An array is as many elements as its length on both sides.
    pub(crate) fn initialized_prefix_covers(
        &self,
        prov: &Provenance,
        ty: Ty<'tcx>,
        count: &Int,
    ) -> bool {
        let Some((prefix_ty, len)) = &self.content(prov.alloc_id).copied_prefix else {
            return false;
        };
        let (prefix_ty, len) = &self.array_elements(*prefix_ty, len.clone());
        let (ty, count) = &self.array_elements(ty, count.clone());
        if prefix_ty != ty {
            return false;
        }
        let ty = *ty;
        let stride = self.size_sym_read(ty).simplify();
        let offset = prov.offset.simplify();
        // The allocator-copy summary can describe a byte count derived from
        // a typed copy. Its legacy base-only rule does not track padding at
        // interior offsets.
        if offset.as_u64() != Some(0)
            && matches!(self.alloc(prov.alloc_id).kind, AllocKind::Allocator { .. })
        {
            return false;
        }
        let index = if offset.as_u64() == Some(0) {
            self.int(0)
        } else if stride.as_u64() == Some(1) {
            offset
        } else if let (Some(bytes), Some(width)) = (offset.as_u64(), stride.as_u64()) {
            if width == 0 || bytes % width != 0 {
                return false;
            }
            self.int(bytes / width)
        } else if let Some(OffsetKind::Element {
            index,
            stride: recorded,
        }) = &prov.offset_kind
            && recorded.simplify() == stride
            && (index * &stride).simplify() == offset
        {
            // Field projections may change the actual byte offset. Only use
            // the index hint when it describes that same address.
            index.clone()
        } else {
            // A MIR reborrow can carry a symbolic byte offset without an
            // element index. Check alignment and containment directly.
            if !stride.as_u64().is_some_and(|width| width > 0) {
                return false;
            }
            return self.path_implies(&safety_tags::spec::Init::check_at_byte(
                self,
                len,
                &offset,
                count,
                &stride,
                &offset.rem(&stride),
            ));
        };
        self.path_implies(&safety_tags::spec::Init::check_prefix(
            self, len, &index, count,
        ))
    }

    /// Copy a prefix into raw allocator storage without initializing spare capacity.
    /// Snapshot the source before invalidating the destination, including for `ptr::copy`.
    fn copy_allocator_prefix(
        &mut self,
        source: &VmValue<'tcx>,
        target: &VmValue<'tcx>,
        count: &VmValue<'tcx>,
        ty: Ty<'tcx>,
    ) -> bool {
        let Some((src, dst)) = source.provenance.as_ref().zip(target.provenance.as_ref()) else {
            return false;
        };
        if !matches!(self.alloc(dst.alloc_id).kind, AllocKind::Allocator { .. })
            || src.offset.simplify().as_u64() != Some(0)
            || dst.offset.simplify().as_u64() != Some(0)
        {
            return false;
        }
        let bytes = Int::mul(&[&count.z3_term, &self.size_sym(ty)]);
        let snapshot = self.content(src.alloc_id).clone();
        let source_ty = self.alloc(src.alloc_id).element_ty.clone();
        let initialized = if let Some((elem, len)) = &snapshot.copied_prefix {
            let available = Int::mul(&[len, &self.size_sym(*elem)]);
            Some(bytes.le(&available).ite(&bytes, &available))
        } else if snapshot.facts.init
            && !snapshot.facts.may_be_uninit()
            && !snapshot.facts.inner_uninit
            && !source_ty
                .as_ty()
                .is_some_and(crate::def_ids::strips_to_maybe_uninit)
        {
            Some(bytes.clone())
        } else {
            None
        };
        let values = snapshot
            .values
            .into_iter()
            .filter(|((view, _), _)| {
                self.known_size_of_ty(*view)
                    .is_some_and(|size| self.path_implies(&self.int(size).le(&bytes)))
            })
            .collect();
        let indexed = source_ty
            .as_ty()
            .map(|elem| {
                let stride = self.size_sym(elem);
                snapshot
                    .indexed_elements
                    .into_iter()
                    .filter(|(index, _)| {
                        let end = Int::mul(&[&(index + 1_u64), &stride]);
                        self.path_implies(&end.le(&bytes))
                    })
                    .collect()
            })
            .unwrap_or_default();
        let byte_values: Vec<_> = snapshot
            .byte_written
            .into_iter()
            .filter_map(|offset| {
                let end = self.int(offset as u64 + 1);
                self.path_implies(&end.le(&bytes)).then(|| {
                    (
                        offset,
                        self.byte_read(src.alloc_id, &self.int(offset as u64)),
                    )
                })
            })
            .collect();
        self.forget_memory_values(dst.alloc_id);
        self.alloc_mut(dst.alloc_id).element_ty = source_ty;
        let byte_ty = self.tcx.types.u8;
        let content = self.content_mut(dst.alloc_id);
        content.facts.init = false;
        content.values = values;
        content.indexed_elements = indexed;
        for (offset, value) in byte_values {
            self.byte_write(dst.alloc_id, &self.int(offset as u64), &value);
        }
        self.content_mut(dst.alloc_id).copied_prefix = initialized.map(|len| (byte_ty, len));
        true
    }

    /// Invalidate every view of the same backing storage in one pass.
    fn for_each_content_view(
        &mut self,
        id: AllocId,
        mut visit: impl FnMut(&mut MemoryContent<'tcx>),
    ) {
        let root = self.root_alloc(id);
        for view in (0..self.path_state.mem_units.len()).map(AllocId) {
            if self.root_alloc(view) == root {
                visit(self.content_mut(view));
            }
        }
    }

    pub(crate) fn forget_memory_values(&mut self, id: AllocId) {
        let root = self.root_alloc(id);
        self.content_mut(root).dropped_values.clear();
        self.for_each_content_view(root, |content| content.forget_values());
    }

    /// Forget content facts for the backing storage and every view of it.
    /// Allocation metadata, such as liveness and extent, survives the loop.
    pub(super) fn forget_loop_buffer(&mut self, id: AllocId) {
        self.for_each_content_view(id, |content| {
            content.forget_values();
            content.facts = Default::default();
            content.dropped_values.clear();
        });
    }

    /// Check initialization of an indexed read using the same typed prefix
    /// rule as ordinary Init obligations.
    pub(super) fn loop_buffer_read_is_initialized(
        &self,
        buffer: Local,
        index: Local,
        element: Ty<'tcx>,
    ) -> bool {
        let Some(value) = self.local_value(buffer) else {
            return false;
        };
        let Some(length) = self.len_from_value(value) else {
            return false;
        };
        let Some(prov) = &value.provenance else {
            return false;
        };
        let (root, offset) = self.storage_location(prov.alloc_id, &prov.offset);
        let Some(index) = self.local_value(index).map(|value| &value.z3_term) else {
            return false;
        };
        if offset.as_u64() != Some(0) || !self.path_implies(&index.lt(&length)) {
            return false;
        }
        let stride = self.size_sym_read(element);
        let projected = Provenance {
            alloc_id: root,
            offset: index * &stride,
            offset_kind: Some(OffsetKind::Element {
                index: index.clone(),
                stride,
            }),
        };
        self.initialized_prefix_covers(&projected, element, &self.int(1))
    }

    /// Transfer the typed initialization guarantee across one indexed store.
    /// A store may extend an adjacent prefix or shorten it at the written index.
    pub(super) fn update_loop_initialized_prefix(
        &mut self,
        buffer: Local,
        index: Local,
        element: Ty<'tcx>,
        initialized: bool,
    ) -> bool {
        let Some(value) = self.local_value(buffer) else {
            return false;
        };
        let Some(length) = self.len_from_value(value) else {
            return false;
        };
        let Some(prov) = value.provenance.as_ref() else {
            return false;
        };
        let (root, offset) = self.storage_location(prov.alloc_id, &prov.offset);
        let Some(index) = self.local_value(index).map(|value| value.z3_term.clone()) else {
            return false;
        };
        let zero = self.int(0);
        if offset.as_u64() != Some(0)
            || !self.path_implies(&Bool::and(&[&index.ge(&zero), &index.lt(&length)]))
        {
            return false;
        }
        let prefix = self
            .content(root)
            .copied_prefix
            .as_ref()
            .filter(|(ty, _)| *ty == element)
            .map_or(zero, |(_, count)| count.clone());
        let next = if initialized {
            let extended = &prefix + self.int(1);
            index.eq(&prefix).ite(&extended, &prefix)
        } else {
            index.lt(&prefix).ite(&index, &prefix)
        };

        self.forget_loop_buffer(root);
        self.content_mut(root).copied_prefix = Some((element, next));
        true
    }

    /// Snapshot a proved prefix before a call updates the buffer's memory model.
    pub(crate) fn loop_prefix_snapshot(&self, buffer: Local, element: Ty<'tcx>) -> Option<Int> {
        let value = self.local_value(buffer)?;
        let prov = value.provenance.as_ref()?;
        let (root, offset) = self.storage_location(prov.alloc_id, &prov.offset);
        if offset.as_u64() != Some(0) {
            return None;
        }
        Some(
            self.content(root)
                .copied_prefix
                .as_ref()
                .filter(|(ty, _)| *ty == element)
                .map_or_else(|| self.int(0), |(_, count)| count.clone()),
        )
    }

    /// Extend a proved prefix when a completed write returns a reference to
    /// the next element in the same buffer.
    pub(crate) fn advance_loop_initialized_prefix_at(
        &mut self,
        buffer: Local,
        written: &VmValue<'tcx>,
        element: Ty<'tcx>,
        prefix: &Int,
    ) -> bool {
        let Some(buffer_value) = self.local_value(buffer) else {
            return false;
        };
        let Some(length) = self.len_from_value(buffer_value) else {
            return false;
        };
        let Some(buffer_prov) = buffer_value.provenance.as_ref() else {
            return false;
        };
        let (root, buffer_offset) =
            self.storage_location(buffer_prov.alloc_id, &buffer_prov.offset);
        if !matches!(written.ty.kind_ref(), TyKind::Ref(_, inner, Mutability::Mut) | TyKind::RawPtr(inner, Mutability::Mut) if *inner == element)
        {
            return false;
        }
        let Some(result_prov) = written.provenance.as_ref() else {
            return false;
        };
        let (written_root, written_offset) =
            self.storage_location(result_prov.alloc_id, &result_prov.offset);
        let stride = self.size_sym_read(element);
        if root != written_root
            || buffer_offset.as_u64() != Some(0)
            || !stride.as_u64().is_some_and(|bytes| bytes > 0)
        {
            return false;
        }
        if !self.path_implies(&(prefix.lt(&length) & written_offset.eq(&(prefix * &stride)))) {
            return false;
        }
        self.forget_loop_buffer(root);
        self.content_mut(root).copied_prefix = Some((element, prefix + self.int(1)));
        true
    }

    /// `count` possibly uninitialized values of `value_ty` written through
    /// `pointer` may leave the pointee uninitialized in every view of its
    /// storage, and in other raw storage that they may overlap, unless that
    /// location is declared `MaybeUninit`: the storage element type is, or a
    /// `MaybeUninit` field is written through a pointer of the storage element
    /// type.
    pub(crate) fn mark_uninit_write(
        &mut self,
        pointer: &VmValue<'tcx>,
        value_ty: Ty<'tcx>,
        count: &Int,
    ) {
        let written = Int::mul(&[count, &self.size_sym(value_ty)]);
        self.mark_uninit_bytes(pointer, value_ty, &written);
    }

    fn mark_uninit_bytes(&mut self, pointer: &VmValue<'tcx>, value_ty: Ty<'tcx>, written: &Int) {
        for id in self.prepare_write_views(pointer, written) {
            let mut storage_ty = self.alloc(id).element_ty.as_ty();
            while let Some(TyKind::Array(inner, _)) = storage_ty.map(|ty| ty.kind_ref()) {
                storage_ty = Some(*inner);
            }
            let declared_maybe_uninit = storage_ty.is_some_and(|ty| {
                crate::def_ids::strips_to_maybe_uninit(ty)
                    || (crate::def_ids::strips_to_maybe_uninit(value_ty)
                        && mir_utils::pointee_ty(pointer.ty) == Some(ty))
            });
            let permits_uninit = self.alloc(id).element_ty.as_ty().is_some_and(|ty| {
                self.uninit_allowed_in(ty, &(&pointer.z3_term - &self.alloc(id).base), written)
            });
            if !declared_maybe_uninit && !permits_uninit {
                self.invalidate_written_range(id, pointer, written);
            }
        }
    }

    /// Restore the written range when its values are valid for the storage type.
    /// An invalidation of unknown extent requires a complete overwrite.
    pub(crate) fn mark_init_write(
        &mut self,
        pointer: &VmValue<'tcx>,
        value_ty: Ty<'tcx>,
        count: &Int,
    ) {
        let Some(root) = pointer.provenance_alloc_id().map(|id| self.root_alloc(id)) else {
            return;
        };
        let written = Int::mul(&[count, &self.size_sym(value_ty)]);
        for id in (0..self.path_state.mem_units.len()).map(AllocId) {
            if self.root_alloc(id) == root
                && self.stays_valid(id, pointer, Some(value_ty), None, count)
            {
                self.restore_written_range(id, pointer, &written);
            }
        }
        let Some(alloc_id) = pointer.provenance_alloc_id().filter(|&id| {
            self.content(id).facts.may_be_uninit()
                && self.stays_valid(id, pointer, Some(value_ty), None, count)
        }) else {
            return;
        };
        let regions = match (&self.alloc(alloc_id).kind, &self.alloc(alloc_id).element_ty) {
            (AllocKind::Object, _) => vec![(
                self.alloc(alloc_id).base.clone(),
                self.allocation_size(alloc_id).clone(),
            )],
            (AllocKind::External { .. }, _) => self.bounded_regions(alloc_id),
            _ => Vec::new(),
        };
        let covered = regions.iter().all(|(address, size)| {
            self.path_implies(&address.eq(&pointer.z3_term))
                && self.path_implies(&size.le(&written))
        });
        if regions.is_empty() || !covered {
            return;
        }
        for id in (0..self.path_state.mem_units.len()).map(AllocId) {
            if id == alloc_id || self.root_alloc(id) == alloc_id {
                self.content_mut(id).facts.invalidated.clear();
            }
        }
    }

    /// Collect all views reached by a write. Other caller-provided roots
    /// may alias the destination, but cannot reuse its precise update.
    fn prepare_write_views(&mut self, pointer: &VmValue<'tcx>, bytes: &Int) -> Vec<AllocId> {
        let Some(written) = pointer.provenance_alloc_id().map(|id| self.root_alloc(id)) else {
            return Vec::new();
        };
        let ids = (0..self.path_state.mem_units.len()).map(AllocId);
        let mut roots = vec![written];
        for id in ids.clone() {
            if id != written
                && self.alloc(id).parent.is_none()
                && self.raw_write_may_reach(pointer, written, bytes, id)
            {
                roots.push(id);
            }
        }
        let mut views = Vec::new();
        for id in ids {
            let root = self.root_alloc(id);
            if roots.contains(&root) {
                if root != written {
                    // A possible alias invalidates cached values and cast views.
                    // Initialization is tracked separately by the write validity rules.
                    let content = self.content_mut(id);
                    content.invalidate_value_views();
                    content.typed_facts.clear();
                }
                views.push(id);
            }
        }
        views
    }

    /// Two raw pointers from the caller can point to the same memory, so
    /// `bytes` written through `pointer` into `root` may also change the ranges
    /// that contracts allow the function to access in `other`.
    fn raw_write_may_reach(
        &mut self,
        pointer: &VmValue<'tcx>,
        root: AllocId,
        bytes: &Int,
        other: AllocId,
    ) -> bool {
        if [root, other]
            .iter()
            .any(|&id| !matches!(self.alloc(id).kind, AllocKind::External { .. }))
        {
            return false;
        }
        let regions = self.bounded_regions(other);
        regions.is_empty()
            || regions.iter().any(|(address, size)| {
                let solver = Solver::new();
                self.assert_overlap_query(&solver);
                solver.assert(
                    NonOverlap::check_regions(self, &pointer.z3_term, bytes, address, size).not(),
                );
                crate::solver::check(&solver) != SatResult::Unsat
            })
    }

    /// The address and byte size of each bound recorded on an allocation.
    fn bounded_regions(&mut self, alloc_id: AllocId) -> Vec<(Int, Int)> {
        let bounds = self.alloc(alloc_id).bounds.clone();
        bounds
            .into_iter()
            .map(|bound| match bound {
                AllocBoundFact::Bytes { address, size } => (address, size),
                AllocBoundFact::Object { address, ty, len } => {
                    let len = len.unwrap_or_else(|| self.int(1));
                    (address, Int::mul(&[&len, &self.size_sym(ty)]))
                }
            })
            .collect()
    }

    pub(crate) fn swap_memory_values(
        &mut self,
        left: &VmValue<'tcx>,
        right: &VmValue<'tcx>,
    ) -> bool {
        self.track_copy(left, right);
        self.track_copy(right, left);
        if let Some(ty) = mir_utils::pointee_ty(left.ty) {
            self.record_value_swap(left, right, ty);
        }
        if [left, right].iter().any(|pointer| {
            pointer
                .provenance_alloc_id()
                .is_some_and(|id| self.content(id).facts.may_be_uninit())
        }) {
            return false;
        }
        if let Some((left_local, right_local)) = self
            .find_local_by_address(&left.z3_term)
            .zip(self.find_local_by_address(&right.z3_term))
        {
            let ty = self.frame_body().local_decls[left_local].ty;
            if left_local != right_local
                && ty == self.frame_body().local_decls[right_local].ty
                && matches!(ty.kind_ref(), TyKind::Int(_) | TyKind::Uint(_))
                && let Some((left_value, right_value)) = self
                    .local_value(left_local)
                    .cloned()
                    .zip(self.local_value(right_local).cloned())
            {
                self.set_local(left_local, right_value);
                self.set_local(right_local, left_value);
                return true;
            }
        }
        let Some((left_prov, right_prov)) = left.provenance.as_ref().zip(right.provenance.as_ref())
        else {
            return false;
        };
        let Some(ty) = mir_utils::pointee_ty(left.ty) else {
            return false;
        };
        if mir_utils::pointee_ty(right.ty) != Some(ty) {
            return false;
        }
        for id in [left_prov.alloc_id, right_prov.alloc_id] {
            let root = self.root_alloc(id);
            let alloc = self.alloc(id);
            if alloc.element_ty.as_ty() != Some(ty)
                && self.alloc(root).element_ty.as_ty() != Some(ty)
            {
                return false;
            }
            if !self.content(id).facts.init && !self.content(root).facts.init {
                return false;
            }
        }
        self.forget_memory_values(left_prov.alloc_id);
        self.forget_memory_values(right_prov.alloc_id);
        for pointer in [left, right] {
            let value = VmValue::new(Int::fresh_const("swap_value"), ty);
            self.mark_invalid_write(pointer, &value, &self.int(1));
        }
        true
    }

    pub(crate) fn clear_write_evidence(&mut self, id: AllocId) {
        self.for_each_content_view(id, |content| content.clear_write_evidence());
    }

    pub(crate) fn write_provenance_allocation(
        &mut self,
        pointer: &VmValue<'tcx>,
        value: VmValue<'tcx>,
    ) -> bool {
        let mut pointer = pointer.clone();
        if let Some(prov) = &mut pointer.provenance {
            let (root, offset) = self.storage_location(prov.alloc_id, &prov.offset);
            if root != prov.alloc_id {
                prov.alloc_id = root;
                prov.offset = offset;
                prov.offset_kind = None;
            }
        }
        let pointer = &pointer;
        if self.write_integer_subobject(pointer, &value) {
            return true;
        }
        if self.write_indexed_allocation(pointer, value.clone()) {
            return true;
        }
        if self.write_field_allocation(pointer, value.clone()) {
            return true;
        }
        self.write_reinterpreted_integer_allocation(pointer, value)
    }

    fn field_location_in_type(
        &self,
        mut ty: Ty<'tcx>,
        fields: &[usize],
    ) -> Option<(Ty<'tcx>, u64)> {
        let mut offset = 0u64;
        for &field in fields {
            let (field_ty, field_offset) = match ty.kind_ref() {
                TyKind::Array(inner, length) => {
                    if field as u64 >= length.try_to_target_usize(self.tcx)? {
                        return None;
                    }
                    (
                        *inner,
                        (field as u64).checked_mul(self.known_size_of_ty(*inner)?)?,
                    )
                }
                _ => (
                    *self.aggregate_field_tys(ty).get(field)?,
                    self.field_offset_in_bytes(ty, field)?,
                ),
            };
            offset = offset.checked_add(field_offset)?;
            ty = field_ty;
        }
        Some((ty, offset))
    }

    /// A cast aggregate store may cover several integer elements. Only
    /// serialize complete, non-overlapping field layouts without padding.
    pub(super) fn write_integer_fields(
        &mut self,
        pointer: &VmValue<'tcx>,
        ty: Ty<'tcx>,
        fields: &[(Vec<usize>, VmValue<'tcx>)],
        initialized: bool,
    ) -> bool {
        let Some(prov) = &pointer.provenance else {
            return false;
        };
        let (id, offset) = self.storage_location(prov.alloc_id, &prov.offset);
        let Some(root) = self.alloc(id).element_ty.as_ty() else {
            return false;
        };
        if !root.is_integral() || mir_utils::pointee_ty(pointer.ty) != Some(ty) {
            return false;
        }
        let mut parts = Vec::new();
        for (path, field) in fields {
            if field.ty.is_integral()
                && let Some((actual, start)) = self.field_location_in_type(ty, path)
                && actual == field.ty
            {
                parts.push((start, field));
            }
        }
        parts.sort_unstable_by_key(|&(start, _)| start);
        let covered = parts.iter().try_fold(0u64, |end, &(start, field)| {
            (start == end).then_some(())?;
            end.checked_add(self.known_size_of_ty(field.ty)?)
        });
        if initialized
            && let Some(width) = covered
            && width != 0
            && width <= MAX_BYTE_STORES
            && self.known_size_of_ty(ty) == Some(width)
            && self.write_integer_range(id, &offset, width, &parts)
        {
            // The type applies only at the written address, never to the entire buffer.
            self.content_mut(prov.alloc_id)
                .typed_facts
                .insert((prov.offset.clone(), ty));
            return true;
        }
        // An unmodeled cast store must not leave earlier element values readable.
        self.forget_memory_values(id);
        offset.as_u64() != Some(0)
    }

    fn write_integer_subobject(&mut self, pointer: &VmValue<'tcx>, value: &VmValue<'tcx>) -> bool {
        let Some(prov) = &pointer.provenance else {
            return false;
        };
        if mir_utils::pointee_ty(pointer.ty) != Some(value.ty) || !value.ty.is_integral() {
            return false;
        }
        let Some(width) = self.known_size_of_ty(value.ty) else {
            return false;
        };
        let id = prov.alloc_id;
        if self.alloc(id).element_ty.as_ty() == Some(value.ty)
            && self.path_implies(&prov.offset.modulo(&self.int(width)).eq(self.int(0)))
        {
            return false;
        }
        if !self
            .alloc(id)
            .element_ty
            .as_ty()
            .is_some_and(|ty| ty.is_integral())
            || (self.alloc(id).slice_len().is_none()
                && !matches!(self.alloc(id).kind, AllocKind::Object))
        {
            return false;
        }
        if !value.facts.init || !self.write_integer_range(id, &prov.offset, width, &[(0, value)]) {
            self.content_mut(id).invalidate_value_views();
        }
        true
    }

    /// Reconstruct each overlapping integer once, keeping untouched boundary bytes.
    fn write_integer_range(
        &mut self,
        id: AllocId,
        offset: &Int,
        width: u64,
        parts: &[(u64, &VmValue<'tcx>)],
    ) -> bool {
        let Some(root) = self.alloc(id).element_ty.as_ty() else {
            return false;
        };
        let indexed = self.alloc(id).slice_len().is_some();
        if !indexed && !matches!(self.alloc(id).kind, AllocKind::Object) {
            return false;
        }
        let Some(storage) = self.integer_layout(root) else {
            return false;
        };
        let size = u64::from(storage.bits) / 8;
        let store = |state: &mut Self| {
            for &(start, field) in parts {
                state.write_integer_bytes(id, &(offset + state.int(start)), field);
            }
        };
        let stride = self.int(size);
        let within = offset.modulo(&stride).simplify();
        let first = offset.div(&stride).simplify();
        let count = within
            .as_u64()
            .map(|start| (start + width).div_ceil(size))
            .or_else(|| {
                self.path_implies(&(&within + self.int(width)).le(&stride))
                    .then_some(1)
            });
        if !indexed && (count != Some(1) || !self.path_implies(&first.eq(self.int(0)))) {
            return false;
        }
        let Some(count) = count else {
            // The exact number of elements is unknown, but the byte store
            // still has a precise symbolic address and width.
            let last = (offset + self.int(width - 1)).div(&stride);
            self.content_mut(id).values.clear();
            self.invalidate_element_range(id, &first, &(last + self.int(1)));
            store(self);
            return true;
        };
        let end = &first + self.int(count);
        for n in 0..count {
            if n != 0 && n + 1 != count {
                continue;
            }
            let index = (&first + self.int(n)).simplify();
            let old = if indexed {
                self.read_resolved_element(id, index.clone(), root)
            } else {
                self.load_value(id, root, &[]).cloned()
            };
            if let Some(old) = old.filter(|old| old.ty == root && old.facts.init) {
                self.write_integer_bytes(id, &(&index * &stride), &old);
            }
        }
        store(self);
        // Keep initializers outside a concrete write. A repeat is safe
        // only if each changed element has an explicit replacement.
        let range = first.as_u64().zip(end.simplify().as_u64());
        self.content_mut(id).values.retain(|(ty, path), _| {
            let Some((start, stop)) = range else {
                return false;
            };
            matches!(ty.kind_ref(), TyKind::Array(inner, _) if *inner == root)
                && matches!(path.as_slice(), [i] if !(start..stop).contains(&(*i as u64)))
        });
        self.invalidate_element_range(id, &first, &end);
        for n in 0..count {
            let index = (&first + self.int(n)).simplify();
            if let Some(term) = self.term_from_bytes(id, &(&index * &stride), root) {
                let mut updated = VmValue::new(term, root);
                updated.facts.init = true;
                if indexed {
                    self.content_mut(id).indexed_elements.push((index, updated));
                } else {
                    self.store_value(id, root, Vec::new(), updated);
                }
            } else {
                self.content_mut(id)
                    .values
                    .retain(|(_, path), _| path.as_slice() != [ARRAY_INDEX_MAX]);
            }
        }
        true
    }

    /// A typed whole-object write through a cast pointer replaces the start of
    /// an integer buffer while keeping its original allocation element type.
    fn write_reinterpreted_integer_allocation(
        &mut self,
        pointer: &VmValue<'tcx>,
        value: VmValue<'tcx>,
    ) -> bool {
        let Some(prov) = pointer.provenance.as_ref() else {
            return false;
        };
        if prov.offset.simplify().as_u64() != Some(0)
            || mir_utils::pointee_ty(pointer.ty) != Some(value.ty)
            || !value.facts.init
            || !(self.alloc(prov.alloc_id).slice_len().is_some()
                || self.alloc(prov.alloc_id).is_raw_storage())
            || !self
                .alloc(prov.alloc_id)
                .element_ty
                .as_ty()
                .is_some_and(|ty| {
                    ty != value.ty && matches!(ty.kind_ref(), TyKind::Int(_) | TyKind::Uint(_))
                })
        {
            return false;
        }
        self.clear_write_evidence(prov.alloc_id);
        let written_ty = value.ty;
        let local_allocation =
            matches!(self.alloc(prov.alloc_id).kind, AllocKind::Allocator { .. });
        if local_allocation {
            self.alloc_mut(prov.alloc_id).element_ty = ElementTy::Typed(written_ty);
        }
        let content = self.content_mut(prov.alloc_id);
        content.invalidate_value_views();
        self.store_value(prov.alloc_id, value.ty, Vec::new(), value);
        if local_allocation {
            self.content_mut(prov.alloc_id).facts.written_pointee_ty = Some(written_ty);
        }
        true
    }

    pub(crate) fn invalidate_provenance_allocation(&mut self, pointer: &VmValue<'tcx>) {
        let Some(provenance) = pointer.provenance.as_ref() else {
            return;
        };
        let alloc_id = provenance.alloc_id;
        if !self
            .path_state
            .current_frame
            .local_alloc
            .values()
            .any(|id| *id == alloc_id)
        {
            return;
        }
        self.clear_write_evidence(alloc_id);
        let content = self.content_mut(alloc_id);
        content.copied_prefix = None;
        content.invalidate_value_views();
    }

    fn local_storage_ty(&self, alloc_id: AllocId) -> Option<Ty<'tcx>> {
        self.local_allocations().find_map(|(local, id)| {
            (id == alloc_id).then(|| self.frame_body().local_decls[local].ty)
        })
    }

    fn field_write_location(
        &self,
        pointer: &VmValue<'tcx>,
        pointee_ty: Ty<'tcx>,
    ) -> Option<(Ty<'tcx>, Vec<usize>)> {
        let provenance = pointer.provenance.as_ref()?;
        let offset = provenance.offset.simplify().as_u64()?;
        let root_ty = self
            .local_storage_ty(provenance.alloc_id)
            .or_else(|| self.alloc(provenance.alloc_id).element_ty.as_ty())?;
        let path = self.field_path_at_offset(root_ty, offset, pointee_ty, false)?;
        Some((root_ty, path))
    }

    fn write_field_allocation(&mut self, pointer: &VmValue<'tcx>, value: VmValue<'tcx>) -> bool {
        let Some(provenance) = pointer.provenance.as_ref() else {
            return false;
        };
        let pointee_ty = value.ty;
        if mir_utils::pointee_ty(pointer.ty) != Some(pointee_ty) {
            return false;
        }
        let Some((root_ty, path)) = self.field_write_location(pointer, pointee_ty) else {
            return false;
        };
        self.clear_write_evidence(provenance.alloc_id);
        self.content_mut(provenance.alloc_id)
            .values
            .retain(|(ty, stored_path), _| {
                *ty == root_ty && !stored_path.starts_with(&path) && !path.starts_with(stored_path)
            });
        if matches!(pointee_ty.kind_ref(), TyKind::Uint(UintTy::U8)) {
            self.byte_write(provenance.alloc_id, &provenance.offset, &value.z3_term);
        } else {
            let content = self.content_mut(provenance.alloc_id);
            content.clear_byte_writes();
        }
        let aliases = self
            .path_state
            .current_frame
            .local_alloc
            .keys()
            .copied()
            .filter(|local| {
                let local_ty = self.frame_body().local_decls[*local].ty;
                matches!(local_ty.kind_ref(), TyKind::Ref(..) | TyKind::RawPtr(..))
                    && mir_utils::pointee_ty(local_ty) == Some(root_ty)
                    && self
                        .local_value(*local)
                        .and_then(|value| value.provenance_alloc_id())
                        == Some(provenance.alloc_id)
            })
            .collect::<Vec<_>>();
        self.store_value(provenance.alloc_id, root_ty, path.clone(), value.clone());
        for local in aliases {
            self.write_local_path(local, path.clone(), value.clone());
        }
        true
    }

    pub(crate) fn read_field_allocation(
        &self,
        pointer: &VmValue<'tcx>,
        pointee_ty: Ty<'tcx>,
    ) -> Option<VmValue<'tcx>> {
        let provenance = pointer.provenance.as_ref()?;
        let (alloc_id, offset) = self.storage_location(provenance.alloc_id, &provenance.offset);
        let offset = offset.as_u64()?;
        let owner_ty = self.local_storage_ty(alloc_id);
        let element_ty = self.alloc(alloc_id).element_ty.as_ty();
        if let Some(value) = owner_ty
            .or(element_ty)
            .and_then(|root_ty| self.read_field_at(alloc_id, root_ty, offset, pointee_ty))
        {
            return Some(value);
        }
        // A reference cast from a raw pointer slot to NonNull<T> reads the
        // stored pointer bits, with their original provenance and facts.
        if let TyKind::Adt(adt, args) = pointee_ty.kind_ref()
            && type_ids::is_std_nonnull(adt.did())
            && let Some(root_ty) = owner_ty.or(element_ty)
            && let Some(element) = args.types().next()
            && let Some(mut value) =
                [Mutability::Not, Mutability::Mut]
                    .into_iter()
                    .find_map(|mutability| {
                        let raw = Ty::new_ptr(self.tcx, element, mutability);
                        self.read_field_at(alloc_id, root_ty, offset, raw)
                    })
        {
            value.ty = pointee_ty;
            return Some(value);
        }
        // An array owned by another frame, such as a caller's array read by an
        // inlined callee, stores its elements under its declared array type.
        if owner_ty.is_none()
            && !self.content(alloc_id).indexed_elements_modified
            && let Some(element_ty) = element_ty
            && let Some(size) = self.known_size_of_ty(element_ty)
            && size != 0
            && let Some(view_ty) = self.array_view_ty(alloc_id, element_ty, offset / size)
        {
            return self.read_field_at(alloc_id, view_ty, offset, pointee_ty);
        }
        None
    }

    /// Read the value of type `pointee_ty` at `offset` of an allocation viewed as `root_ty`.
    fn read_field_at(
        &self,
        alloc_id: AllocId,
        root_ty: Ty<'tcx>,
        offset: u64,
        pointee_ty: Ty<'tcx>,
    ) -> Option<VmValue<'tcx>> {
        let path = if offset == 0 && root_ty == pointee_ty {
            Vec::new()
        } else {
            self.field_path_at_offset(root_ty, offset, pointee_ty, true)?
        };
        self.load_value(alloc_id, root_ty, &path)
            .filter(|value| value.ty == pointee_ty)
            .cloned()
            .or_else(|| self.load_transparent_field(alloc_id, root_ty, &path, pointee_ty))
    }

    /// Read a field represented by the stored scalar of its transparent wrapper.
    pub(super) fn load_transparent_field(
        &self,
        alloc_id: AllocId,
        root_ty: Ty<'tcx>,
        path: &[usize],
        field_ty: Ty<'tcx>,
    ) -> Option<VmValue<'tcx>> {
        (0..path.len()).rev().find_map(|prefix_len| {
            let stored = self.load_value(alloc_id, root_ty, &path[..prefix_len])?;
            let mut ty = stored.ty;
            for &field_index in &path[prefix_len..] {
                let (index, inner) = self.transparent_field(ty)?;
                if index != field_index {
                    return None;
                }
                ty = inner;
            }
            (ty == field_ty).then(|| {
                let mut value = stored.clone();
                value.ty = field_ty;
                value
            })
        })
    }

    /// Copy materialized fields when a pointer reads one element of an array allocation.
    pub(crate) fn array_element_fields_at_pointer(
        &self,
        pointer: &VmValue<'tcx>,
        element_ty: Ty<'tcx>,
    ) -> Vec<(Vec<usize>, VmValue<'tcx>)> {
        let Some(provenance) = &pointer.provenance else {
            return Vec::new();
        };
        let (alloc, offset) = self.storage_location(provenance.alloc_id, &provenance.offset);
        let content = self.content(alloc);
        if content.indexed_elements_modified {
            return Vec::new();
        }
        if let Some(size) = self.known_size_of_ty(element_ty)
            && let Some(index) = offset
                .as_u64()
                .filter(|offset| size != 0 && offset % size == 0)
            && let Some(view_ty) = self.array_view_ty(alloc, element_ty, index / size)
            && let Ok(index) = usize::try_from(index / size)
        {
            return content
                .values
                .iter()
                .filter_map(|((ty, path), value)| {
                    (*ty == view_ty && path.first() == Some(&index) && path.len() > 1)
                        .then(|| (path[1..].to_vec(), value.clone()))
                })
                .collect();
        }
        let TyKind::Adt(def, _) = element_ty.kind_ref() else {
            return Vec::new();
        };
        if !def.is_struct() {
            return Vec::new();
        }
        (0..def.non_enum_variant().fields.len())
            .filter_map(|field| {
                self.shared_input_field(alloc, &offset, element_ty, field)
                    .map(|value| (vec![field], value))
            })
            .collect()
    }

    /// The one array type `[element_ty; N]` with `index < N` under which an
    /// allocation stores values, as an array aggregate or parameter does.
    fn array_view_ty(
        &self,
        alloc_id: AllocId,
        element_ty: Ty<'tcx>,
        index: u64,
    ) -> Option<Ty<'tcx>> {
        let mut view_ty = None;
        for (ty, _) in self.content(alloc_id).values.keys() {
            if let TyKind::Array(elem, len) = ty.kind_ref()
                && *elem == element_ty
                && len
                    .try_to_target_usize(self.tcx)
                    .is_some_and(|len| index < len)
            {
                if view_ty.is_some_and(|seen| seen != *ty) {
                    return None;
                }
                view_ty = Some(*ty);
            }
        }
        view_ty
    }

    /// Locate one component and the byte offset within it. Padding and
    /// overlapping union views have no unique component.
    fn field_containing_byte(&self, ty: Ty<'tcx>, offset: u64) -> Option<(usize, Ty<'tcx>, u64)> {
        if let TyKind::Array(element, length) = ty.kind_ref() {
            let size = self.known_size_of_ty(*element)?;
            let index = offset.checked_div(size)?;
            return (index < length.try_to_target_usize(self.tcx)?).then_some((
                usize::try_from(index).ok()?,
                *element,
                offset % size,
            ));
        }
        if matches!(ty.kind_ref(), TyKind::Adt(def, _) if !def.is_struct()) {
            return None;
        }
        for (index, field) in self.aggregate_field_tys(ty).into_iter().enumerate() {
            let start = self.field_offset_in_bytes(ty, index)?;
            if offset >= start && offset - start < self.known_size_of_ty(field)? {
                return Some((index, field, offset - start));
            }
        }
        None
    }

    fn field_path_at_offset(
        &self,
        mut ty: Ty<'tcx>,
        mut offset: u64,
        target_ty: Ty<'tcx>,
        allow_maybe_uninit_inner: bool,
    ) -> Option<Vec<usize>> {
        let mut path = Vec::new();
        loop {
            let (index, field, relative) = self.field_containing_byte(ty, offset)?;
            path.push(index);
            // Reads may reuse T stored at a MaybeUninit<T> array slot.
            let stored_inner = allow_maybe_uninit_inner
                && matches!(ty.kind_ref(), TyKind::Array(..))
                && matches!(field.kind_ref(), TyKind::Adt(adt, args)
                    if type_ids::is_maybe_uninit_type(adt.did()) && args.type_at(0) == target_ty);
            if relative == 0 && (field == target_ty || stored_inner) {
                return Some(path);
            }
            ty = field;
            offset = relative;
        }
    }

    /// Find the array view and element index for a pointer into a known array.
    fn concrete_array_view(&self, pointer: &VmValue<'tcx>) -> Option<(AllocId, Ty<'tcx>, usize)> {
        let provenance = pointer.provenance.as_ref()?;
        let pointee_ty = mir_utils::pointee_ty(pointer.ty)?;
        let size = self.known_size_of_ty(pointee_ty)?;
        let offset = provenance.offset.simplify().as_u64()?;
        if size == 0 || offset % size != 0 {
            return None;
        }
        let index = offset / size;
        if index
            >= self
                .alloc(provenance.alloc_id)
                .slice_len()?
                .simplify()
                .as_u64()?
        {
            return None;
        }
        let view_ty = self
            .content(provenance.alloc_id)
            .values
            .keys()
            .find_map(|(ty, path)| {
                (path.is_empty()
                    && matches!(ty.kind_ref(), TyKind::Array(inner, _) if *inner == pointee_ty))
                .then_some(*ty)
            })?;
        Some((provenance.alloc_id, view_ty, index as usize))
    }

    fn write_indexed_allocation(&mut self, pointer: &VmValue<'tcx>, value: VmValue<'tcx>) -> bool {
        let Some(provenance) = pointer.provenance.as_ref() else {
            return false;
        };
        if self.alloc(provenance.alloc_id).slice_len().is_none() {
            return false;
        }
        let Some(pointee_ty) = mir_utils::pointee_ty(pointer.ty) else {
            return false;
        };
        let Some(mut element_ty) = self.alloc(provenance.alloc_id).element_ty.as_ty() else {
            return false;
        };
        while let TyKind::Array(inner, _) = element_ty.kind_ref() {
            element_ty = *inner;
        }
        if element_ty != pointee_ty || value.ty != pointee_ty {
            return false;
        }
        let Some(element_size) = self.known_size_of_ty(pointee_ty) else {
            return false;
        };
        if element_size == 0 {
            return false;
        }
        let target =
            self.storage_index_at_offset(provenance.alloc_id, &provenance.offset, element_size);
        let array_view = self
            .concrete_array_view(pointer)
            .map(|(_, ty, index)| (ty, index));
        // Keep other elements and the repeat default; an explicit write takes precedence.
        self.content_mut(provenance.alloc_id)
            .values
            .retain(|(ty, path), _| {
                path.is_empty()
                    || array_view.is_some_and(|(view_ty, index)| {
                        *ty == view_ty && path.first() != Some(&index)
                    })
            });
        if !self.write_integer_bytes(provenance.alloc_id, &provenance.offset, &value)
            && self
                .content(self.root_alloc(provenance.alloc_id))
                .byte_array
                .is_some()
        {
            if element_size <= MAX_BYTE_STORES {
                for byte in 0..element_size {
                    let offset = Int::add(&[&provenance.offset, &self.int(byte)]);
                    let unknown = Int::fresh_const("written_byte");
                    self.byte_write(provenance.alloc_id, &offset, &unknown);
                }
            } else {
                let content = self.content_mut(provenance.alloc_id);
                content.clear_byte_writes();
            }
        }
        if let Some((id, index)) = target {
            self.store_resolved_element(id, index, value.clone());
            if let Some((view_ty, index)) = array_view {
                self.store_value(provenance.alloc_id, view_ty, vec![index], value);
            }
        } else {
            let content = self.content_mut(provenance.alloc_id);
            content.indexed_elements.clear();
            content.indexed_elements_modified = true;
        }
        true
    }

    pub(crate) fn write_projected_value(
        &mut self,
        place: &Place<'tcx>,
        fields: &[usize],
        value: VmValue<'tcx>,
    ) {
        let Some(mut pointer) = self.address_of_place(place) else {
            self.record_unsupported("indexed assignment address");
            return;
        };
        let Some(alloc_id) = pointer.provenance_alloc_id() else {
            self.record_unsupported("indexed assignment storage");
            return;
        };
        let projected =
            self.field_location_in_type(place.ty(self.frame_body(), self.tcx).ty, fields);
        let Some((ty, offset)) = projected else {
            self.forget_memory_values(alloc_id);
            return;
        };
        pointer.ty = Ty::new_mut_ptr(self.tcx, ty);
        pointer.z3_term += self.int(offset);
        if let Some(prov) = &mut pointer.provenance {
            prov.offset += self.int(offset);
            prov.offset_kind = None;
        }
        let root = self.root_alloc(alloc_id);
        self.content_mut(root).indexed_elements_modified = true;
        if !self.write_provenance_allocation(&pointer, value) {
            self.forget_memory_values(alloc_id);
        }
    }

    pub(crate) fn address_of_place(&mut self, place: &Place<'tcx>) -> Option<VmValue<'tcx>> {
        self.ensure_local_allocation(place.local);
        for (base, projection) in place.iter_projections() {
            if let ProjectionElem::Field(index, field) = projection {
                let ty = base.ty(self.frame_body(), self.tcx).ty;
                self.ensure_field_offset(ty, index.as_usize(), field);
            }
        }
        self.allocated_place_address(place)
    }

    fn allocated_place_address(&self, place: &Place<'tcx>) -> Option<VmValue<'tcx>> {
        let local_alloc = *self
            .path_state
            .current_frame
            .local_alloc
            .get(&place.local)?;
        if place.projection.is_empty() {
            let base_addr = self.alloc(local_alloc).base.clone();
            let ty = self.frame_body().local_decls[place.local].ty;
            // Borrowing a local addresses its stack slot, even when its value is a pointer.
            let provenance = Some(Provenance {
                alloc_id: self.path_state.current_frame.local_alloc[&place.local],
                offset: self.int(0),
                offset_kind: None,
            });
            return Some(VmValue {
                z3_term: base_addr,
                ty,
                provenance,
                facts: ValueFacts {
                    read_only: self
                        .local_value(place.local)
                        .is_some_and(|value| value.facts.read_only),
                    ..Default::default()
                },
                source: ValueSource::None,
            });
        }

        let mut term = self.alloc(local_alloc).base.clone();
        let mut read_only = self
            .local_value(place.local)
            .is_some_and(|value| value.facts.read_only);
        let mut interior_mutability_scopes: Vec<InteriorMutabilityScope> = Vec::new();
        let mut provenance: Option<Provenance> = self
            .path_state
            .current_frame
            .local_alloc
            .get(&place.local)
            .copied()
            .map(|alloc_id| Provenance {
                alloc_id,
                offset: self.int(0),
                offset_kind: None,
            });
        let mut current_ty = self.frame_body().local_decls[place.local].ty;
        let mut field_path: Vec<usize> = Vec::new();
        let mut indexed = false;
        let mut view_ty = current_ty;
        let mut enum_variant: Option<VariantIdx> = None;

        for proj in place.projection.iter() {
            let index = match proj {
                ProjectionElem::Index(local) => Some(self.local_value(local)?.z3_term.clone()),
                ProjectionElem::ConstantIndex {
                    offset,
                    from_end: false,
                    ..
                } => Some(self.int(offset)),
                ProjectionElem::ConstantIndex { offset, .. } => {
                    let len = match current_ty.kind_ref() {
                        TyKind::Array(_, len) => self.const_len_term(len),
                        TyKind::Slice(_) => self.len_from_value(self.local_value(place.local)?)?,
                        _ => return None,
                    };
                    Some(len - self.int(offset))
                }
                _ => None,
            };
            if let Some(index) = index {
                let elem_ty = match current_ty.kind_ref() {
                    TyKind::Array(elem, _) | TyKind::Slice(elem) => *elem,
                    _ => return None,
                };
                let stride = self.size_sym_read(elem_ty);
                let scaled = Int::mul(&[&index, &stride]);
                term = Int::add(&[&term, &scaled]);
                if let Some(ref mut prov) = provenance {
                    prov.offset = Int::add(&[&prov.offset, &scaled]);
                }
                current_ty = elem_ty;
                indexed = true;
                continue;
            }
            match proj.kind() {
                ProjectionElem::Field(field_idx, _) => {
                    let fidx = field_idx.as_usize();
                    field_path.push(fidx);
                    let field_off = if let Some(variant) = enum_variant {
                        self.int(self.variant_field_offset(current_ty, variant, field_idx)?)
                    } else {
                        self.field_offset_term(current_ty, fidx)?
                    };
                    let field_ty = match current_ty.kind_ref() {
                        TyKind::Adt(adt, args) if adt.is_enum() => {
                            let variant = enum_variant.take()?;
                            let field = adt.variants()[variant]
                                .fields
                                .get(rustc_abi::FieldIdx::from_usize(fidx))?;
                            mir_utils::field_ty(self.tcx, field, args)
                        }
                        TyKind::Adt(adt, args) if !adt.is_enum() => {
                            let field = adt
                                .non_enum_variant()
                                .fields
                                .get(rustc_abi::FieldIdx::from_usize(fidx))?;
                            mir_utils::field_ty(self.tcx, field, args)
                        }
                        TyKind::Tuple(fields) => *fields.get(fidx)?,
                        _ => return None,
                    };
                    // A DST slice field (e.g. `CStr { inner: [u8] }`) carries its
                    // own allocation so its length stays symbolic.  Prefer that
                    // allocation over the parent struct's byte-offset address,
                    // otherwise `&raw const self.inner` collapses the slice length
                    // to the struct's own (minimal) size.
                    let field_replacement = match field_ty.kind_ref() {
                        _ if indexed => None,
                        TyKind::Slice(_) => self
                            .field_value(place.local, &field_path)
                            .and_then(|fv| fv.provenance.clone().map(|p| (fv.z3_term.clone(), p))),
                        TyKind::Array(..) => {
                            // An array field decomposed into its own allocation by
                            // `decompose_pointee_fields` (e.g. `keys: [MaybeUninit<K>; N]`)
                            // carries a concrete element count. Prefer that allocation
                            // over the parent struct's byte-offset address so
                            // `&(*leaf).keys` keeps `len = N` for downstream InBound.
                            let alloc = provenance.as_ref().map(|p| p.alloc_id);
                            alloc.and_then(|a| {
                                self.path_state.mem_units[a.0]
                                    .content
                                    .values
                                    .get(&(view_ty, field_path.clone()))
                                    .and_then(|fv| {
                                        fv.provenance.clone().map(|p| (fv.z3_term.clone(), p))
                                    })
                            })
                        }
                        _ => None,
                    };
                    match field_replacement {
                        Some((fv_term, fv_prov)) => {
                            // The VM uses a separate allocation for this field.
                            // Translate the inherited scopes into its address space.
                            let delta = &fv_term - (&term + &field_off);
                            for scope in &mut interior_mutability_scopes {
                                scope.base += &delta;
                            }
                            term = fv_term;
                            provenance = Some(fv_prov);
                        }
                        None => {
                            term = Int::add(&[&term, &field_off]);
                            if let Some(ref mut prov) = provenance {
                                prov.offset = Int::add(&[&prov.offset, &field_off]);
                            }
                        }
                    }
                    current_ty = field_ty;
                }
                ProjectionElem::Deref => {
                    field_path.clear();
                    let pointed = self.local_value(place.local)?;
                    read_only = pointed.facts.read_only;
                    interior_mutability_scopes
                        .clone_from(&pointed.facts.interior_mutability_scopes);
                    term = pointed.z3_term.clone();
                    provenance = pointed.provenance.clone();
                    if provenance.is_none()
                        && current_ty.boxed_ty().is_some()
                        && let Some(path) = self.container_ptr_field(current_ty)
                        && let Some(field) = self.field_value(place.local, &path)
                    {
                        term = field.z3_term.clone();
                        provenance = field.provenance.clone();
                    }
                    if provenance.is_none()
                        && matches!(pointed.ty.kind_ref(), TyKind::RawPtr(..))
                        && let Some(field0) = self.field_value(place.local, &[0])
                    {
                        provenance = field0.provenance.clone();
                    }
                    current_ty = current_ty.builtin_deref(true).unwrap_or(current_ty);
                    view_ty = current_ty;
                }
                ProjectionElem::Downcast(_, variant) => {
                    if !current_ty.is_enum() {
                        return None;
                    }
                    enum_variant = Some(variant);
                }
                _ => {
                    return None;
                }
            }
        }

        let ty = place.ty(self.frame_body(), self.tcx).ty;
        let into_raw_id = if matches!(place.projection.as_ref(), [ProjectionElem::Deref]) {
            self.local_value(place.local)
                .and_then(|value| value.facts.into_raw_id)
        } else {
            None
        };
        Some(VmValue {
            z3_term: term,
            ty,
            provenance,
            facts: ValueFacts {
                read_only,
                interior_mutability_scopes,
                into_raw_id,
                ..Default::default()
            },
            source: ValueSource::None,
        })
    }

    /// Lazily create a stack allocation for a MIR local if one doesn't exist.
    pub(crate) fn ensure_local_allocation(&mut self, local: Local) {
        if self
            .path_state
            .current_frame
            .local_alloc
            .contains_key(&local)
        {
            return;
        }
        let ty = self.frame_body().local_decls[local].ty;
        let align = self.align_sym(ty);
        let name = format!("addr__{}", local.as_usize());
        // MIR local indices are frame-local. Reusing their names aliases caller
        // and callee stack slots and can redirect deferred writes.
        let base = Int::fresh_const(name.as_str());
        let id = AllocId(self.path_state.mem_units.len());
        // Track the count independently of byte size, including for ZSTs.
        let size_term = self.size_sym(ty);
        let (element_ty, slice_len) = match ty.kind_ref() {
            TyKind::Array(elem, len) => (Some(*elem), Some(self.const_len_term(len))),
            _ => (Some(ty), None),
        };
        let mut alloc = Allocation::new(base, size_term, align, element_ty, AllocKind::Object);
        if let Some(len) = slice_len {
            alloc.set_slice_len(len);
        }
        self.path_state.mem_units.push(MemoryUnit {
            allocation: alloc,
            content: MemoryContent::default(),
        });
        self.path_state.current_frame.local_alloc.insert(local, id);
    }

    pub(crate) fn allocation_size(&self, alloc_id: AllocId) -> &Int {
        &self.alloc(alloc_id).size
    }

    pub(crate) fn allocation_base(&self, alloc_id: AllocId) -> &Int {
        &self.alloc(alloc_id).base
    }

    /// The shared `UNINIT` sentinel (≥ 256, outside the `u8` range).
    fn uninit_byte(&self) -> Int {
        self.path_state
            .constraints
            .term_caches
            .uninit_byte
            .clone()
            .expect("uninit_byte is initialized in VmExecutor::new")
    }

    /// A fresh `Array<Int, Int>` whose every offset reads `UNINIT`.
    fn fresh_byte_array(&self) -> Array {
        // `const_array(domain, value)` takes the *index* sort; the array sort is
        // inferred as `Array<domain, value_sort>` (here `Array<Int, Int>`).
        Array::const_array(&Sort::int(), &self.uninit_byte())
    }

    /// Read `byte[i]` at a (possibly symbolic) offset; unwritten offsets read `UNINIT`.
    ///
    /// The result is simplified so a `select(store(…), i)` chain (built up by
    /// repeated `byte_write` / `copy_byte_tracking`) collapses to its constant
    /// byte value when `i` is concrete, rather than leaking the nested
    /// `select`/`store` expression into downstream SMT obligations.
    pub(crate) fn byte_read(&self, alloc_id: AllocId, i: &Int) -> Int {
        let (alloc_id, i) = self.storage_location(alloc_id, i);
        match &self.path_state.mem_units[alloc_id.0].content.byte_array {
            Some(arr) => array_read(arr, &i),
            None => self.uninit_byte(),
        }
    }

    pub(crate) fn fill_byte_array(&mut self, pointer: &VmValue<'tcx>, byte: u64) -> bool {
        let Some(ty) = mir_utils::pointee_ty(pointer.ty) else {
            return false;
        };
        let TyKind::Array(element, _) = ty.kind_ref() else {
            return false;
        };
        if !matches!(element.kind(), TyKind::Uint(UintTy::U8)) {
            return false;
        }
        let Some(size) = self.known_size_of_ty(ty) else {
            return false;
        };
        if size == 0 {
            return true;
        }
        if size > MAX_BYTE_STORES {
            return false;
        }
        let Some(provenance) = pointer.provenance.as_ref() else {
            return false;
        };
        let Some(offset) = provenance.offset.simplify().as_u64() else {
            return false;
        };
        let Some(end) = offset.checked_add(size) else {
            return false;
        };
        if !self
            .allocation_size(provenance.alloc_id)
            .simplify()
            .as_u64()
            .is_some_and(|allocation_size| end <= allocation_size)
        {
            return false;
        }
        let alloc_id = provenance.alloc_id;
        let local_path =
            self.path_state
                .current_frame
                .local_alloc
                .iter()
                .find_map(|(local, id)| {
                    if *id != alloc_id {
                        return None;
                    }
                    let root_ty = self.frame_body().local_decls[*local].ty;
                    let path = if root_ty == ty && offset == 0 {
                        Some(Vec::new())
                    } else {
                        self.field_path_at_offset(root_ty, offset, ty, false)
                    }?;
                    Some((*local, path))
                });
        let content = self.content_mut(alloc_id);
        content.invalidate_typed_views();
        content.copied_prefix = None;
        let value = self.int(byte);
        for index in offset..end {
            self.record_byte_value(alloc_id, index as usize, value.clone());
        }
        if let Some((local, path)) = local_path {
            for index in 0..size as usize {
                let mut element_path = path.clone();
                element_path.push(index);
                let mut element_value = VmValue::new(value.clone(), *element);
                element_value.facts.init = true;
                self.write_local_path(local, element_path, element_value);
            }
            if path.is_empty() {
                self.content_mut(alloc_id).indexed_elements_modified = false;
            }
        }
        if offset == 0
            && end
                == self
                    .allocation_size(alloc_id)
                    .simplify()
                    .as_u64()
                    .unwrap_or(0)
        {
            self.content_mut(alloc_id).facts.init = true;
        }
        true
    }

    /// Fill a concrete range of bytes through a pointer into external storage.
    pub(super) fn fill_external_bytes(
        &mut self,
        pointer: &VmValue<'tcx>,
        bytes: u64,
        byte: u64,
    ) -> bool {
        let Some(provenance) = &pointer.provenance else {
            return false;
        };
        let (root, offset) = self.storage_location(provenance.alloc_id, &provenance.offset);
        if !matches!(
            self.alloc(root).kind,
            super::state::AllocKind::External { .. }
        ) {
            return false;
        }
        self.forget_memory_values(root);
        let value = self.int(byte);
        for index in 0..bytes {
            self.byte_write(root, &(&offset + self.int(index)), &value);
        }
        true
    }

    /// Write `byte[i] = v`.
    pub(crate) fn byte_write(&mut self, alloc_id: AllocId, i: &Int, v: &Int) {
        let (alloc_id, offset) = self.storage_location(alloc_id, i);
        self.clear_write_evidence(alloc_id);
        let arr = self.path_state.mem_units[alloc_id.0]
            .content
            .byte_array
            .clone();
        let updated = match arr {
            Some(a) => a.store(&offset, v),
            None => self.fresh_byte_array().store(&offset, v),
        };
        let unit = &mut self.path_state.mem_units[alloc_id.0];
        unit.content.byte_array = Some(updated);
        if let Some(off) = offset.as_u64() {
            unit.content.byte_written.insert(off as usize);
        }
    }

    /// Record a per-byte symbolic value at a concrete offset in an allocation.
    pub(crate) fn record_byte_value(&mut self, alloc_id: AllocId, offset: usize, term: Int) {
        self.byte_write(alloc_id, &self.int(offset as u64), &term);
    }

    /// Mark a byte as initialized (written) with an unknown value.
    pub(crate) fn mark_byte_init(&mut self, alloc_id: AllocId, offset: usize) {
        let unknown = Int::fresh_const("byte_unknown");
        self.byte_write(alloc_id, &self.int(offset as u64), &unknown);
    }

    /// Whether the current path proves a byte at a concrete offset was written.
    pub(crate) fn is_byte_init(&self, alloc_id: AllocId, offset: usize) -> bool {
        let (alloc_id, offset) = self.storage_location(alloc_id, &self.int(offset as u64));
        self.initialized_byte(alloc_id, &offset).is_some()
    }

    /// The uninitialized sentinel must never become a scalar, even for a symbolic offset.
    pub(super) fn initialized_byte(&self, root: AllocId, offset: &Int) -> Option<Int> {
        let content = self.content(root);
        let value = array_read(content.byte_array.as_ref()?, offset);
        let written = offset
            .as_u64()
            .is_some_and(|off| content.byte_written.contains(&(off as usize)));
        (written || self.path_implies(&value.eq(&self.uninit_byte()).not())).then_some(value)
    }

    /// Enumerate `(offset, term)` pairs for the *written* bytes of an allocation,
    /// in ascending offset order.
    pub(crate) fn alloc_byte_values(&self, alloc_id: AllocId) -> Vec<(usize, Int)> {
        let (root, start) = self.storage_location(alloc_id, &self.int(0));
        let Some(start) = start.as_u64() else {
            return Vec::new();
        };
        let mut offsets: Vec<_> = self
            .content(root)
            .byte_written
            .iter()
            .copied()
            .filter_map(|offset| {
                let relative = (offset as u64).checked_sub(start)?;
                (root == alloc_id
                    || self.path_implies(&self.int(relative).lt(&self.alloc(alloc_id).size)))
                .then_some(relative as usize)
            })
            .collect();
        offsets.sort_unstable();
        offsets
            .into_iter()
            .map(|offset| (offset, self.byte_read(alloc_id, &self.int(offset as u64))))
            .collect()
    }

    /// Rebase tracked bytes in the selected source range onto the destination.
    pub(super) fn copy_byte_tracking(
        &mut self,
        src: AllocId,
        start: u64,
        len: Option<u64>,
        dst: AllocId,
    ) {
        if self.root_alloc(src) == self.root_alloc(dst) {
            return;
        }
        for (offset, value) in self.alloc_byte_values(src) {
            if let Some(index) = (offset as u64).checked_sub(start)
                && len.is_none_or(|size| index < size)
            {
                self.byte_write(dst, &self.int(index), &value);
            }
        }
    }

    /// The value at a field offset *within an allocation* viewed as `view_ty`.
    ///
    /// This is the memory-contents (typed-value) layer ([`MemoryContent::values`]): the
    /// single source of truth for field values. [`Self::field_value`] is the
    /// local-facing wrapper that resolves a MIR local's backing allocation and
    /// declared type, then reads this same layer. The viewed type is part of the
    /// key so reinterpret casts (`LeafNode` ↔ `InternalNode`) resolve to the
    /// right field view.
    pub(crate) fn load_value(
        &self,
        alloc_id: AllocId,
        view_ty: Ty<'tcx>,
        path: &[usize],
    ) -> Option<&VmValue<'tcx>> {
        self.path_state.mem_units[alloc_id.0]
            .content
            .values
            .get(&(view_ty, path.to_vec()))
    }

    /// Store a value at a field offset *within an allocation* viewed as `view_ty`.
    ///
    /// This is the write counterpart to [`Self::load_value`] on the same
    /// memory-contents layer ([`MemoryContent::values`]); the viewed type is part of the
    /// key so reinterpret casts resolve to the right field view.
    pub(crate) fn store_value(
        &mut self,
        alloc_id: AllocId,
        view_ty: Ty<'tcx>,
        path: Vec<usize>,
        value: VmValue<'tcx>,
    ) {
        let content = self.content_mut(alloc_id);
        content.facts.moved_out_owner = None;
        if path.is_empty() {
            content.facts.received = value.facts.received;
        }
        content.values.insert((view_ty, path), value);
    }

    /// Encode UTF-8 validity for a contiguous byte range in the requested order. Return `None` if any
    /// requested byte is untracked; the checker then reports `UNKNOWN`.
    pub(crate) fn utf8_validity(
        &self,
        alloc_id: AllocId,
        start: usize,
        len: usize,
        order: ByteOrder,
    ) -> Option<Bool> {
        let end = start.checked_add(len)?;
        if !(start..end).all(|i| self.is_byte_init(alloc_id, i)) {
            return None;
        }
        let mut bytes: Vec<Int> = (start..end)
            .map(|i| self.byte_read(alloc_id, &self.int(i as u64)))
            .collect();
        if order == ByteOrder::Reverse {
            bytes.reverse();
        }
        safety_tags::formula::Logic::utf8_valid(self, &bytes)
    }
}

impl safety_tags::strings::ByteLogic for VmExecutor<'_> {
    fn byte(&self, value: u8) -> Int {
        self.int(u64::from(value))
    }

    fn choose(&self, test: &Bool, yes: &Int, no: &Int) -> Int {
        test.ite(yes, no)
    }
}

impl<'tcx> VmExecutor<'tcx> {
    /// Find the local whose symbolic address matches `term` (the address a
    /// reference value points at). Used to resolve a `&self`/`&mut self`
    /// receiver (often a reborrow temp) back to the referent local that carries
    /// the materialized field values.
    pub(crate) fn find_local_by_address(&self, term: &Int) -> Option<Local> {
        for (local, id) in &self.path_state.current_frame.local_alloc {
            if self.path_state.mem_units[id.0].allocation.base == *term {
                return Some(*local);
            }
        }
        None
    }

    /// Record initialization before evaluating an aggregate, so its precise
    /// byte stores replace the unknown bytes, never the other way around.
    pub(super) fn mark_payload_write(&mut self, pointer: &VmValue<'tcx>, ty: Ty<'tcx>) {
        if let Some(prov) = &pointer.provenance
            && let Some(offset) = prov.offset.simplify().as_u64()
            && let Some(size) = self.known_size_of_ty(ty)
        {
            let end = offset.saturating_add(size).min(MAX_INIT_BYTES);
            for byte in offset..end {
                self.mark_byte_init(prov.alloc_id, byte as usize);
            }
        }
    }

    /// A typed write of a valid field preserves the parent's initialized prefix.
    pub(crate) fn write_through_pointer(
        &mut self,
        pointer: &VmValue<'tcx>,
        path: Vec<usize>,
        value: VmValue<'tcx>,
    ) -> bool {
        let preserved = (|| {
            if path.is_empty() || !value.facts.init {
                return None;
            }
            let prov = pointer.provenance.as_ref()?;
            if prov.offset.simplify().as_u64() != Some(0) {
                return None;
            }
            let (element, count) = self.content(prov.alloc_id).copied_prefix.clone()?;
            if mir_utils::pointee_ty(pointer.ty) != Some(element) {
                return None;
            }
            let mut field_ty = element;
            for &index in &path {
                if !matches!(field_ty.kind_ref(), TyKind::Tuple(_))
                    && !matches!(field_ty.kind_ref(), TyKind::Adt(def, _) if def.is_struct())
                {
                    return None;
                }
                field_ty = mir_utils::projected_field_ty(self.tcx, field_ty, &[index])?;
            }
            (field_ty == value.ty).then_some((prov.alloc_id, (element, count)))
        })();
        let written = self.write_through_pointer_inner(pointer, path, value);
        // Failure to materialize the new field value does not invalidate this
        // type-based guarantee about the unchanged initialized prefix.
        if let Some((id, prefix)) = preserved {
            self.content_mut(id).copied_prefix = Some(prefix);
        }
        written
    }

    fn write_through_pointer_inner(
        &mut self,
        pointer: &VmValue<'tcx>,
        path: Vec<usize>,
        value: VmValue<'tcx>,
    ) -> bool {
        if path.is_empty()
            && let Some(provenance) = &pointer.provenance
        {
            self.invalidate_dropped_values(provenance, value.ty, Some(1));
        }
        // A buffer's element type is not the type of the whole allocation.
        let full_inner_write = pointer.provenance.as_ref().and_then(|prov| {
            let ty = self.alloc(prov.alloc_id).element_ty.as_ty()?;
            match ty.kind_ref() {
                TyKind::Adt(def, args)
                    if type_ids::is_maybe_uninit_type(def.did())
                        && path.is_empty()
                        && self.alloc(prov.alloc_id).slice_len().is_none()
                        && prov.offset.simplify().as_u64() == Some(0)
                        && value.facts.init =>
                {
                    args.first()
                        .and_then(|arg| arg.as_type())
                        .filter(|inner| *inner == value.ty)
                        .map(|inner| (prov.alloc_id, inner))
                }
                _ => None,
            }
        });
        if let Some(prov) = &pointer.provenance {
            self.clear_write_evidence(prov.alloc_id);
        }
        if let Some((alloc_id, inner_ty)) = full_inner_write {
            // The allocation is shared across frames even when its stack slot
            // is absent from the current frame's local map.
            let content = self.content_mut(alloc_id);
            content.invalidate_value_views();
            content.facts.init = true;
            content.facts.inner_uninit = false;
            content.facts.written_pointee_ty = Some(inner_ty);
            self.store_value(alloc_id, inner_ty, Vec::new(), value);
            return true;
        }
        if path.is_empty() && self.write_maybe_uninit_element(pointer, &value) {
            return true;
        }
        if path.is_empty()
            && value.facts.init
            && let Some(prov) = &pointer.provenance
            && let Some(root_ty) = self.alloc(prov.alloc_id).element_ty.as_ty()
            && let Some(layout) = self.maybe_uninit_layout(root_ty)
            && let TyKind::Array(element, length) = layout.inner.kind_ref()
            && *element == value.ty
            && mir_utils::pointee_ty(pointer.ty) == Some(value.ty)
            && let Some(count) = length.try_to_target_usize(self.tcx)
            && let Some(offset) = prov.offset.simplify().as_u64()
        {
            if let Some(size) = self.known_size_of_ty(value.ty)
                && size > 0
                && size <= MAX_INIT_BYTES
                && offset % size == 0
                && let (Some(total), Some(end)) =
                    (count.checked_mul(size), offset.checked_add(size))
                && end <= total
                && let (Ok(start), Ok(end)) = (usize::try_from(offset), usize::try_from(end))
            {
                for byte in start..end {
                    self.mark_byte_init(prov.alloc_id, byte);
                }
                let mut element_path = layout.path.to_vec();
                element_path.push(start / size as usize);
                self.store_value(prov.alloc_id, root_ty, element_path, value);
                return true;
            }
        }
        if path.is_empty()
            && let Some(prov) = &pointer.provenance
            && self
                .path_state
                .static_allocs
                .values()
                .any(|id| *id == prov.alloc_id)
            && prov.offset.simplify().as_u64() == Some(0)
            && self.alloc(prov.alloc_id).element_ty.as_ty() == Some(value.ty)
        {
            self.clear_write_evidence(prov.alloc_id);
            self.store_value(prov.alloc_id, value.ty, Vec::new(), value);
            self.content_mut(prov.alloc_id).facts.init = true;
            return true;
        }
        if let Some((id, ty, prefix, _)) = self.borrowed_variant_field(pointer)
            && !pointer.facts.read_only
            && !self.allocation_is_dead(id)
            && let Some(inner) = mir_utils::pointee_ty(pointer.ty)
            && mir_utils::projected_field_ty(self.tcx, inner, &path) == Some(value.ty)
        {
            let mut full = prefix.to_vec();
            full.extend(path);
            self.store_object_field(id, ty, &full, &value);
            return true;
        }
        let caller_referent = self
            .path_state
            .inline
            .arg_referents
            .iter()
            .enumerate()
            .find_map(|(i, referent)| {
                let param = Local::from_usize(i + 1);
                self.local_value(param)
                    .filter(|arg| arg.z3_term == pointer.z3_term)
                    .and_then(|_| referent.map(|local| (i, local)))
            });
        if let Some((index, local)) = caller_referent {
            let Some(prefix) = self
                .path_state
                .inline
                .arg_referent_fields
                .get(index)
                .and_then(Option::as_ref)
            else {
                self.record_unsupported_effect("missing inline borrow projection");
                return false;
            };
            let path: Vec<_> = prefix.iter().chain(&path).copied().collect();
            let wrote_object = path.is_empty()
                && pointer.provenance.as_ref().is_some_and(|prov| {
                    self.alloc(prov.alloc_id).is_raw_storage()
                        && self.alloc(prov.alloc_id).element_ty.as_ty() != Some(value.ty)
                })
                && self.write_provenance_allocation(pointer, value.clone());
            self.path_state
                .inline
                .deferred_field_writes
                .push((local, path, value));
            return wrote_object;
        }
        if path.is_empty()
            && let Some(prov) = &pointer.provenance
            && prov.offset.simplify().as_u64() == Some(0)
            && self.alloc(prov.alloc_id).element_ty.as_ty() == Some(value.ty)
            && matches!(
                self.alloc(prov.alloc_id).kind,
                super::state::AllocKind::Object
            )
            && self.find_local_by_address(&pointer.z3_term).is_none()
        {
            self.clear_write_evidence(prov.alloc_id);
            let content = self.content_mut(prov.alloc_id);
            content.invalidate_value_views();
            content.facts.init = value.facts.init;
            if value.ty.is_enum() {
                self.store_object_field(prov.alloc_id, value.ty, &[], &value);
            } else {
                self.store_value(prov.alloc_id, value.ty, Vec::new(), value);
            }
            return true;
        }
        if path.is_empty() && self.write_provenance_allocation(pointer, value.clone()) {
            return true;
        }
        // External raw storage may have no array view. Preserve an integer
        // store at its actual offset without assuming the rest is initialized.
        if path.is_empty()
            && value.facts.init
            && let Some(prov) = &pointer.provenance
            && matches!(self.alloc(prov.alloc_id).kind, AllocKind::External { .. })
            && self.alloc(prov.alloc_id).element_ty.as_ty() == Some(value.ty)
            && self.write_integer_bytes(prov.alloc_id, &prov.offset, &value)
        {
            return true;
        }
        if let Some(local) = self.find_local_by_address(&pointer.z3_term) {
            self.write_local_path(local, path, value);
            true
        } else if path.is_empty() {
            self.invalidate_provenance_allocation(pointer);
            false
        } else {
            let Some((alloc_id, view_ty, index)) = self.concrete_array_view(pointer) else {
                return false;
            };
            let mut full = vec![index];
            full.extend(path);
            self.store_value(alloc_id, view_ty, full, value);
            true
        }
    }

    /// An indexed MaybeUninit::new store writes the active ManuallyDrop<T>
    /// payload. Ordinary field projection cannot represent the union view.
    pub(super) fn write_indexed_maybe_uninit(
        &mut self,
        place: &Place<'tcx>,
        fields: &[(Vec<usize>, VmValue<'tcx>)],
    ) -> bool {
        let ty = place.ty(self.frame_body(), self.tcx).ty;
        let Some(layout) = self.maybe_uninit_layout(ty) else {
            return false;
        };
        let inner = layout.inner;
        let initialized = fields.iter().any(|(path, field)| {
            path.as_slice() == &layout.path[..1] && field.facts.init && field.ty == layout.wrapper
        });
        if initialized
            && let Some((_, payload)) = fields
                .iter()
                .find(|(path, field)| *path == layout.path && field.ty == inner)
            && let Some(mut pointer) = self.address_of_place(place)
        {
            let mut payload = payload.clone();
            payload.facts.init = true;
            pointer.ty = Ty::new_mut_ptr(self.tcx, inner);
            return self.write_maybe_uninit_element(&pointer, &payload);
        }
        false
    }

    /// Store a complete payload in one element of a MaybeUninit buffer.
    fn write_maybe_uninit_element(
        &mut self,
        pointer: &VmValue<'tcx>,
        value: &VmValue<'tcx>,
    ) -> bool {
        let Some(prov) = &pointer.provenance else {
            return false;
        };
        let (id, offset) = self.storage_location(prov.alloc_id, &prov.offset);
        let Some(element) = self.alloc(id).element_ty.as_ty() else {
            return false;
        };
        if !value.facts.init
            || mir_utils::pointee_ty(pointer.ty) != Some(value.ty)
            || !matches!(element.kind_ref(), TyKind::Adt(def, args)
                if type_ids::is_maybe_uninit_type(def.did()) && args.type_at(0) == value.ty)
        {
            return false;
        }
        let Some(len) = self.alloc(id).slice_len() else {
            return false;
        };
        let Some(start) = offset.as_u64() else {
            return false;
        };
        let Some(size) = self.known_size_of_ty(element) else {
            return false;
        };
        if size == 0 || start % size != 0 || !self.path_implies(&self.int(start / size).lt(len)) {
            return false;
        }

        let index = start / size;
        if let Some(array) = self.array_view_ty(id, element, index) {
            let path = vec![index as usize];
            self.content_mut(id)
                .values
                .retain(|(view, stored), _| *view != array || !stored.starts_with(&path));
            self.store_value(id, array, path, value.clone());
        }
        self.store_indexed_element(id, self.int(index), value.clone());
        true
    }

    /// Combine typed payload writes with byte writes for an array of MaybeUninit.
    pub(crate) fn initialized_maybe_uninit_elements_cover(
        &self,
        prov: &Provenance,
        ty: Ty<'tcx>,
        access: u64,
    ) -> bool {
        let (id, offset) = self.storage_location(prov.alloc_id, &prov.offset);
        let Some(wrapper) = self.alloc(id).element_ty.as_ty() else {
            return false;
        };
        if !matches!(wrapper.kind_ref(), TyKind::Adt(def, args)
            if type_ids::is_maybe_uninit_type(def.did()) && args.type_at(0) == ty)
        {
            return false;
        }
        let Some(len) = self.alloc(id).slice_len() else {
            return false;
        };
        let Some(size) = self.known_size_of_ty(wrapper) else {
            return false;
        };
        let Some(start) = offset.as_u64() else {
            return false;
        };
        let Some(end) = start.checked_add(access) else {
            return false;
        };
        if size == 0
            || start % size != 0
            || end % size != 0
            || !self.path_implies(&self.int(end / size).le(len))
        {
            return false;
        }
        (start / size..end / size).all(|index| {
            self.stored_indexed_value(id, &self.int(index), ty)
                .is_some_and(|value| value.facts.init)
                || (index * size..(index + 1) * size)
                    .all(|byte| usize::try_from(byte).is_ok_and(|byte| self.is_byte_init(id, byte)))
        })
    }

    /// Validate the exact downcasts carried by the borrow against the layout
    /// of the original allocation. Overlapping offsets cannot identify variants.
    fn borrowed_variant_field<'a>(
        &self,
        pointer: &'a VmValue<'tcx>,
    ) -> Option<(AllocId, Ty<'tcx>, &'a [usize], &'a [(usize, VariantIdx)])> {
        let ValueSource::FieldBorrow {
            fields, variants, ..
        } = &pointer.source
        else {
            return None;
        };
        if variants.is_empty() || !pointer.ty.is_ref() {
            return None;
        }
        let prov = pointer.provenance.as_ref()?;
        let root = self.alloc(prov.alloc_id).element_ty.as_ty()?;
        let mut ty = root;
        let mut offset = 0u64;
        let mut selectors = variants.iter().copied().peekable();
        for (depth, &index) in fields.iter().enumerate() {
            if let Some((_, variant)) = selectors.next_if(|(at, _)| *at == depth) {
                let TyKind::Adt(adt, args) = ty.kind_ref() else {
                    return None;
                };
                let field = rustc_abi::FieldIdx::from_usize(index);
                let def = adt.variants().get(variant)?.fields.get(field)?;
                offset = offset.checked_add(self.variant_field_offset(ty, variant, field)?)?;
                ty = mir_utils::field_ty(self.tcx, def, args);
            } else {
                offset = offset.checked_add(self.field_offset_in_bytes(ty, index)?)?;
                ty = mir_utils::projected_field_ty(self.tcx, ty, &[index])?;
            }
        }
        (selectors.next().is_none()
            && prov.offset.simplify().as_u64() == Some(offset)
            && mir_utils::pointee_ty(pointer.ty) == Some(ty))
        .then_some((prov.alloc_id, root, fields, variants))
    }

    /// Stack writes can be deferred to a caller. Only use the immediate
    /// object update for a typed heap field with no such owning frame.
    pub(super) fn heap_field_location(
        &self,
        place: &Place<'tcx>,
        value: &VmValue<'tcx>,
    ) -> Option<FieldLocation<'tcx>> {
        let location = self.resolve_place(place)?;
        let id = location.id;
        if self.root_alloc(id) != id
            || self.local_value(place.local)?.facts.read_only
            || !location.variants.is_empty()
            || mir_utils::projected_field_ty(self.tcx, location.root, &location.path)
                != Some(value.ty)
        {
            return None;
        }
        let mut frames = std::iter::once(&self.path_state.current_frame).chain(
            self.path_state
                .caller_frames
                .iter()
                .map(|saved| &saved.frame),
        );
        (!frames.any(|frame| frame.local_alloc.values().any(|&slot| slot == id)))
            .then_some(location)
    }

    pub(super) fn store_object_field(
        &mut self,
        id: AllocId,
        ty: Ty<'tcx>,
        path: &[usize],
        value: &VmValue<'tcx>,
    ) {
        self.update_object_field(id, ty, path, value, true);
    }

    /// Committing a tag keeps the payload just constructed. A replacement
    /// discards descendants in every cached view of the object.
    pub(super) fn write_location(
        &mut self,
        location: &FieldLocation<'tcx>,
        value: &VmValue<'tcx>,
        replace: bool,
    ) {
        self.update_object_field(location.id, location.root, &location.path, value, replace);
    }

    fn update_object_field(
        &mut self,
        id: AllocId,
        ty: Ty<'tcx>,
        path: &[usize],
        value: &VmValue<'tcx>,
        replace: bool,
    ) {
        // Inline callers park their frame outside caller_frames, but their
        // materialized reference views still live in the shared memory state.
        let mut aliases = Vec::new();
        for (index, unit) in self.path_state.mem_units.iter().enumerate() {
            if unit.allocation.dead || index == id.0 {
                continue;
            }
            for ((view, fields), reference) in &unit.content.values {
                if fields.is_empty()
                    && matches!(reference.ty.kind(), TyKind::Ref(..) | TyKind::RawPtr(..))
                    && mir_utils::pointee_ty(reference.ty) == Some(ty)
                    && reference.provenance.as_ref().is_some_and(|other| {
                        other.alloc_id == id && other.offset.simplify().as_u64() == Some(0)
                    })
                {
                    aliases.push((AllocId(index), *view));
                }
            }
        }
        self.clear_write_evidence(id);
        self.content_mut(id).clear_byte_writes();
        self.content_mut(id)
            .values
            .retain(|(view, _), _| *view == ty);
        for (slot, view) in std::iter::once((id, ty)).chain(aliases) {
            if replace {
                self.content_mut(slot).values.retain(|(other, stored), _| {
                    *other != view || stored.is_empty() || !stored.starts_with(path)
                });
            }
            // Replacing the object invalidates cached fields on its aliases,
            // but the reference values themselves remain intact.
            if slot == id || !path.is_empty() {
                self.store_value(slot, view, path.to_vec(), value.clone());
            }
        }
    }

    pub(super) fn indexed_target_at(
        &self,
        provenance: &Provenance,
        element_ty: Ty<'tcx>,
    ) -> Option<(AllocId, Int)> {
        if !matches!(
            element_ty.kind_ref(),
            TyKind::RawPtr(..)
                | TyKind::Ref(..)
                | TyKind::Int(..)
                | TyKind::Uint(..)
                | TyKind::Bool
                | TyKind::Char
                | TyKind::Float(..)
        ) {
            return None;
        }
        let alloc_id = provenance.alloc_id;
        let stored_ty = self.alloc(alloc_id).element_ty.as_ty()?;
        let mut stored_leaf_ty = stored_ty;
        while let TyKind::Array(inner, _) = stored_leaf_ty.kind_ref() {
            stored_leaf_ty = *inner;
        }
        if stored_leaf_ty != element_ty {
            return None;
        }
        self.storage_index_at_offset(
            alloc_id,
            &provenance.offset,
            self.known_size_of_ty(element_ty)?,
        )
    }

    pub(crate) fn store_indexed_element(
        &mut self,
        alloc_id: AllocId,
        index: Int,
        value: VmValue<'tcx>,
    ) {
        let Some((alloc_id, index)) = self.storage_index(alloc_id, &index, value.ty) else {
            self.forget_memory_values(alloc_id);
            return;
        };
        self.store_resolved_element(alloc_id, index, value);
    }

    pub(super) fn store_resolved_element(
        &mut self,
        alloc_id: AllocId,
        index: Int,
        value: VmValue<'tcx>,
    ) {
        let retained = self
            .content(alloc_id)
            .indexed_elements
            .iter()
            .filter(|(stored_index, _)| self.path_implies(&stored_index.eq(&index).not()))
            .cloned()
            .collect();
        let content = self.content_mut(alloc_id);
        content.indexed_elements_modified = true;
        content.indexed_elements = retained;
        content.indexed_elements.push((index, value));
    }

    pub(crate) fn store_repeated_indexed_elements(
        &mut self,
        alloc_id: AllocId,
        base: Int,
        count: u64,
        value: VmValue<'tcx>,
    ) {
        let Some((alloc_id, base)) = self.storage_index(alloc_id, &base, value.ty) else {
            self.forget_memory_values(alloc_id);
            return;
        };
        let end = Int::add(&[&base, &self.int(count)]);
        self.invalidate_element_range(alloc_id, &base, &end);
        for offset in 0..count {
            let index = Int::add(&[&base, &self.int(offset)]);
            self.content_mut(alloc_id)
                .indexed_elements
                .push((index, value.clone()));
        }
    }

    pub(super) fn invalidate_element_range(&mut self, alloc_id: AllocId, base: &Int, end: &Int) {
        let retained = self
            .content(alloc_id)
            .indexed_elements
            .iter()
            .filter(|(index, _)| {
                let outside = Bool::or(&[&index.lt(base), &index.ge(end)]);
                self.path_implies(&outside)
            })
            .cloned()
            .collect::<Vec<_>>();
        let content = self.content_mut(alloc_id);
        content.indexed_elements_modified = true;
        content.indexed_elements = retained;
    }

    pub(super) fn stored_indexed_value(
        &self,
        alloc_id: AllocId,
        index: &Int,
        ty: Ty<'tcx>,
    ) -> Option<VmValue<'tcx>> {
        let (alloc_id, index) = self.storage_index(alloc_id, index, ty)?;
        self.read_resolved_element(alloc_id, index, ty)
    }

    fn read_resolved_element(
        &self,
        alloc_id: AllocId,
        index: Int,
        ty: Ty<'tcx>,
    ) -> Option<VmValue<'tcx>> {
        let elements = &self.content(alloc_id).indexed_elements;
        if let Some((_, value)) = elements
            .iter()
            .rev()
            .find(|(stored_index, value)| index == *stored_index && value.ty == ty)
        {
            return Some(value.clone());
        }
        for (stored_index, value) in elements.iter().rev() {
            if value.ty == ty && self.path_implies(&index.eq(stored_index)) {
                return Some(value.clone());
            }
        }
        // Untouched elements may still use their materialized initializer.
        if (elements.is_empty() && self.content(alloc_id).indexed_elements_modified)
            || elements
                .iter()
                .any(|(written, _)| !self.path_implies(&index.eq(written).not()))
        {
            return None;
        }
        if let Some(element) = index.simplify().as_u64() {
            let mut repeated = None;
            for ((array_ty, path), value) in &self.content(alloc_id).values {
                if matches!(array_ty.kind_ref(), TyKind::Array(inner, _) if *inner == ty) {
                    if path.as_slice() == [element as usize] {
                        return Some(value.clone());
                    }
                    if path.as_slice() == [ARRAY_INDEX_MAX] {
                        repeated = Some(value.clone());
                    }
                }
            }
            if repeated.is_some() {
                return repeated;
            }
        }
        None
    }

    /// Read a scalar field from an immutable slice element's original storage.
    pub(super) fn shared_input_field(
        &self,
        alloc_id: AllocId,
        offset: &Int,
        element: Ty<'tcx>,
        field: usize,
    ) -> Option<VmValue<'tcx>> {
        let TyKind::Adt(def, args) = element.kind_ref() else {
            return None;
        };
        if !def.is_struct()
            || self.alloc(self.root_alloc(alloc_id)).element_ty.as_ty() != Some(element)
        {
            return None;
        }
        let layout = mir_utils::layout_of_ty(self.tcx, self.current_def_id(), element)?;
        let ty = mir_utils::field_ty(
            self.tcx,
            def.non_enum_variant().fields.iter().nth(field)?,
            args,
        );
        if !ty.is_integral() {
            return None;
        }
        let offset = offset + self.int(layout.fields.offset(field).bytes());
        self.shared_input_scalar(alloc_id, &offset, ty)
    }

    /// Give repeated reads of an immutable slice input the same symbolic scalar.
    pub(super) fn shared_input_scalar(
        &self,
        alloc_id: AllocId,
        offset: &Int,
        ty: Ty<'tcx>,
    ) -> Option<VmValue<'tcx>> {
        if self.alloc(alloc_id).dead {
            return None;
        }
        let (alloc_id, offset) = self.storage_location(alloc_id, offset);
        let offset = &offset;
        if self.alloc(alloc_id).dead
            || !matches!(
                ty.kind_ref(),
                TyKind::Int(_) | TyKind::Uint(_) | TyKind::Bool | TyKind::Char
            )
            || !matches!(self.alloc(alloc_id).kind, AllocKind::Slice { .. })
            || self.content(alloc_id).indexed_elements_modified
        {
            return None;
        }
        let content = self.content(alloc_id);
        let snapshot = content.values.iter().find_map(|((view, path), value)| {
            match (&value.source, view.kind_ref()) {
                (ValueSource::IndexArrayInput(original), TyKind::Array(element, _))
                    if path.is_empty() && *element == ty && ty.is_usize() =>
                {
                    Some(*original)
                }
                _ => None,
            }
        });
        let body = self.frame_body();
        let shared_input = body.args_iter().any(|local| {
            matches!(
                body.local_decls[local].ty.kind_ref(),
                TyKind::Ref(_, _, Mutability::Not)
            ) && self.local_value(local).is_some_and(|value| {
                value.facts.read_only
                    && value
                        .provenance_alloc_id()
                        .is_some_and(|id| self.root_alloc(id) == alloc_id)
            })
        });
        if snapshot.is_none() && (!content.values.is_empty() || !shared_input) {
            return None;
        }
        if snapshot.is_some()
            && (!content.byte_written.is_empty()
                || self.alloc(alloc_id).element_ty.as_ty() != Some(ty))
        {
            return None;
        }
        let size = self.known_size_of_ty(ty)?;
        let mut term = if matches!(ty.kind_ref(), TyKind::Uint(UintTy::U8))
            && let Some(byte) = offset.simplify().as_u64()
            && self.is_byte_init(alloc_id, byte as usize)
        {
            self.byte_read(alloc_id, offset)
        } else if ty.is_usize() {
            // Keep symbolic index reads in integer arithmetic. Clamping an
            // unconstrained term preserves the full machine-value domain.
            let sort = Sort::int();
            let read = FuncDecl::new(
                format!("shared_slice_{}_{}", snapshot.unwrap_or(alloc_id).0, ty),
                &[&sort],
                &sort,
            );
            let value = read.apply(&[offset]).as_int()?;
            self.integer_layout(ty)?
                .in_range(&value)
                .ite(&value, &self.int(0))
        } else {
            let bits = u32::try_from(size.checked_mul(8)?).ok()?;
            if bits == 0 || bits > 128 {
                return None;
            }
            let domain = Sort::int();
            let range = Sort::bitvector(bits);
            let read = FuncDecl::new(
                format!("shared_slice_{}_{}", alloc_id.0, ty),
                &[&domain],
                &range,
            );
            read.apply(&[offset])
                .as_bv()?
                .to_int(matches!(ty.kind_ref(), TyKind::Int(_)))
        };
        if snapshot.is_some() {
            let mut array_view = None;
            for ((array, path), value) in &content.values {
                if !matches!(array.kind_ref(), TyKind::Array(element, _) if *element == ty)
                    || array_view.is_some_and(|view| view != *array)
                {
                    return None;
                }
                array_view = Some(*array);
                match &path[..] {
                    [] => {}
                    [index] if value.ty == ty && *index != ARRAY_INDEX_MAX => {
                        let pos = u64::try_from(*index).ok()?.checked_mul(size)?;
                        term = offset.eq(self.int(pos)).ite(&value.z3_term, &term);
                    }
                    _ => return None,
                }
            }
        }
        let mut value = VmValue::new(term, ty);
        value.facts.init = true;
        Some(value)
    }

    /// Give each mutable static a stable allocation without assuming its current value.
    pub(crate) fn materialize_mutable_static(&mut self, def_id: DefId) {
        if self.path_state.static_allocs.contains_key(&def_id) {
            return;
        }
        let object_ty = self.tcx.type_of(def_id).skip_binder();
        let size = self.size_sym(object_ty);
        let align = self.align_sym(object_ty);
        let (alloc_id, _) =
            self.allocate_with_kind(size, align, Some(object_ty), AllocKind::Object);
        self.path_state.static_allocs.insert(def_id, alloc_id);
        self.content_mut(alloc_id).facts.init = self
            .fully_initialized_type_size(object_ty, MAX_FIELD_DEPTH)
            .is_some();
    }

    /// Return the byte size only when every valid value initializes all its bytes.
    /// In particular, a static's declared type may allow uninitialized fields or padding.
    fn fully_initialized_type_size(&self, ty: Ty<'tcx>, depth: usize) -> Option<u64> {
        let layout = mir_utils::layout_of_ty(self.tcx, self.current_def_id(), ty)?;
        let size = layout.size.bytes();
        if size == 0 {
            return Some(0);
        }
        if let BackendRepr::Scalar(scalar) = layout.backend_repr {
            return (!scalar.is_uninit_valid() && scalar.size(&self.tcx).bytes() == size)
                .then_some(size);
        }
        let depth = depth.checked_sub(1)?;
        let field_size = |field| self.fully_initialized_type_size(field, depth);
        let initialized = match ty.kind_ref() {
            TyKind::Array(element, len) => {
                field_size(*element)? * len.try_to_target_usize(self.tcx)?
            }
            TyKind::Tuple(fields) => fields
                .iter()
                .try_fold(0, |sum, field| Some(sum + field_size(field)?))?,
            TyKind::Adt(adt, args) if adt.is_struct() => adt
                .non_enum_variant()
                .fields
                .iter()
                .try_fold(0, |sum, field| {
                    Some(sum + field_size(mir_utils::field_ty(self.tcx, field, args))?)
                })?,
            _ => return None,
        };
        (initialized == size).then_some(size)
    }

    /// Query the current bytes after a write invalidated the old typed view.
    pub(crate) fn initialized_integer_struct(&self, pointer: &VmValue<'tcx>, ty: Ty<'tcx>) -> bool {
        let Some(prov) = &pointer.provenance else {
            return false;
        };
        let (id, offset) = self.storage_location(prov.alloc_id, &prov.offset);
        if !self
            .alloc(id)
            .element_ty
            .as_ty()
            .is_some_and(|t| t.is_integral())
            || self.content(id).byte_array.is_none()
        {
            return false;
        }
        let Some(size) = self.integer_struct_size(ty) else {
            return false;
        };
        size <= MAX_INIT_BYTES
            && !self.access_may_be_uninit(pointer, &self.int(size))
            && (0..size).all(|i| {
                self.initialized_byte(id, &(&offset + self.int(i)).simplify())
                    .is_some()
            })
    }

    /// Check a byte view of an initialized scalar stored in its original slot.
    pub(crate) fn initialized_scalar_covers(&self, prov: &Provenance, access: &Int) -> bool {
        let (id, offset) = self.storage_location(prov.alloc_id, &prov.offset);
        let content = self.content(id);
        let Some(ty) = self.alloc(id).element_ty.as_ty() else {
            return false;
        };
        if content.facts.may_be_uninit()
            || !matches!(self.alloc(id).kind, AllocKind::Object)
            || !matches!(
                ty.kind_ref(),
                TyKind::Bool | TyKind::Char | TyKind::Int(_) | TyKind::Uint(_) | TyKind::Float(_)
            )
            || !self
                .load_value(id, ty, &[])
                .is_some_and(|value| value.ty == ty && value.facts.init)
        {
            return false;
        }
        let Some(size) = self.fully_initialized_type_size(ty, 0) else {
            return false;
        };
        let zero = self.int(0);
        self.path_implies(&Bool::and(&[
            &offset.ge(&zero),
            &access.ge(&zero),
            &(&offset + access).le(self.int(size)),
        ]))
    }

    /// A typed aggregate can be readable even if its `MaybeUninit` fields are
    /// not safe to read through a different type.
    pub(crate) fn init_requires_field_evidence(
        &self,
        alloc_id: AllocId,
        requested_ty: Option<Ty<'tcx>>,
    ) -> bool {
        let Some(requested) = requested_ty else {
            return false;
        };
        let Some(backing) = self.alloc(self.root_alloc(alloc_id)).element_ty.as_ty() else {
            return false;
        };
        fn element_ty(mut ty: Ty<'_>) -> Ty<'_> {
            while let TyKind::Array(inner, _) | TyKind::Slice(inner) = ty.kind_ref() {
                ty = *inner;
            }
            ty
        }
        element_ty(backing) != element_ty(requested) && self.has_maybe_uninit_field(backing)
    }

    fn has_maybe_uninit_field(&self, ty: Ty<'tcx>) -> bool {
        let mut seen = crate::compat::FxHashSet::default();
        let mut pending = vec![ty];
        while let Some(ty) = pending.pop() {
            if !seen.insert(ty) {
                continue;
            }
            match ty.kind_ref() {
                TyKind::Adt(adt, args) => {
                    if type_ids::is_maybe_uninit_type(adt.did()) {
                        return true;
                    }
                    pending.extend(
                        adt.all_fields()
                            .map(|field| mir_utils::field_ty(self.tcx, field, args)),
                    );
                }
                TyKind::Tuple(fields) => pending.extend(fields.iter()),
                TyKind::Array(element, _) | TyKind::Slice(element) => pending.push(*element),
                _ => {}
            }
        }
        false
    }

    /// Prove a byte range from the layout and values of initialized fields.
    pub(crate) fn initialized_fields_cover(&self, prov: &Provenance, access: u64) -> bool {
        let (id, offset) = self.storage_location(prov.alloc_id, &prov.offset);
        let Some(start) = offset.as_u64() else {
            return false;
        };
        let Some(end) = start.checked_add(access) else {
            return false;
        };
        let Some(ty) = self.alloc(id).element_ty.as_ty() else {
            return false;
        };
        if !matches!(ty.kind_ref(), TyKind::Tuple(..))
            && !matches!(ty.kind_ref(), TyKind::Adt(adt, _) if adt.is_struct())
        {
            return false;
        }
        let Some(layout) = mir_utils::layout_of_ty(self.tcx, self.current_def_id(), ty) else {
            return false;
        };
        let rustc_abi::FieldsShape::Arbitrary { offsets, .. } = &layout.fields else {
            return false;
        };
        let mut fields: Vec<_> = offsets
            .iter()
            .zip(self.aggregate_field_tys(ty))
            .enumerate()
            .filter_map(|(index, (offset, field_ty))| {
                let value = self.load_value(id, ty, &[index])?;
                if value.ty != field_ty || !value.facts.init {
                    return None;
                }
                let size = self.fully_initialized_type_size(field_ty, MAX_FIELD_DEPTH)?;
                let offset = offset.bytes();
                Some((offset, offset.checked_add(size)?))
            })
            .collect();
        fields.sort_unstable();
        let mut covered = start;
        for (field_start, field_end) in fields {
            if field_start > covered {
                break;
            }
            covered = covered.max(field_end);
            if covered >= end {
                return true;
            }
        }
        false
    }

    /// Extract a VmValue from a MIR operand.
    pub(crate) fn value_of_operand(&self, operand: &Operand<'tcx>) -> VmValue<'tcx> {
        match operand {
            Operand::Copy(place) | Operand::Move(place) => {
                let mut value = self
                    .value_of_place(place)
                    .unwrap_or_else(|| self.unknown_value_for_place(place));
                value.facts.received = value.facts.received || self.is_received_place(place);
                if matches!(place.projection.last(), Some(ProjectionElem::Field(field, _)) if field.as_usize() == 0)
                    && matches!(value.ty.kind_ref(), TyKind::Int(_) | TyKind::Uint(_))
                    && let Some(arm) = integer::boost_known_ite_arm(
                        &value.z3_term,
                        &self.path_state.constraints.assertions,
                    )
                {
                    value.z3_term = arm;
                }
                value
            }
            Operand::Constant(constant) => {
                if let Some((def_id, byte_offset)) = mir_scan::static_pointer(self.tcx, constant) {
                    let ty = constant.const_.ty();
                    let offset = self.int(byte_offset);
                    if self.tcx.is_foreign_item(def_id) {
                        let base = Int::new_const(format!(
                            "extern_static_{:?}",
                            self.tcx.def_path_hash(def_id)
                        ));
                        let mut value = VmValue::new(&base + &offset, ty);
                        value.source = ValueSource::ExternalStatic(def_id);
                        return value;
                    }
                    if let Some(&alloc_id) = self.path_state.static_allocs.get(&def_id) {
                        return VmValue {
                            z3_term: &self.alloc(alloc_id).base + &offset,
                            ty,
                            provenance: Some(Provenance {
                                alloc_id,
                                offset,
                                offset_kind: None,
                            }),
                            facts: ValueFacts {
                                non_null: byte_offset == 0,
                                init: true,
                                ..Default::default()
                            },
                            source: ValueSource::None,
                        };
                    }
                }
                // `size_of::<T>()` / `align_of::<T>()` lower to the
                // `SizedTypeProperties::SIZE`/`::ALIGN` associated consts for a
                // generic `T`.  Bind them to the shared symbolic `sizeof_T` /
                // `align_T` (created by `size_sym`/`align_sym` during
                // `init_parameters`) so they agree with allocation sizes and
                // pointer strides instead of being unrelated fresh constants.
                if let rustc_middle::mir::Const::Unevaluated(uneval, _) = constant.const_
                    && let Some(ty) = uneval.args.types().next()
                    && let Some(property) = sized_type_property(self.tcx, uneval.def)
                {
                    let term = match property {
                        SizedTypeProperty::IsZst => {
                            let size = self.size_sym_read(ty);
                            Some(size.eq(&self.int(0)).ite(&self.int(1), &self.int(0)))
                        }
                        SizedTypeProperty::Size => Some(self.size_sym_read(ty)),
                        SizedTypeProperty::Align => Some(self.align_sym_read(ty)),
                        SizedTypeProperty::Layout => None,
                    };
                    if let Some(term) = term {
                        return VmValue::new(term, constant.const_.ty());
                    }
                }
                let int_val =
                    mir_utils::eval_const_bits(self.tcx, self.current_def_id(), constant.const_);
                let enum_variant = mir_utils::const_destructure(self.tcx, &constant.const_)
                    .and_then(|(variant, _)| variant)
                    .or_else(|| {
                        let TyKind::Adt(adt, args) = constant.const_.ty().kind() else {
                            return None;
                        };
                        (int_val == Some(0)
                            && crate::def_ids::diagnostic_api::is_option(self.tcx, adt.did())
                            && matches!(args.type_at(0).kind(), TyKind::Ref(..)))
                        .then_some(0)
                    });
                let ty = constant.const_.ty();
                let term = int_val
                    .and_then(|bits| self.scalar_bits_term(ty, bits))
                    .unwrap_or_else(|| Int::new_const(format!("const_{:?}", constant.const_)));
                let enum_discriminant = enum_variant.and_then(|variant| {
                    self.variant_discriminant_term(ty, VariantIdx::from_usize(variant as usize))
                });
                // rustc validates a reference constant when it evaluates it,
                // so, like a borrow, it is non-null and aligned to its pointee.
                let mut facts = match ty.kind_ref() {
                    TyKind::Ref(_, pointee, _) => ValueFacts {
                        non_null: true,
                        align_n: Some(self.align_sym_read(*pointee)),
                        ..Default::default()
                    },
                    _ => ValueFacts::default(),
                };
                facts.received = true;
                self.restrict_shared_writes(ty, &term, None, &mut facts);
                VmValue {
                    z3_term: term,
                    ty,
                    provenance: None,
                    facts,
                    source: if let Some(term) = enum_discriminant {
                        ValueSource::KnownDiscriminant(term)
                    } else {
                        ValueSource::None
                    },
                }
            }
            Operand::RuntimeChecks(_) => VmValue::new(
                Int::fresh_const("runtime_checks"),
                self.frame_body().local_decls[Local::from_usize(0)].ty,
            ),
        }
    }

    fn integer_byte(&self, term: &Int, size: u64, offset: u64) -> Int {
        let shift = self.byte_index(size, offset) * 8;
        let divisor = integer::u128_term(1u128 << shift);
        term.div(&divisor).modulo(&self.int(256)).simplify()
    }

    pub(super) fn write_integer_bytes(
        &mut self,
        id: AllocId,
        offset: &Int,
        value: &VmValue<'tcx>,
    ) -> bool {
        let Some(layout) = self.integer_layout(value.ty) else {
            return false;
        };
        let size = u64::from(layout.bits) / 8;
        for i in 0..size {
            let byte = self.integer_byte(&value.z3_term, size, i);
            self.byte_write(id, &(offset + self.int(i)), &byte);
        }
        true
    }

    /// Extract an integer byte without interpreting padding or pointer bits.
    fn byte_from_field(&self, alloc_id: AllocId, mut offset: u64) -> Option<Int> {
        let root = self.alloc(alloc_id).element_ty.as_ty()?;
        let mut ty = root;
        let mut path = Vec::new();
        while !matches!(ty.kind_ref(), TyKind::Int(_) | TyKind::Uint(_)) {
            let (index, field, relative) = self.field_containing_byte(ty, offset)?;
            path.push(index);
            ty = field;
            offset = relative;
        }
        let value = self.load_value(alloc_id, root, &path).or_else(|| {
            // Shared inputs can carry fields on the argument's stack slot.
            let env = crate::compat::typing_env_post_analysis(self.tcx, self.current_def_id());
            if path.is_empty() || !root.is_freeze(self.tcx, env) {
                return None;
            }
            self.frame_body().args_iter().find_map(|local| {
                let arg = self.local_value(local)?;
                let prov = arg.provenance.as_ref()?;
                if prov.alloc_id != alloc_id || prov.offset.simplify().as_u64() != Some(0)
                    || !matches!(arg.ty.kind_ref(), TyKind::Ref(_, inner, Mutability::Not) if *inner == root) {
                    return None;
                }
                self.field_value(local, &path)
            })
        })?;
        let size = self.known_size_of_ty(ty)?;
        if value.ty != ty || offset >= size || !value.facts.init {
            return None;
        }
        Some(self.integer_byte(&value.z3_term, size, offset))
    }

    /// Read a materialized array through its allocation, independent of the
    /// local or reference used to access it. Explicit writes override repeats.
    fn array_element_value(
        &self,
        alloc_id: AllocId,
        array_ty: Ty<'tcx>,
        index: &Int,
    ) -> Option<VmValue<'tcx>> {
        let TyKind::Array(element_ty, length) = array_ty.kind_ref() else {
            return None;
        };
        let length = length.try_to_target_usize(self.tcx)?;
        let repeated = self.load_value(alloc_id, array_ty, &[ARRAY_INDEX_MAX]);
        let elements: Vec<_> = self
            .content(alloc_id)
            .values
            .iter()
            .filter_map(|((ty, path), value)| {
                let [element] = path.as_slice() else {
                    return None;
                };
                (*ty == array_ty && *element != ARRAY_INDEX_MAX && (*element as u64) < length)
                    .then_some((*element, value))
            })
            .collect();
        if repeated.is_none() && elements.len() as u64 != length {
            return None;
        }
        let mut term = repeated
            .map(|value| value.z3_term.clone())
            .unwrap_or_else(|| Int::fresh_const("array_index"));
        for (element, value) in elements {
            term = index
                .eq(&self.int(element as u64))
                .ite(&value.z3_term, &term);
        }
        Some(VmValue::new(term, *element_ty))
    }

    /// Look up the value stored at a MIR place.
    pub(crate) fn value_of_place(&self, place: &Place<'tcx>) -> Option<VmValue<'tcx>> {
        self.record_place_read(place);
        if place.projection.is_empty() {
            return self.local_value(place.local).cloned();
        }
        let place_ty = place.ty(self.frame_body(), self.tcx).ty;
        if matches!(&place.projection[..], [ProjectionElem::Deref]) {
            return self.read_dereference(place, place_ty);
        }
        let mut has_downcast = false;
        let mut field_path = Vec::new();
        let mut index_count = 0;
        for projection in place.projection.iter() {
            match projection.kind() {
                ProjectionElem::Downcast(..) => has_downcast = true,
                ProjectionElem::Field(field, _) => field_path.push(field.as_usize()),
                ProjectionElem::Index(_) | ProjectionElem::ConstantIndex { .. } => index_count += 1,
                _ => {}
            }
        }
        if has_downcast && let Some(location) = self.resolve_place(place) {
            return self.read_location(&location, place_ty);
        }
        if index_count > 0 {
            if !field_path.is_empty() {
                // A mixed projection must not fall back to a field of the whole array.
                return Some(
                    self.read_indexed_field(place, place_ty)
                        .unwrap_or_else(|| self.unknown_value_for_place(place)),
                );
            }
            if matches!(
                place.projection.last()?.kind(),
                ProjectionElem::Index(_) | ProjectionElem::ConstantIndex { .. }
            ) && let Some(value) = self.read_indexed_place(place, place_ty, index_count)
            {
                return Some(value);
            }
        }
        if !field_path.is_empty() {
            return self.read_projected_field(place, place_ty, &field_path, has_downcast);
        }
        let mut base = self.local_value(place.local)?.clone();
        if has_downcast {
            return Some(self.unknown_value_for_place(place));
        }
        base.ty = place_ty;
        Some(base)
    }

    fn record_place_read(&self, place: &Place<'tcx>) {
        if place
            .projection
            .iter()
            .any(|projection| matches!(projection, ProjectionElem::Deref))
            && let Some(alloc_id) = self
                .local_value(place.local)
                .and_then(VmValue::provenance_alloc_id)
        {
            self.record_memory_use(alloc_id, place.local);
        }
        if self.path_state.memory_events.is_some()
            && let Some(alloc_id) = self.local_alloc_id(place.local)
        {
            let base = self
                .local_value(place.local)
                .and_then(VmValue::provenance_alloc_id);
            if [Some(alloc_id), base]
                .into_iter()
                .flatten()
                .any(|id| !self.content(self.root_alloc(id)).dropped_values.is_empty())
                && let Some(address) = self.allocated_place_address(place)
                && let Some(provenance) = &address.provenance
            {
                self.record_typed_value_use(provenance, address.ty, place.local);
            }
        }
    }

    /// Resolve ordinary field chains including nested downcasts. Indexed
    /// and reinterpreted storage use the byte/index machinery instead.
    pub(super) fn resolve_place(&self, place: &Place<'tcx>) -> Option<FieldLocation<'tcx>> {
        let projection = mir_utils::field_projection(place)?;
        let (id, root, mut path, mut variants) = if projection.indirect {
            let pointer = self.local_value(place.local)?;
            let prov = pointer.provenance.as_ref()?;
            let root = self.alloc(prov.alloc_id).element_ty.as_ty()?;
            let target = mir_utils::pointee_ty(pointer.ty)?;
            let offset = prov.offset.simplify().as_u64()?;
            if offset == 0 && root == target {
                (prov.alloc_id, root, Vec::new(), Vec::new())
            } else if let Some((id, ty, prefix, tags)) = self.borrowed_variant_field(pointer) {
                (id, ty, prefix.to_vec(), tags.to_vec())
            } else {
                let prefix = self.field_path_at_offset(root, offset, target, false)?;
                (prov.alloc_id, root, prefix, Vec::new())
            }
        } else {
            (
                self.local_alloc_id(place.local)?,
                self.frame_body().local_decls[place.local].ty,
                Vec::new(),
                Vec::new(),
            )
        };
        if self.allocation_is_dead(id) || !matches!(self.alloc(id).kind, AllocKind::Object) {
            return None;
        }
        let base = path.len();
        variants.extend(
            projection
                .variants
                .into_iter()
                .map(|(depth, variant)| (base + depth, variant)),
        );
        path.extend(projection.fields);
        Some(FieldLocation {
            id,
            root,
            reference: (projection.indirect && base == 0).then_some(place.local),
            path,
            variants,
        })
    }

    pub(super) fn read_location(
        &self,
        location: &FieldLocation<'tcx>,
        ty: Ty<'tcx>,
    ) -> Option<VmValue<'tcx>> {
        self.read_variant_path(&location.path, &location.variants, ty, |path| {
            // Reference parameters can carry fields materialized from their
            // contracts before the allocation has a corresponding typed slot.
            self.load_value(location.id, location.root, path)
                .or_else(|| {
                    if path.is_empty() {
                        return None;
                    }
                    self.field_value(location.reference?, path)
                })
        })
    }

    fn read_variant_path<'a>(
        &self,
        fields: &[usize],
        variants: &[(usize, VariantIdx)],
        place_ty: Ty<'tcx>,
        read: impl Fn(&[usize]) -> Option<&'a VmValue<'tcx>>,
    ) -> Option<VmValue<'tcx>>
    where
        'tcx: 'a,
    {
        let mut selected = None;
        let mut variants = variants.iter().copied().peekable();
        for (depth, &index) in fields.iter().enumerate() {
            let variant = variants
                .next_if(|(at, _)| *at == depth)
                .map(|(_, variant)| variant);
            let container = read(&fields[..depth]).or(selected.as_ref());
            if let (Some(variant), Some(container)) = (variant, container)
                && let Some(current) = container.discriminant()
                && let Some(target) = self.variant_discriminant_term(container.ty, variant)
                && current.eq(&target).simplify().as_bool() == Some(false)
            {
                return None;
            }
            selected = container.and_then(|value| {
                value
                    .input_payload(self.tcx, variant.map(|v| v.as_usize()), index)
                    .or_else(|| {
                        let variant = variant?.as_usize();
                        value.nonzero_payload(variant, index).or_else(|| {
                            (index == 0)
                                .then(|| self.transparent_enum_payload_value(value, variant))
                                .flatten()
                        })
                    })
            });
        }
        read(fields)
            .filter(|v| v.ty == place_ty)
            .cloned()
            .or_else(|| selected.filter(|v| v.ty == place_ty))
    }

    fn read_dereference(
        &self,
        place: &Place<'tcx>,
        declared_ty: Ty<'tcx>,
    ) -> Option<VmValue<'tcx>> {
        let pointer = self.local_value(place.local)?;
        if matches!(pointer.ty.kind_ref(), TyKind::Ref(_, ty, rustc_hir::Mutability::Not) if *ty == declared_ty)
            && let ValueSource::BorrowedInteger(term) = &pointer.source
        {
            return Some(VmValue::new(term.clone(), declared_ty));
        }
        let place_ty = if mir_utils::ty_has_type_param(declared_ty) {
            mir_utils::pointee_ty(pointer.ty)
                .filter(|ty| !mir_utils::ty_has_type_param(*ty))
                .unwrap_or(declared_ty)
        } else {
            declared_ty
        };
        if let Some(provenance) = &pointer.provenance {
            let stored_ty = self.alloc(provenance.alloc_id).element_ty.as_ty();
            let offset = provenance.offset.simplify().as_u64();
            if stored_ty == Some(place_ty)
                && let Some(offset) = offset
                && let Some(size) = self.known_size_of_ty(place_ty)
                && size != 0
                && offset % size == 0
            {
                let value = self.path_state.mem_units[provenance.alloc_id.0]
                    .content
                    .values
                    .iter()
                    .find_map(|((ty, path), value)| {
                        (matches!(ty.kind_ref(), TyKind::Array(elem, _) if *elem == place_ty)
                            && path.as_slice() == [offset as usize / size as usize])
                        .then_some(value.clone())
                    });
                if let Some(value) = value {
                    return Some(value);
                }
            }
            // A dereference of a borrowed aggregate reads its stored value, not the
            // reference's address. Inlined generic MIR may retain generic ADT args.
            if let Some((id, ty, path, variants)) = self.borrowed_variant_field(pointer) {
                return self
                    .read_variant_path(path, variants, place_ty, |p| self.load_value(id, ty, p));
            }
            if offset == Some(0)
                && let Some(stored_ty) = stored_ty
                && (stored_ty == place_ty
                    || matches!((stored_ty.kind_ref(), place_ty.kind_ref()),
                (TyKind::Adt(stored, _), TyKind::Adt(expected, _)) if stored.did() == expected.did()))
                && let Some(mut value) = self
                    .load_value(provenance.alloc_id, stored_ty, &[])
                    .cloned()
            {
                value.ty = place_ty;
                return Some(value);
            }
        }
        if matches!(
            place_ty.kind_ref(),
            TyKind::Int(_)
                | TyKind::Uint(_)
                | TyKind::Bool
                | TyKind::Char
                | TyKind::Float(_)
                | TyKind::Ref(..)
                | TyKind::RawPtr(..)
        ) || matches!(place_ty.kind_ref(), TyKind::Adt(adt, _) if type_ids::is_std_nonnull(adt.did()))
        {
            if let Some(provenance) = &pointer.provenance
                && let Some(size) = self.known_size_of_ty(place_ty)
                && let Some((id, index)) =
                    self.storage_index_at_offset(provenance.alloc_id, &provenance.offset, size)
                && let Some(value) = self.read_resolved_element(id, index, place_ty)
            {
                return Some(value);
            }
            if let Some(value) = self.read_field_allocation(pointer, place_ty) {
                return Some(value);
            }
            if let Some(provenance) = &pointer.provenance
                && provenance.offset.simplify().as_u64() == Some(0)
                && let Some(value) = self.load_value(provenance.alloc_id, place_ty, &[])
            {
                return Some(value.clone());
            }
            if let Some(provenance) = &pointer.provenance
                && let Some(value) =
                    self.shared_input_scalar(provenance.alloc_id, &provenance.offset, place_ty)
            {
                return Some(value);
            }
            if let Some(provenance) = &pointer.provenance
                && let Some(value) = self.read_integer_view(provenance, place_ty)
            {
                return Some(value);
            }
            // A loaded pointer is distinct from the address of its storage slot.
            return Some(self.unknown_value_for_place(place));
        }
        let mut value = pointer.clone();
        value.ty = place_ty;
        Some(value)
    }

    fn read_projected_field(
        &self,
        place: &Place<'tcx>,
        place_ty: Ty<'tcx>,
        field_path: &[usize],
        has_downcast: bool,
    ) -> Option<VmValue<'tcx>> {
        let is_pure_field = place.projection.iter().all(|p| {
            matches!(
                p.kind(),
                ProjectionElem::Field(..) | ProjectionElem::Downcast(..)
            )
        });
        let deref_field = place
            .projection
            .iter()
            .any(|p| matches!(p.kind(), ProjectionElem::Deref))
            && place.projection.iter().all(|p| {
                matches!(
                    p.kind(),
                    ProjectionElem::Field(..)
                        | ProjectionElem::Deref
                        | ProjectionElem::Subslice { .. }
                )
            });
        if (is_pure_field || deref_field || self.local_value(place.local).is_some())
            && let Some(value) = self.field_value(place.local, field_path)
        {
            return Some(value.clone());
        }
        if is_pure_field
            && !has_downcast
            && let Some(base) = self.local_value(place.local)
            && matches!(base.source, ValueSource::EnumInput { .. })
        {
            return field_path.iter().try_fold(base.clone(), |value, &index| {
                value.input_payload(self.tcx, None, index)
            });
        }
        if deref_field && let Some(value) = self.read_pointee_field(place, place_ty, field_path) {
            return Some(value);
        }
        if is_pure_field || deref_field {
            if let Some(base_val) = self.local_value(place.local)
                && Self::is_len_field_read(base_val.ty, field_path)
                && let Some(len) = self.len_from_value(base_val)
            {
                return Some(VmValue::new(len, place_ty));
            }
        }
        if is_pure_field && !has_downcast {
            // Only the pointer representation of a wrapper shares its address.
            if let Some(base_val) = self.local_value(place.local)
                && let Some(ref prov) = base_val.provenance
                && self.pointer_representation_path(base_val.ty, field_path)
            {
                let source = match &base_val.source {
                    ValueSource::SliceLen(_) => base_val.source.clone(),
                    _ => ValueSource::None,
                };
                return Some(VmValue {
                    z3_term: base_val.z3_term.clone(),
                    ty: place_ty,
                    provenance: Some(prov.clone()),
                    facts: base_val.facts.clone(),
                    source,
                });
            }
            return None;
        }
        if deref_field {
            if let [ProjectionElem::Deref, ProjectionElem::Field(field, _)] = &place.projection[..]
                && let Some(pointer) = self.local_value(place.local)
                && let Some(element) = mir_utils::pointee_ty(pointer.ty)
                && let Some(provenance) = &pointer.provenance
                && let Some(value) = self.shared_input_field(
                    provenance.alloc_id,
                    &provenance.offset,
                    element,
                    field.as_usize(),
                )
                && value.ty == place_ty
            {
                return Some(value);
            }
            // An unread pointer field cannot inherit the allocation of its container.
            if matches!(place_ty.kind_ref(), TyKind::Ref(..) | TyKind::RawPtr(..))
                || self.transparent_wrapped_ptr_pointee(place_ty).is_some()
            {
                return Some(self.unknown_value_for_place(place));
            }
        }
        let base = self.local_value(place.local)?;
        if has_downcast
            || matches!(
                place_ty.kind_ref(),
                TyKind::Int(_) | TyKind::Uint(_) | TyKind::Bool | TyKind::Char | TyKind::Float(_)
            )
        {
            return Some(self.unknown_value_for_place(place));
        }
        let mut value = base.clone();
        value.ty = place_ty;
        Some(value)
    }

    fn read_pointee_field(
        &self,
        place: &Place<'tcx>,
        place_ty: Ty<'tcx>,
        field_path: &[usize],
    ) -> Option<VmValue<'tcx>> {
        if let Some(location) = self.resolve_place(place) {
            let value = self.read_location(&location, place_ty);
            if value.is_some() || !location.variants.is_empty() {
                return value;
            }
        }
        if let Some(address) = self.allocated_place_address(place) {
            if let Some(value) = self.read_field_allocation(&address, place_ty) {
                return Some(value);
            }
            if let Some(prov) = &address.provenance
                && self
                    .alloc(self.root_alloc(prov.alloc_id))
                    .element_ty
                    .as_ty()
                    .is_some_and(|t| t.is_integral())
                && let Some(value) = self.read_integer_view(prov, place_ty)
            {
                return Some(value);
            }
        }
        // Resolve a Deref+Field access through the pointee allocation's
        // per-allocation field tracking (e.g. `(*leaf).len` → the
        // `LeafNode.len` field value materialized by
        // `decompose_pointee_fields`).  The viewed type (pointee) is part
        // of the key so reinterpret casts (e.g. `LeafNode` → `InternalNode`)
        // resolve to the right field view.
        if let Some(base_val) = self.local_value(place.local)
            && let Some(alloc_id) = base_val.provenance_alloc_id()
        {
            let view_ty = mir_utils::pointee_ty(base_val.ty).unwrap_or(base_val.ty);
            if let Some(val) = self.load_value(alloc_id, view_ty, field_path).cloned() {
                return Some(val);
            }
            // A reference can point into a single-field aggregate such
            // as ManuallyDrop<T>; its fields retain the aggregate's view.
            if let Some(root_ty) = self.alloc(alloc_id).element_ty.as_ty()
                && let TyKind::Adt(adt, args) = root_ty.kind_ref()
                && !adt.is_enum()
                && adt.non_enum_variant().fields.len() == 1
                && let Some(field) = adt.non_enum_variant().fields.iter().next()
                && mir_utils::field_ty(self.tcx, field, args) == view_ty
            {
                let mut path = vec![0];
                path.extend(field_path);
                if let Some(val) = self.load_value(alloc_id, root_ty, &path).cloned() {
                    return Some(val);
                }
                return Some(self.unknown_value_for_place(place));
            }
        }
        None
    }

    /// Convert a field/index projection to a key for the local value map.
    /// Symbolic indices select the repeated array element when available.
    fn indexed_field_path(&self, place: &Place<'tcx>, require_binding: bool) -> Option<Vec<usize>> {
        place
            .projection
            .iter()
            .map(|projection| match projection {
                ProjectionElem::Field(field, _) => Some(field.as_usize()),
                ProjectionElem::Index(local) => {
                    let index = self.local_value(local);
                    if require_binding && index.is_none() {
                        return None;
                    }
                    Some(
                        index
                            .and_then(|v| v.z3_term.simplify().as_u64())
                            .and_then(|n| usize::try_from(n).ok())
                            .unwrap_or(ARRAY_INDEX_MAX),
                    )
                }
                ProjectionElem::ConstantIndex {
                    offset,
                    from_end: false,
                    ..
                } => usize::try_from(offset).ok(),
                _ => None,
            })
            .collect()
    }

    fn read_indexed_field(&self, place: &Place<'tcx>, place_ty: Ty<'tcx>) -> Option<VmValue<'tcx>> {
        if let Some(value) = self
            .allocated_place_address(place)
            .and_then(|address| self.read_field_allocation(&address, place_ty))
        {
            return Some(value);
        }
        let alloc = self.local_alloc_id(place.local)?;
        let path = self.indexed_field_path(place, true)?;
        let content = self.content(alloc);
        if content.indexed_elements_modified
            && (path.contains(&ARRAY_INDEX_MAX) || !content.indexed_elements.is_empty())
        {
            return None;
        }
        self.field_value(place.local, &path)
            .filter(|value| value.ty == place_ty)
            .cloned()
    }

    fn read_indexed_place(
        &self,
        place: &Place<'tcx>,
        place_ty: Ty<'tcx>,
        index_count: usize,
    ) -> Option<VmValue<'tcx>> {
        let provenance = self
            .allocated_place_address(place)
            .and_then(|a| a.provenance);
        let target = provenance
            .as_ref()
            .and_then(|p| self.indexed_target_at(p, place_ty));
        let modified = target
            .as_ref()
            .is_some_and(|(id, _)| self.content(*id).indexed_elements_modified);
        if let Some((alloc_id, index)) = &target {
            let offset = Int::mul(&[index, &self.size_sym_read(place_ty)]);
            if let Some(value) = self.shared_input_scalar(*alloc_id, &offset, place_ty) {
                return Some(value);
            }
        }
        let indexed_value = matches!(place_ty.kind_ref(), TyKind::RawPtr(..) | TyKind::Ref(..))
            || index_count > 1
            || modified;
        if indexed_value {
            if let Some((alloc_id, index)) = &target
                && let Some(value) = self.read_resolved_element(*alloc_id, index.clone(), place_ty)
            {
                return Some(value);
            }
            if modified {
                return Some(self.unknown_value_for_place(place));
            }
            if let Some(alloc_id) = self.local_alloc_id(place.local)
                && !self.content(alloc_id).indexed_elements_modified
                && let Some(path) = self.indexed_field_path(place, false)
                && let Some(value) = self.field_value(place.local, &path)
            {
                return Some(value.clone());
            }
        }
        let (proj, prefix) = place.projection.split_last()?;
        let prefix_is_deref = prefix
            .iter()
            .all(|p| matches!(p.kind(), ProjectionElem::Deref));
        let base = self.local_value(place.local);
        // A direct dynamic index may be materialized even without a whole-array value.
        if prefix_is_deref
            && (!indexed_value && base.is_some()
                || prefix.is_empty() && matches!(proj, ProjectionElem::Index(_)))
        {
            let index = match proj {
                ProjectionElem::Index(local) => self
                    .local_value(*local)
                    .and_then(|v| v.z3_term.simplify().as_u64()),
                ProjectionElem::ConstantIndex {
                    offset,
                    from_end: false,
                    ..
                } => Some(*offset),
                _ => None,
            };
            if let Some(index) = index
                && let Some(value) = self.field_value(place.local, &[index as usize])
                && value.ty == place_ty
            {
                return Some(value.clone());
            }
        }
        if indexed_value {
            return Some(self.unknown_value_for_place(place));
        }
        let base = base?;
        if prefix_is_deref {
            if let ProjectionElem::Index(local) = proj
                && let Some(index_value) = self.local_value(*local)
                && matches!(
                    place_ty.kind_ref(),
                    TyKind::Int(_) | TyKind::Uint(_) | TyKind::Bool | TyKind::Char
                )
            {
                let declared_ty = self.frame_body().local_decls[place.local].ty;
                let array_view = match (declared_ty.kind_ref(), &place.projection[..]) {
                    (TyKind::Array(..), [ProjectionElem::Index(_)]) => self
                        .path_state
                        .current_frame
                        .local_alloc
                        .get(&place.local)
                        .map(|&id| (id, declared_ty)),
                    (
                        TyKind::Ref(_, inner, _),
                        [ProjectionElem::Deref, ProjectionElem::Index(_)],
                    ) if matches!(inner.kind(), TyKind::Array(..)) => base
                        .provenance
                        .as_ref()
                        .filter(|prov| prov.offset.simplify().as_u64() == Some(0))
                        .map(|prov| (prov.alloc_id, *inner)),
                    _ => None,
                };
                if let Some((alloc_id, array_ty)) = array_view
                    && let Some(value) =
                        self.array_element_value(alloc_id, array_ty, &index_value.z3_term)
                {
                    return Some(value);
                }
            }
        }
        if let Some(provenance) = provenance
            && let Some(value) = self.read_integer_view(&provenance, place_ty)
        {
            return Some(value);
        }
        Some(self.unknown_value_for_place(place))
    }

    /// Prefer written bytes, falling back to materialized scalar fields when the
    /// byte array still contains the uninitialized sentinel.
    fn read_integer_view(&self, provenance: &Provenance, ty: Ty<'tcx>) -> Option<VmValue<'tcx>> {
        let layout = self.integer_layout(ty)?;
        let (id, offset) = self.storage_location(provenance.alloc_id, &provenance.offset);
        if layout.bits > 8 {
            let term = self.term_from_bytes(id, &offset, ty)?;
            return Some(VmValue::new(term, ty));
        }
        let byte = self.initialized_byte(id, &offset).or_else(|| {
            if self.content(id).indexed_elements_modified {
                return None;
            }
            self.byte_from_field(id, offset.as_u64()?)
        })?;
        Some(VmValue::new(layout.wrap(&byte).simplify(), ty))
    }

    /// Create an unknown value for a place.
    ///
    /// The value carries no `non_null` (or any other) assumption: a raw pointer
    /// whose provenance was lost may still be null, so assuming non-null here
    /// would let `NonNull`/null-guard checks pass unsoundly.
    pub(crate) fn unknown_value_for_place(&self, place: &Place<'tcx>) -> VmValue<'tcx> {
        let ty = place.ty(self.frame_body(), self.tcx).ty;
        VmValue::new(Int::fresh_const("unknown"), ty)
    }
}
