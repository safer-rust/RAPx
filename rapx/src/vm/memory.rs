//! Symbolic memory model for the VM.

pub(crate) mod range;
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

use crate::def_ids::{lang_api, type_ids};
use crate::limit::MAX_FIELD_DEPTH;
use crate::util::{mir_scan, mir_utils};
use rustc_abi::{BackendRepr, VariantIdx};
use rustc_hir::def_id::DefId;
use rustc_middle::{
    mir::{Local, Operand, Place, ProjectionElem, Rvalue},
    ty::{IntTy, Mutability, Ty, TyKind, UintTy},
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

impl MemoryContent<'_> {
    fn clear_write_evidence(&mut self) {
        self.facts.moved_out_owner = None;
        self.facts.cstr_trusted.clear();
        self.facts.utf8_trusted.clear();
        self.typed_facts.clear();
        self.copied_prefix = None;
        self.facts.written_pointee_ty = None;
    }

    pub(super) fn forget_values(&mut self) {
        self.clear_write_evidence();
        self.element_facts = Default::default();
        self.values.clear();
        self.indexed_elements.clear();
        self.indexed_elements_modified = true;
        self.clear_byte_writes();
        self.facts.subslice_transmute_to = None;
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
        let size = self.size_of_ty(ty);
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
        let size = self.size_of_ty(ty);
        if size == 0 {
            return None;
        }
        let stride = self.int(size);
        let (root, offset) = self.storage_location(alloc_id, &(index * &stride));
        self.path_implies(&offset.rem(&stride).eq(&self.int(0)))
            .then(|| (root, offset.div(&stride).simplify()))
    }

    pub(crate) fn enable_memory_events(&mut self) {
        self.path_state.memory_events = Some(RefCell::default());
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
                    if count.checked_mul(elem_ranges.len() as u64)? > 64 {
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
        use safety_tags::spec::WriteAccess as Writable;
        let is_zero = |term: &Int| self.path_implies(&term.eq(&self.int(0)));
        if count.is_some_and(is_zero) {
            return Some(true);
        }
        let pointee = mir_utils::pointee_ty(pointer.ty);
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
        if !local_target && !inline_target && !allocated_target && !scratch_target {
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
        let Some(source_initialized) =
            self.copy_source_initialized(source, source_value.as_ref(), pointee_ty, &count.z3_term)
        else {
            self.record_unsupported_effect("CopyMemory source initialization unavailable");
            return;
        };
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
        if !source_initialized {
            self.mark_uninit_write(target, pointee_ty, &count.z3_term);
            return;
        }
        self.mark_init_write(target, pointee_ty, &count.z3_term);
        if let Some(prov) = &target.provenance
            && matches!(self.alloc(prov.alloc_id).kind, AllocKind::External { .. })
            && prov.offset.simplify().as_u64() == Some(0)
        {
            self.content_mut(prov.alloc_id).copied_prefix =
                Some((pointee_ty, count.z3_term.clone()));
        }
    }

    /// Whether the `count` values of `ty` that a copy reads through `source` are
    /// initialized, `None` when nothing is known about the payload of a
    /// `MaybeUninit` slot. An untyped copy accepts either state.
    fn copy_source_initialized(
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
        if facts.may_be_uninit {
            return Some(false);
        }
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
        let payload = self.load_value(prov.alloc_id, slot_ty, &[0])?;
        (single
            && prov.offset.simplify().as_u64() == Some(0)
            && payload.facts.init
            && matches!(payload.ty.kind_ref(), TyKind::Adt(def, args)
                if lang_api::matches(self.tcx, def.did(), lang_api::LangItem::ManuallyDrop)
                    && args.type_at(0) == ty))
        .then_some(true)
    }

    /// Check a typed access against a guaranteed initialized prefix. Matching
    /// element types avoids treating padding in initialized values as initialized bytes.
    pub(crate) fn initialized_prefix_covers(
        &self,
        prov: &Provenance,
        ty: Ty<'tcx>,
        count: &Int,
    ) -> bool {
        let Some((prefix_ty, len)) = &self.content(prov.alloc_id).copied_prefix else {
            return false;
        };
        if *prefix_ty != ty {
            return false;
        }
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
            && !snapshot.facts.may_be_uninit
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
        let roots: Vec<_> = (0..self.path_state.mem_units.len())
            .map(AllocId)
            .filter(|&id| {
                self.alloc(id).parent.is_none() && self.write_may_reach(pointer, &written, id)
            })
            .collect();
        for id in (0..self.path_state.mem_units.len()).map(AllocId) {
            if !roots.contains(&self.root_alloc(id)) {
                continue;
            }
            let mut storage_ty = self.alloc(id).element_ty.as_ty();
            while let Some(TyKind::Array(inner, _)) = storage_ty.map(|ty| ty.kind_ref()) {
                storage_ty = Some(*inner);
            }
            let declared_maybe_uninit = storage_ty.is_some_and(|ty| {
                crate::def_ids::strips_to_maybe_uninit(ty)
                    || (crate::def_ids::strips_to_maybe_uninit(value_ty)
                        && mir_utils::pointee_ty(pointer.ty) == Some(ty))
            });
            if !declared_maybe_uninit {
                self.content_mut(id).facts.may_be_uninit = true;
            }
        }
    }

    /// `count` initialized values of `value_ty` written through `pointer` leave
    /// the pointee initialized again once they cover all of its known storage.
    pub(crate) fn mark_init_write(
        &mut self,
        pointer: &VmValue<'tcx>,
        value_ty: Ty<'tcx>,
        count: &Int,
    ) {
        let Some(alloc_id) = pointer.provenance_alloc_id().filter(|&id| {
            self.content(id).facts.may_be_uninit && self.stays_valid(id, pointer, None, count)
        }) else {
            return;
        };
        let written = Int::mul(&[count, &self.size_sym(value_ty)]);
        let regions = match (&self.alloc(alloc_id).kind, &self.alloc(alloc_id).element_ty) {
            (AllocKind::Object, ElementTy::Typed(ty)) => {
                let ty = *ty;
                vec![(self.alloc(alloc_id).base.clone(), self.size_sym(ty))]
            }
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
                self.content_mut(id).facts.may_be_uninit = false;
            }
        }
    }

    /// Whether `bytes` written through `pointer` may change the storage `root`.
    fn write_may_reach(&mut self, pointer: &VmValue<'tcx>, bytes: &Int, root: AllocId) -> bool {
        pointer.provenance_alloc_id().is_some_and(|id| {
            let written = self.root_alloc(id);
            written == root || self.raw_write_may_reach(pointer, written, bytes, root)
        })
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
                .is_some_and(|id| self.content(id).facts.may_be_uninit)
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
        if self.write_indexed_allocation(pointer, value.clone()) {
            return true;
        }
        if self.write_field_allocation(pointer, value.clone()) {
            return true;
        }
        self.write_reinterpreted_integer_allocation(pointer, value)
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
        content.values.clear();
        content.indexed_elements.clear();
        content.indexed_elements_modified = true;
        content.clear_byte_writes();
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
        content.values.clear();
        content.indexed_elements.clear();
        content.indexed_elements_modified = true;
        content.clear_byte_writes();
    }

    fn write_field_allocation(&mut self, pointer: &VmValue<'tcx>, value: VmValue<'tcx>) -> bool {
        let Some(provenance) = pointer.provenance.as_ref() else {
            return false;
        };
        let Some(offset) = provenance.offset.simplify().as_u64() else {
            return false;
        };
        let Some(pointee_ty) = mir_utils::pointee_ty(pointer.ty) else {
            return false;
        };
        if value.ty != pointee_ty {
            return false;
        }
        let local = self
            .path_state
            .current_frame
            .local_alloc
            .iter()
            .find_map(|(local, alloc_id)| (*alloc_id == provenance.alloc_id).then_some(*local));
        let Some(root_ty) = local
            .map(|local| self.frame_body().local_decls[local].ty)
            .or_else(|| self.alloc(provenance.alloc_id).element_ty.as_ty())
        else {
            return false;
        };
        let Some(path) = self.field_path_at_offset(root_ty, offset, pointee_ty, false) else {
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
        let owner_ty = self
            .path_state
            .current_frame
            .local_alloc
            .iter()
            .find_map(|(local, id)| {
                (*id == alloc_id).then(|| self.frame_body().local_decls[*local].ty)
            });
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
            && let size = self.size_of_ty(element_ty)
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
                let TyKind::Adt(adt, args) = ty.kind_ref() else {
                    return None;
                };
                if !adt.repr().transparent() {
                    return None;
                }
                let field = adt
                    .non_enum_variant()
                    .fields
                    .get(rustc_abi::FieldIdx::from_usize(field_index))?;
                let inner = mir_utils::field_ty(self.tcx, field, args);
                if self.field_offset_in_bytes(ty, field_index) != 0
                    || self.size_of_ty(ty) != self.size_of_ty(inner)
                {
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
        let size = self.size_of_ty(element_ty);
        if let Some(index) = offset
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

    fn field_path_at_offset(
        &self,
        ty: Ty<'tcx>,
        offset: u64,
        target_ty: Ty<'tcx>,
        allow_maybe_uninit_inner: bool,
    ) -> Option<Vec<usize>> {
        // Resolve a concrete array element before looking for ADT or tuple fields.
        if let TyKind::Array(element, length) = ty.kind_ref() {
            let size = self.size_of_ty(*element);
            let index = offset.checked_div(size)?;
            if index >= length.try_to_target_usize(self.tcx)? {
                return None;
            }
            let remainder = offset % size;
            // Only reads may reuse a materialized T value at a MaybeUninit<T>
            // element slot; writes still need byte-level initialization tracking.
            let stored_inner = allow_maybe_uninit_inner
                && matches!(element.kind_ref(), TyKind::Adt(adt, args)
                if type_ids::is_maybe_uninit_type(adt.did()) && args.type_at(0) == target_ty);
            let mut path = if remainder == 0 && (*element == target_ty || stored_inner) {
                Vec::new()
            } else {
                self.field_path_at_offset(*element, remainder, target_ty, allow_maybe_uninit_inner)?
            };
            path.insert(0, index as usize);
            return Some(path);
        }
        let fields = match ty.kind_ref() {
            TyKind::Adt(def, args) if !def.is_enum() && !def.is_union() => def
                .non_enum_variant()
                .fields
                .iter()
                .map(|field| mir_utils::field_ty(self.tcx, field, args))
                .collect::<Vec<_>>(),
            TyKind::Tuple(fields) => fields.iter().collect::<Vec<_>>(),
            _ => return None,
        };
        let mut found = None;
        for (index, field_ty) in fields.into_iter().enumerate() {
            let start = self.field_offset_in_bytes(ty, index);
            let size = self.size_of_ty(field_ty);
            if offset < start || offset - start >= size {
                continue;
            }
            let nested = if offset == start && field_ty == target_ty {
                Some(Vec::new())
            } else {
                self.field_path_at_offset(
                    field_ty,
                    offset - start,
                    target_ty,
                    allow_maybe_uninit_inner,
                )
            };
            if let Some(mut nested) = nested {
                nested.insert(0, index);
                if found.is_some() {
                    return None;
                }
                found = Some(nested);
            }
        }
        found
    }

    /// Find the array view and element index for a pointer into a known array.
    fn concrete_array_view(&self, pointer: &VmValue<'tcx>) -> Option<(AllocId, Ty<'tcx>, usize)> {
        let provenance = pointer.provenance.as_ref()?;
        let pointee_ty = mir_utils::pointee_ty(pointer.ty)?;
        let size = self.size_of_ty(pointee_ty);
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
        let element_size = self.size_of_ty(pointee_ty);
        if element_size == 0 {
            return false;
        }
        let index = match &provenance.offset_kind {
            Some(super::state::OffsetKind::Element { index, stride })
                if stride.simplify() == self.int(element_size).simplify() =>
            {
                Some(index.clone())
            }
            _ => provenance.offset.simplify().as_u64().and_then(|offset| {
                (offset % element_size == 0).then(|| self.int(offset / element_size))
            }),
        };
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
        if element_size == 1 && matches!(pointee_ty.kind_ref(), TyKind::Uint(UintTy::U8)) {
            self.byte_write(provenance.alloc_id, &provenance.offset, &value.z3_term);
        } else if self
            .content(self.root_alloc(provenance.alloc_id))
            .byte_array
            .is_some()
        {
            if element_size <= 256 {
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
        if let Some(index) = index {
            self.store_indexed_element(provenance.alloc_id, index, value.clone());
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
        let projected = (|| {
            let mut ty = place.ty(self.frame_body(), self.tcx).ty;
            let mut offset = 0u64;
            for &field in fields {
                let (field_ty, field_offset) = match ty.kind_ref() {
                    TyKind::Array(inner, length) => {
                        if field as u64 >= length.try_to_target_usize(self.tcx)? {
                            return None;
                        }
                        (*inner, (field as u64).checked_mul(self.size_of_ty(*inner))?)
                    }
                    _ => (
                        *self.aggregate_field_tys(ty).get(field)?,
                        self.field_offset_in_bytes(ty, field),
                    ),
                };
                offset = offset.checked_add(field_offset)?;
                ty = field_ty;
            }
            Some((ty, offset))
        })();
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
        let mut option_variant: Option<VariantIdx> = None;

        for proj in place.projection.iter() {
            if let ProjectionElem::Index(local) = proj {
                // Slice addresses use the same symbolic stride as pointer addition,
                // including a zero stride for ZSTs. Arrays retain the stride used
                // when their stack allocation was materialized.
                let (elem_ty, elem_sz) = match current_ty.kind_ref() {
                    TyKind::Slice(e) => (*e, self.contract_size_of(*e)),
                    TyKind::Array(e, _) => (*e, self.int(self.size_of_ty(*e).max(1))),
                    _ => return None,
                };
                let idx = self.local_value(local)?.z3_term.clone();
                let scaled = Int::mul(&[&idx, &elem_sz]);
                term = Int::add(&[&term, &scaled]);
                if let Some(ref mut prov) = provenance {
                    prov.offset = Int::add(&[&prov.offset, &scaled]);
                }
                current_ty = elem_ty;
                indexed = true;
                continue;
            }
            // `slice::first` uses a ConstantIndex projection to form its result reference.
            if let ProjectionElem::ConstantIndex {
                offset, from_end, ..
            } = proj
            {
                let (elem_ty, len) = match current_ty.kind_ref() {
                    TyKind::Array(elem, len) => (*elem, self.const_len_term(len)),
                    TyKind::Slice(elem) => {
                        (*elem, self.len_from_value(self.local_value(place.local)?)?)
                    }
                    _ => return None,
                };
                let index = self.int(offset);
                let index = if from_end {
                    Int::sub(&[&len, &index])
                } else {
                    index
                };
                let stride = self.int(self.size_of_ty(elem_ty).max(1));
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
                    let field_offset = if option_variant.is_some() {
                        // Option's niche payload occupies the enum's storage.
                        0
                    } else {
                        self.field_offset_in_bytes(current_ty, fidx)
                    };
                    let field_off = self.int(field_offset);
                    let field_ty = match current_ty.kind_ref() {
                        TyKind::Adt(adt, args) if adt.is_enum() => {
                            let variant = option_variant.take()?;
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
                    let TyKind::Adt(adt, args) = current_ty.kind() else {
                        return None;
                    };
                    if !crate::def_ids::lang_api::matches(
                        self.tcx,
                        adt.did(),
                        crate::def_ids::lang_api::LangItem::Option,
                    ) || !(matches!(args.type_at(0).kind(), TyKind::Ref(..))
                        || matches!(args.type_at(0).kind(), TyKind::Adt(box_adt, _) if type_ids::is_std_box(box_adt.did())))
                    {
                        return None;
                    }
                    option_variant = Some(variant);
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
        // For arrays, track the element type (not the array type) so that
        // len() computes `size / elem_size` correctly.  When the element size
        // is unknown (a generic `T`), `size_of::<[T; N]>()` collapses to 0, so
        // instead record the element count `N` as a symbolic term — this keeps
        // `len() = size / elem_size` equal to `N`, letting downstream
        // InBound checks (e.g. `get_unchecked_mut(idx)` where `idx < N`) be
        // discharged against the loop's `idx < N` path condition.
        let (size_term, element_ty, slice_len) = match ty.kind_ref() {
            TyKind::Array(elem, const_len) => {
                // Concrete element size (`.max(1)` so a generic `T` collapses to
                // 1 byte, keeping `len() = size / elem_size` equal to the
                // symbolic element count `N`).  Deliberately *not* the symbolic
                // `size_sym(elem)`: materializing `sizeof_MaybeUninit<T>` here
                // would let `access_bytes` read it back as an unbounded access
                // size, breaking `Allocated(&mut MaybeUninit<T>, T, 1)` against
                // the iterator provenance (array_try_from_fn_ext).
                let elem_size = self.size_of_ty(*elem).max(1);
                let n_term = self.const_len_term(const_len);
                let size = match n_term.as_u64() {
                    Some(n) => self.int(n.saturating_mul(elem_size)),
                    None => Int::mul(&[&n_term, &self.int(elem_size)]),
                };
                (size, Some(*elem), Some(n_term))
            }
            _ => (self.object_size_sym(ty), Some(ty), None),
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

    pub(crate) fn field_offset_in_bytes(&self, ty: Ty<'tcx>, field_idx: usize) -> u64 {
        mir_utils::field_offset_in_bytes(
            self.tcx,
            self.path_state.current_frame.current_def_id,
            ty,
            field_idx,
        )
    }

    pub(crate) fn size_of_ty(&self, ty: Ty<'tcx>) -> u64 {
        self.known_size_of_ty(ty).unwrap_or(0)
    }

    /// The size of `ty` when its layout is known; `None` for an unknown layout
    /// such as `[T; N]` with a generic `T`.
    pub(crate) fn known_size_of_ty(&self, ty: Ty<'tcx>) -> Option<u64> {
        if let Some(layout) =
            mir_utils::layout_of_ty(self.tcx, self.path_state.current_frame.current_def_id, ty)
        {
            // The static layout of a DST only describes its sized prefix.
            // A zero-byte prefix does not make a slice a ZST.
            return layout.is_sized().then(|| layout.size.bytes());
        }
        // An array of a zero-sized element is zero-sized for every length.
        match ty.kind_ref() {
            TyKind::Array(elem, _) if self.known_size_of_ty(*elem) == Some(0) => Some(0),
            _ => None,
        }
    }

    pub(crate) fn align_of_ty(&self, ty: Ty<'tcx>) -> u64 {
        mir_utils::layout_of_ty(self.tcx, self.path_state.current_frame.current_def_id, ty)
            .map(|l| mir_utils::layout_align_bytes(&l))
            .unwrap_or(1)
    }

    pub(crate) fn allocation_size(&self, alloc_id: AllocId) -> &Int {
        &self.alloc(alloc_id).size
    }

    pub(crate) fn allocation_base(&self, alloc_id: AllocId) -> &Int {
        &self.alloc(alloc_id).base
    }

    /// Get the element size (in bytes) for a pointer type, peeling
    /// through `*const T`, `*mut T`, `&T`, and `&[T]` to find `size_of(T)`.
    pub(crate) fn pointee_elem_size(&self, ty: Ty<'tcx>) -> u64 {
        let inner = match ty.kind_ref() {
            TyKind::RawPtr(inner_ty, _) | TyKind::Ref(_, inner_ty, _) => *inner_ty,
            _ => ty,
        };
        match inner.kind_ref() {
            TyKind::Slice(elem) => self.size_of_ty(*elem),
            _ => self.size_of_ty(inner),
        }
    }

    /// Element size of `ty` as a symbolic Z3 term.  For concrete types this is
    /// the constant byte size; for a generic type whose `size_of` is unknown
    /// (an unconstrained `T`) it is a single reusable symbolic constant with
    /// `>= 0` (so `T` may be a ZST).  Using the same constant everywhere (ptr
    /// strides, access counts, allocation sizes) lets SMT cancel the factor in
    /// `InBound`.
    pub(crate) fn size_sym(&mut self, ty: Ty<'tcx>) -> Int {
        let ty = peel_slice_elem(self.tcx, ty);
        if let TyKind::Array(elem, count) = ty.kind_ref() {
            let count = self.const_len_term(count);
            let elem_size = self.size_sym(*elem);
            return Int::mul(&[&count, &elem_size]);
        }
        let size = self.size_of_ty(ty);
        if size > 0 || !mir_utils::ty_has_type_param(ty) {
            return self.int(size);
        }
        if let Some(field_ty) = self.transparent_field_ty(ty) {
            return self.size_sym(field_ty);
        }
        if let Some(s) = self.path_state.constraints.term_caches.sizes.get(&ty) {
            return s.clone();
        }
        let s = Int::fresh_const(&format!("sizeof_{ty}"));
        self.path_state
            .constraints
            .term_caches
            .sizes
            .insert(ty, s.clone());
        if mir_utils::frozen_non_zst_param(
            self.tcx,
            self.path_state.current_frame.typing_owner(),
            ty,
        ) {
            self.push_path_constraint(s.gt(0));
        } else {
            self.push_path_constraint(s.ge(0));
        }
        if let TyKind::Adt(def, args) = ty.kind_ref()
            && (def.is_struct() || def.is_union())
        {
            let min_size = def
                .non_enum_variant()
                .fields
                .iter()
                .map(|field| self.size_of_ty(mir_utils::field_ty(self.tcx, field, args)))
                .max()
                .unwrap_or(0);
            if min_size > 0 {
                self.push_path_constraint(s.ge(&self.int(min_size)));
            }
        }
        s
    }

    /// Use the same layout size for object allocations and typed accesses.
    /// If no layout or symbolic size is available, retain the known prefix size.
    pub(super) fn object_size_sym(&mut self, ty: Ty<'tcx>) -> Int {
        let size = self.size_sym(ty);
        if size.as_u64() == Some(0) && self.known_size_of_ty(ty).is_none() {
            return self.struct_size_sym(ty).unwrap_or(size);
        }
        size
    }

    /// The array length `N` as a Z3 term (concrete value or symbolic const
    /// generic).  The symbolic name mirrors `value_of_operand`'s formatting so it
    /// is *identical* to the `const N` term appearing in path conditions.
    pub(crate) fn const_len_term(&self, const_len: &rustc_middle::ty::Const<'tcx>) -> Int {
        match const_len.try_to_target_usize(self.tcx) {
            Some(v) => self.int(v),
            None => Int::new_const(format!(
                "const_{:?}",
                rustc_middle::mir::Const::Ty(self.tcx.types.usize, *const_len)
            )),
        }
    }

    /// Read-only sibling of [`size_sym`](Self::size_sym): returns the symbolic
    /// size for `ty`, falling back to `1` when the symbolic constant has not
    /// been created yet (e.g. a checker invoked before the exec phase created
    /// it).  Non-ZST concrete types return their constant byte size; a concrete
    /// ZST or a not-yet-created generic constant falls back to `1` — a non-zero
    /// element size keeps `size / elem_size` derivations from dividing by zero.
    pub(crate) fn size_sym_read(&self, ty: Ty<'tcx>) -> Int {
        let ty = peel_slice_elem(self.tcx, ty);
        if let TyKind::Array(elem, count) = ty.kind_ref() {
            let count = self.const_len_term(count);
            let elem_size = self.size_sym_read(*elem);
            return Int::mul(&[&count, &elem_size]);
        }
        let size = self.size_of_ty(ty);
        if size > 0 {
            return self.int(size);
        }
        if let Some(field_ty) = self.transparent_field_ty(ty) {
            return self.size_sym_read(field_ty);
        }
        self.path_state
            .constraints
            .term_caches
            .sizes
            .get(&ty)
            .cloned()
            .unwrap_or_else(|| self.int(1))
    }

    /// `sizeof_T <= isize::MAX` for each symbolic size: no value is larger.
    /// Only size bounds (`ValidNum`) need it, and adding it to every path
    /// condition slows down unrelated nonlinear queries.
    pub(crate) fn size_upper_bounds(&self) -> Vec<Bool> {
        self.path_state
            .constraints
            .term_caches
            .sizes
            .values()
            .map(|s| s.le(&self.isize_max()))
            .collect()
    }

    /// `size_of::<ty>()` as a contract term: the exact size when the layout is
    /// known (0 for a ZST), otherwise the shared symbolic size from `size_sym`.
    pub(crate) fn contract_size_of(&self, ty: Ty<'tcx>) -> Int {
        if mir_utils::ty_has_type_param(ty) {
            self.size_sym_read(ty)
        } else {
            self.int(self.size_of_ty(ty))
        }
    }

    /// The field whose layout a generic `repr(transparent)` type has, such as
    /// `T` in `ManuallyDrop<T>`: its only field that is not a known ZST.
    fn transparent_field_ty(&self, ty: Ty<'tcx>) -> Option<Ty<'tcx>> {
        let TyKind::Adt(def, args) = ty.kind_ref() else {
            return None;
        };
        if def.is_enum() || !def.repr().transparent() {
            return None;
        }
        let mut fields = def
            .non_enum_variant()
            .fields
            .iter()
            .map(|field| mir_utils::field_ty(self.tcx, field, args))
            .filter(|field_ty| {
                mir_utils::ty_has_type_param(*field_ty) || self.size_of_ty(*field_ty) > 0
            });
        let field_ty = fields.next()?;
        fields.next().is_none().then_some(field_ty)
    }

    /// The *symbolic* element-size term of `alloc_id`'s element type, when it is
    /// a generic type parameter (so it may be `0` for a ZST or `≥ 1` for a
    /// non-ZST).  Returns `None` for concrete element types, where the size is a
    /// known constant and no case split is needed.
    pub(crate) fn generic_elem_size(&self, alloc_id: AllocId) -> Option<Int> {
        let elem_ty = self.alloc(alloc_id).element_ty.as_ty()?;
        if !mir_utils::ty_has_type_param(elem_ty) {
            return None;
        }
        let s = self.size_sym_read(elem_ty);
        if s.simplify().as_u64().is_some() {
            return None;
        }
        Some(s)
    }

    /// Alignment of `ty` as a symbolic Z3 term.  For a concrete type this is
    /// the constant byte alignment; for a generic type it is a reusable
    /// symbolic constant `align_T` with `>= 1`, lower-bounded by the trait
    /// bounds' minimum alignment, and linked to the element size by the layout
    /// constraint `sizeof_T % align_T == 0` (a type's size is always a multiple
    /// of its alignment).  For a generic struct, its alignment is additionally
    /// constrained to be a multiple of each field's alignment, so a field
    /// pointer (`(*node).value`) inherits the container's alignment.
    pub(crate) fn align_sym(&mut self, ty: Ty<'tcx>) -> Int {
        let ty = peel_slice_elem(self.tcx, ty);
        if let TyKind::Array(elem, _) = ty.kind_ref() {
            return self.align_sym(*elem);
        }
        let align = self.align_of_ty(ty);
        if align > 1 || !mir_utils::ty_has_type_param(ty) {
            return self.int(align);
        }
        if let Some(field_ty) = self.transparent_field_ty(ty) {
            return self.align_sym(field_ty);
        }
        if let Some(a) = self.path_state.constraints.term_caches.aligns.get(&ty) {
            return a.clone();
        }
        let a = Int::fresh_const(&format!("align_{ty}"));
        self.path_state
            .constraints
            .term_caches
            .aligns
            .insert(ty, a.clone());
        self.push_path_constraint(a.ge(&self.int(1)));
        // Lower bound from the trait bounds (0 for an unconstrained `T`): any
        // implementor is at least this aligned.
        let min_a = mir_utils::min_align_of_generic_param(
            self.tcx,
            self.path_state.current_frame.current_def_id,
            ty,
        );
        if min_a > 1 {
            self.push_path_constraint(a.ge(&self.int(min_a)));
        }
        // Upper bound from the trait bounds (0 for an unconstrained `T`): any
        // implementor is at most this aligned, which is what lets a cross-cast
        // from a *more* aligned source (`&[U]` -> `*const T`) be discharged.
        let max_a = mir_utils::max_align_of_generic_param(
            self.tcx,
            self.path_state.current_frame.current_def_id,
            ty,
        );
        if max_a > 0 {
            self.push_path_constraint(a.le(&self.int(max_a)));
        }
        // A struct's alignment is a multiple of each field's alignment (both
        // are powers of two).  Pointer fields have a *concrete* alignment, so
        // this terminates even for recursively-defined containers.
        if let TyKind::Adt(adt_def, substs) = ty.kind_ref()
            && !adt_def.is_enum()
        {
            let variant = adt_def.non_enum_variant();
            for field in variant.fields.iter() {
                let field_ty = mir_utils::field_ty(self.tcx, field, substs);
                let field_align = self.align_sym(field_ty);
                self.push_path_constraint(a.rem(&field_align).eq(&self.int(0)));
                // Linear lower bound: a struct/union's alignment is at least
                // each field's alignment (both powers of two), so Z3 can
                // decide `align_struct >= align_field` without chaining the
                // nonlinear `% == 0` (e.g. `align_of(MaybeUninit<T>) >=
                // align_of(T)` for `swap`'s scratch slot).
                self.push_path_constraint(a.ge(&field_align));
            }
            // A struct's size is at least the sum of its fields (padding may
            // add more).  This relates the symbolic `sizeof_Struct` constant
            // to the field-sum that `size_of::<Struct>()` lowers to (e.g.
            // `SIZE<LeafNode> + SIZE<[...; 12]>` for `InternalNode`), so
            // `Allocated(p, u8, layout.size)` is discharged against the
            // allocation size.
            if let Some(sum) = self.struct_size_sym(ty) {
                let size = self.size_sym(ty);
                self.push_path_constraint(size.ge(&sum));
            }
        }
        let size = self.size_sym(ty);
        self.push_path_constraint(size.rem(&a).eq(&self.int(0)));
        a
    }

    /// Read-only sibling of [`align_sym`](Self::align_sym): returns the
    /// symbolic alignment for `ty`, falling back to the trait bounds' minimum
    /// alignment when the constant has not been created yet (e.g. a generic `U`
    /// that only appears in a cast/contract, never as an allocation element
    /// type).  Concrete types return their constant alignment.
    pub(crate) fn align_sym_read(&self, ty: Ty<'tcx>) -> Int {
        let ty = peel_slice_elem(self.tcx, ty);
        if let TyKind::Array(elem, _) = ty.kind_ref() {
            return self.align_sym_read(*elem);
        }
        let align = self.align_of_ty(ty);
        if align > 1 {
            return self.int(align);
        }
        if let Some(field_ty) = self.transparent_field_ty(ty) {
            return self.align_sym_read(field_ty);
        }
        if let Some(a) = self.path_state.constraints.term_caches.aligns.get(&ty) {
            return a.clone();
        }
        let min_a = mir_utils::min_align_of_generic_param(
            self.tcx,
            self.path_state.current_frame.current_def_id,
            ty,
        );
        self.int(min_a.max(1))
    }

    /// Size of a struct/ADT as the *sum* of its fields' sizes (each via
    /// [`size_sym`](Self::size_sym)).  This lower-bounds the real layout so a
    /// field reference (`Allocated(&alloc)`) can be discharged against the
    /// struct allocation (`sizeof_A <= 8 + 8 + sizeof_A`).  Returns `None` for
    /// non-ADT or enum types.
    pub(crate) fn struct_size_sym(&mut self, ty: Ty<'tcx>) -> Option<Int> {
        let TyKind::Adt(adt_def, substs) = ty.kind_ref() else {
            return None;
        };
        if adt_def.is_enum() {
            return None;
        }
        let concrete = self.size_of_ty(ty);
        if concrete > 0 {
            return Some(self.int(concrete));
        }
        let variant = adt_def.non_enum_variant();
        let mut total = self.int(0);
        for field in variant.fields.iter() {
            let field_ty = mir_utils::field_ty(self.tcx, field, substs);
            let field_size = self
                .struct_size_sym(field_ty)
                .unwrap_or_else(|| self.size_sym(field_ty));
            total = Int::add(&[&total, &field_size]);
        }
        Some(total)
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
        let size = self.size_of_ty(ty) as usize;
        if size == 0 {
            return true;
        }
        if size > 256 {
            return false;
        }
        let Some(provenance) = pointer.provenance.as_ref() else {
            return false;
        };
        let Some(offset) = provenance.offset.simplify().as_u64() else {
            return false;
        };
        let Some(end) = offset.checked_add(size as u64) else {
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
        content.values.clear();
        content.indexed_elements.clear();
        content.indexed_elements_modified = true;
        content.copied_prefix = None;
        let value = self.int(byte);
        for index in offset..end {
            self.record_byte_value(alloc_id, index as usize, value.clone());
        }
        if let Some((local, path)) = local_path {
            for index in 0..size {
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
        let content = self.content(alloc_id);
        if offset
            .as_u64()
            .is_some_and(|offset| content.byte_written.contains(&(offset as usize)))
        {
            return true;
        }
        if content.byte_array.is_none() {
            return false;
        }
        let v = self.byte_read(alloc_id, &offset);
        self.path_implies(&v.eq(&self.uninit_byte()).not())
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

    /// Copy the per-byte state (values + written-offset bound) of one allocation
    /// to another, shifting by `src_offset` so `dst[i] = src[i + src_offset]`.
    pub(crate) fn copy_byte_tracking(&mut self, src: AllocId, src_offset: usize, dst: AllocId) {
        if self.root_alloc(src) == self.root_alloc(dst) {
            return;
        }
        for (offset, value) in self.alloc_byte_values(src) {
            if let Some(offset) = offset.checked_sub(src_offset) {
                self.byte_write(dst, &self.int(offset as u64), &value);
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

/// Peel a slice type `[T]` to its element `T` (other types unchanged).
fn peel_slice_elem<'tcx>(tcx: rustc_middle::ty::TyCtxt<'tcx>, ty: Ty<'tcx>) -> Ty<'tcx> {
    match ty.kind_ref() {
        TyKind::Str => tcx.types.u8,
        TyKind::Slice(elem) => *elem,
        _ => ty,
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

    pub(crate) fn write_through_pointer(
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
            if !path.is_empty()
                && path.iter().all(|field| *field == 0)
                && value.facts.init
                && matches!(mir_utils::pointee_ty(pointer.ty).map(|ty| ty.kind_ref()),
                    Some(TyKind::Adt(def, args))
                        if type_ids::is_maybe_uninit_type(def.did())
                            && args.first().and_then(|arg| arg.as_type()) == Some(value.ty))
                && let Some(offset) = prov.offset.simplify().as_u64()
            {
                let end = offset.saturating_add(self.size_of_ty(value.ty)).min(4096);
                for byte in offset..end {
                    self.mark_byte_init(prov.alloc_id, byte as usize);
                }
            }
        }
        if let Some((alloc_id, inner_ty)) = full_inner_write {
            // The allocation is shared across frames even when its stack slot
            // is absent from the current frame's local map.
            let content = self.content_mut(alloc_id);
            content.values.clear();
            content.indexed_elements.clear();
            content.indexed_elements_modified = true;
            content.clear_byte_writes();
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
            && let TyKind::Adt(def, args) = root_ty.kind_ref()
            && type_ids::is_maybe_uninit_type(def.did())
            && let Some(inner_ty) = args.first().and_then(|arg| arg.as_type())
            && let TyKind::Array(element, length) = inner_ty.kind_ref()
            && *element == value.ty
            && mir_utils::pointee_ty(pointer.ty) == Some(value.ty)
            && let Some(count) = length.try_to_target_usize(self.tcx)
            && let Some(offset) = prov.offset.simplify().as_u64()
        {
            let size = self.size_of_ty(value.ty);
            if size > 0
                && size <= 4096
                && offset % size == 0
                && let (Some(total), Some(end)) =
                    (count.checked_mul(size), offset.checked_add(size))
                && end <= total
                && let (Ok(start), Ok(end)) = (usize::try_from(offset), usize::try_from(end))
            {
                for byte in start..end {
                    self.mark_byte_init(prov.alloc_id, byte);
                }
                self.store_value(
                    prov.alloc_id,
                    root_ty,
                    vec![0, start / size as usize],
                    value,
                );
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
            content.values.clear();
            content.indexed_elements.clear();
            content.indexed_elements_modified = true;
            content.clear_byte_writes();
            content.facts.init = value.facts.init;
            self.store_value(prov.alloc_id, value.ty, Vec::new(), value);
            return true;
        }
        if path.is_empty() && self.write_provenance_allocation(pointer, value.clone()) {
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
        let TyKind::Adt(def, args) = ty.kind_ref() else {
            return false;
        };
        if !type_ids::is_maybe_uninit_type(def.did()) {
            return false;
        }
        let inner = args.type_at(0);
        let initialized = fields.iter().any(|(path, field)| {
            path.as_slice() == [0]
                && field.facts.init
                && matches!(field.ty.kind_ref(), TyKind::Adt(wrapper, args)
                    if lang_api::matches(self.tcx, wrapper.did(), lang_api::LangItem::ManuallyDrop)
                        && args.type_at(0) == inner)
        });
        if initialized
            && let Some((_, payload)) = fields
                .iter()
                .find(|(path, field)| path.as_slice() == [0, 0] && field.ty == inner)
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
        let size = self.size_of_ty(element);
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
        let size = self.size_of_ty(wrapper);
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

    /// Store a direct field of a typed heap object even when its generic
    /// layout has no concrete byte offsets.
    pub(super) fn write_heap_field(
        &mut self,
        pointer: &VmValue<'tcx>,
        path: &[usize],
        value: &VmValue<'tcx>,
    ) -> bool {
        let Some(prov) = &pointer.provenance else {
            return false;
        };
        let id = prov.alloc_id;
        let Some(ty) = self.alloc(id).element_ty.as_ty() else {
            return false;
        };
        if prov.offset.simplify().as_u64() != Some(0)
            || self.root_alloc(id) != id
            || !matches!(self.alloc(id).kind, AllocKind::Object)
            || self.allocation_is_dead(id)
            || pointer.facts.read_only
            || mir_utils::pointee_ty(pointer.ty) != Some(ty)
            || mir_utils::projected_field_ty(self.tcx, ty, path) != Some(value.ty)
        {
            return false;
        }
        let mut frames = std::iter::once(&self.path_state.current_frame).chain(
            self.path_state
                .caller_frames
                .iter()
                .map(|saved| &saved.frame),
        );
        if frames.any(|frame| frame.local_alloc.values().any(|&slot| slot == id)) {
            return false;
        }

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
            self.content_mut(slot)
                .values
                .retain(|(other, stored), _| *other != view || !stored.starts_with(path));
            self.store_value(slot, view, path.to_vec(), value.clone());
        }
        true
    }

    pub(crate) fn indexed_element_target(&self, place: &Place<'tcx>) -> Option<(AllocId, Int)> {
        let element_ty = place.ty(self.frame_body(), self.tcx).ty;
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
        if !matches!(
            place.projection.last()?.kind(),
            ProjectionElem::Index(_) | ProjectionElem::ConstantIndex { .. }
        ) {
            return None;
        }
        let mut current_ty = self.frame_body().local_decls[place.local].ty;
        let mut fields = Vec::new();
        let mut index = self.int(0);
        let element_size = self.size_of_ty(element_ty);
        if element_size == 0 {
            return None;
        }
        let mut indexed = false;
        for projection in place.projection.iter() {
            match projection {
                ProjectionElem::Field(field, field_ty) if !indexed => {
                    fields.push(field.as_usize());
                    current_ty = field_ty;
                }
                ProjectionElem::Deref => {
                    current_ty = match current_ty.kind_ref() {
                        TyKind::Ref(_, inner, _) | TyKind::RawPtr(inner, _) => *inner,
                        _ => return None,
                    };
                }
                ProjectionElem::Downcast(..) => {}
                ProjectionElem::Index(local) => {
                    let inner = match current_ty.kind_ref() {
                        TyKind::Array(inner, _) | TyKind::Slice(inner) => *inner,
                        _ => return None,
                    };
                    let inner_size = self.size_of_ty(inner);
                    if inner_size == 0 || inner_size % element_size != 0 {
                        return None;
                    }
                    let term = self.local_value(local)?.z3_term.clone();
                    let stride = self.int(inner_size / element_size);
                    let step = Int::mul(&[&term, &stride]);
                    index = Int::add(&[&index, &step]);
                    current_ty = inner;
                    indexed = true;
                }
                ProjectionElem::ConstantIndex {
                    offset, from_end, ..
                } => {
                    let (inner, length) = match current_ty.kind_ref() {
                        TyKind::Array(inner, length) => (*inner, Some(length)),
                        TyKind::Slice(inner) => (*inner, None),
                        _ => return None,
                    };
                    let inner_size = self.size_of_ty(inner);
                    if inner_size == 0 || inner_size % element_size != 0 {
                        return None;
                    }
                    let position = if from_end {
                        length?.try_to_target_usize(self.tcx)?.checked_sub(offset)?
                    } else {
                        offset
                    };
                    let term = self.int(position);
                    let stride = self.int(inner_size / element_size);
                    let step = Int::mul(&[&term, &stride]);
                    index = Int::add(&[&index, &step]);
                    current_ty = inner;
                    indexed = true;
                }
                _ => return None,
            }
        }
        if current_ty != element_ty {
            return None;
        }
        let alloc_id = if fields.is_empty() {
            let local_ty = self.frame_body().local_decls[place.local].ty;
            if matches!(local_ty.kind_ref(), TyKind::Array(..)) {
                self.path_state
                    .current_frame
                    .local_alloc
                    .get(&place.local)
                    .copied()?
            } else {
                self.local_value(place.local)
                    .and_then(|value| value.provenance_alloc_id())
                    .or_else(|| {
                        self.path_state
                            .current_frame
                            .local_alloc
                            .get(&place.local)
                            .copied()
                    })?
            }
        } else {
            self.field_value(place.local, &fields)?
                .provenance_alloc_id()?
        };
        let stored_ty = self.alloc(alloc_id).element_ty.as_ty()?;
        let mut stored_leaf_ty = stored_ty;
        while let TyKind::Array(inner, _) = stored_leaf_ty.kind_ref() {
            stored_leaf_ty = *inner;
        }
        if stored_leaf_ty != element_ty {
            return None;
        }
        let local_ty = self.frame_body().local_decls[place.local].ty;
        if !matches!(local_ty.kind_ref(), TyKind::Array(..)) {
            let value = if fields.is_empty() {
                self.local_value(place.local)
            } else {
                self.field_value(place.local, &fields)
            }?;
            let offset = &value.provenance.as_ref()?.offset;
            let stride = self.int(element_size);
            if !self.path_implies(&offset.rem(&stride).eq(&self.int(0))) {
                return None;
            }
            index += offset.div(&stride);
        }
        self.storage_index(alloc_id, &index, element_ty)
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
        let retained = self
            .content(alloc_id)
            .indexed_elements
            .iter()
            .filter(|(index, _)| {
                let outside = Bool::or(&[&index.lt(&base), &index.ge(&end)]);
                self.path_implies(&outside)
            })
            .cloned()
            .collect::<Vec<_>>();
        let mut elements = retained;
        for offset in 0..count {
            let index = Int::add(&[&base, &self.int(offset)]);
            elements.push((index, value.clone()));
        }
        let content = self.content_mut(alloc_id);
        content.indexed_elements_modified = true;
        content.indexed_elements = elements;
    }

    fn stored_indexed_value(
        &self,
        alloc_id: AllocId,
        index: &Int,
        ty: Ty<'tcx>,
    ) -> Option<VmValue<'tcx>> {
        let (alloc_id, index) = self.storage_index(alloc_id, index, ty)?;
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
        let size = self.size_of_ty(ty);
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
        let size = self.size_of_ty(object_ty);
        let align = self.align_sym(object_ty);
        let (alloc_id, _) =
            self.allocate_with_kind(self.int(size), align, Some(object_ty), AllocKind::Object);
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

    /// Check a byte view of an initialized scalar stored in its original slot.
    pub(crate) fn initialized_scalar_covers(&self, prov: &Provenance, access: &Int) -> bool {
        let (id, offset) = self.storage_location(prov.alloc_id, &prov.offset);
        let content = self.content(id);
        let Some(ty) = self.alloc(id).element_ty.as_ty() else {
            return false;
        };
        if content.facts.may_be_uninit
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
                                in_bounds: byte_offset == 0,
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
                if let rustc_middle::mir::Const::Unevaluated(uneval, _) = constant.const_ {
                    if mir_utils::is_sized_type_property(self.tcx, uneval.def, "IS_ZST")
                        && !uneval.args.is_empty()
                    {
                        let ty = uneval.args.type_at(0);
                        let size = if mir_utils::ty_has_type_param(ty) {
                            self.size_sym_read(ty)
                        } else {
                            self.int(self.size_of_ty(ty))
                        };
                        return VmValue::new(
                            size.eq(&self.int(0)).ite(&self.int(1), &self.int(0)),
                            constant.const_.ty(),
                        );
                    }
                    let is_size = mir_utils::is_sized_type_property(self.tcx, uneval.def, "SIZE");
                    let is_align = mir_utils::is_sized_type_property(self.tcx, uneval.def, "ALIGN");
                    if (is_size || is_align) && !uneval.args.is_empty() {
                        let ty = uneval.args.type_at(0);
                        let term = if is_size {
                            self.size_sym_read(ty)
                        } else {
                            self.align_sym_read(ty)
                        };
                        return VmValue::new(term, constant.const_.ty());
                    }
                }
                let int_val =
                    mir_utils::eval_const_bits(self.tcx, self.current_def_id(), constant.const_);
                let field_offset = int_val.is_none()
                    && mir_utils::offset_of_container(self.tcx, &constant.const_).is_some();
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
                    } else if field_offset {
                        ValueSource::FieldOffset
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

    /// Read the byte at `offset` within a `repr(C)`-style ADT from its
    /// materialized scalar field values — the field→byte direction of the cast
    /// cross-view materialization.  Returns `None` when `offset` does not land
    /// inside a concrete scalar field (so the caller falls back to the base).
    fn byte_from_field(&self, alloc_id: AllocId, ty: Ty<'tcx>, offset: usize) -> Option<Int> {
        let TyKind::Adt(adt_def, substs) = ty.kind_ref() else {
            return None;
        };
        let variant = adt_def.non_enum_variant();
        for (idx, field_def) in variant.fields.iter().enumerate() {
            let field_ty = mir_utils::field_ty(self.tcx, field_def, substs);
            let field_off = self.field_offset_in_bytes(ty, idx) as usize;
            let field_size = self.size_of_ty(field_ty) as usize;
            if offset >= field_off && offset < field_off + field_size {
                let fv = self.load_value(alloc_id, ty, &[idx])?;
                let byte_idx = offset - field_off;
                // Fields wider than 8 bytes (e.g. `u128`) cannot be shifted by a
                // `u64` divisor; fall back to the base rather than overflow.
                if byte_idx >= 8 {
                    return None;
                }
                let divisor = self.int(1u64 << (byte_idx * 8));
                let modulus = self.int(256);
                return Some(fv.z3_term.div(&divisor).rem(&modulus));
            }
        }
        None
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
        if place.projection.is_empty() {
            return self.local_value(place.local).cloned();
        }
        let declared_ty = place.ty(self.frame_body(), self.tcx).ty;
        if matches!(&place.projection[..], [ProjectionElem::Deref])
            && let Some(pointer) = self.local_value(place.local)
            && matches!(pointer.ty.kind_ref(), TyKind::Ref(_, ty, rustc_hir::Mutability::Not) if *ty == declared_ty)
            && let ValueSource::BorrowedInteger(term) = &pointer.source
        {
            return Some(VmValue::new(term.clone(), declared_ty));
        }
        let place_ty = if place.projection.len() == 1
            && matches!(place.projection[0], ProjectionElem::Deref)
            && mir_utils::ty_has_type_param(declared_ty)
        {
            self.local_value(place.local)
                .and_then(|pointer| mir_utils::pointee_ty(pointer.ty))
                .filter(|ty| !mir_utils::ty_has_type_param(*ty))
                .unwrap_or(declared_ty)
        } else {
            declared_ty
        };
        if let [
            prefix @ ..,
            ProjectionElem::Downcast(_, variant),
            ProjectionElem::Field(field, _),
        ] = &place.projection[..]
            && field.as_usize() == 0
        {
            let prefix = if matches!(prefix.first(), Some(ProjectionElem::Deref)) {
                &prefix[1..]
            } else {
                prefix
            };
            if prefix
                .iter()
                .all(|projection| matches!(projection, ProjectionElem::Field(..)))
            {
                let fields = prefix
                    .iter()
                    .filter_map(|projection| match projection {
                        ProjectionElem::Field(index, _) => Some(index.as_usize()),
                        _ => None,
                    })
                    .collect::<Vec<_>>();
                let enum_value = if fields.is_empty() {
                    self.local_value(place.local)
                } else {
                    self.field_value(place.local, &fields)
                };
                let mut payload_path = fields;
                payload_path.push(0);
                if let Some(payload) = enum_value.and_then(|value| {
                    value
                        .nonzero_payload(variant.as_usize(), field.as_usize())
                        .or_else(|| {
                            self.field_value(place.local, &payload_path)
                                .filter(|field| field.ty == place_ty)
                                .cloned()
                        })
                        .or_else(|| self.transparent_enum_payload_value(value, variant.as_usize()))
                }) && payload.ty == place_ty
                {
                    return Some(payload);
                }
            }
        }
        if place.projection.len() == 3
            && matches!(place.projection[0].kind(), ProjectionElem::Deref)
            && matches!(place.projection[1].kind(), ProjectionElem::Downcast(..))
            && let ProjectionElem::Field(field, _) = place.projection[2].kind()
            && let Some(pointer) = self.local_value(place.local)
            && let Some(provenance) = &pointer.provenance
            && provenance.offset.simplify().as_u64() == Some(0)
            && let Some(pointee) = mir_utils::pointee_ty(pointer.ty)
            && matches!(pointee.kind(), TyKind::Adt(def, _) if def.is_enum())
            && self.alloc(provenance.alloc_id).element_ty.as_ty() == Some(pointee)
            && let Some(value) = self.load_value(provenance.alloc_id, pointee, &[field.as_usize()])
        {
            return Some(value.clone());
        }
        if place
            .projection
            .iter()
            .any(|p| matches!(p, ProjectionElem::Field(..)))
            && place.projection.iter().any(|p| {
                matches!(
                    p,
                    ProjectionElem::Index(_) | ProjectionElem::ConstantIndex { .. }
                )
            })
        {
            return Some(
                self.allocated_place_address(place)
                    .and_then(|address| self.read_field_allocation(&address, place_ty))
                    .or_else(|| {
                        let alloc = *self
                            .path_state
                            .current_frame
                            .local_alloc
                            .get(&place.local)?;
                        let path = place
                            .projection
                            .iter()
                            .map(|projection| match projection {
                                ProjectionElem::Field(field, _) => Some(field.as_usize()),
                                ProjectionElem::Index(local) => Some(
                                    self.local_value(local)?
                                        .z3_term
                                        .simplify()
                                        .as_u64()
                                        .and_then(|index| usize::try_from(index).ok())
                                        .unwrap_or(ARRAY_INDEX_MAX),
                                ),
                                ProjectionElem::ConstantIndex {
                                    offset,
                                    from_end: false,
                                    ..
                                } => usize::try_from(offset).ok(),
                                _ => None,
                            })
                            .collect::<Option<Vec<_>>>()?;
                        let content = self.content(alloc);
                        if content.indexed_elements_modified
                            && (path.contains(&ARRAY_INDEX_MAX)
                                || !content.indexed_elements.is_empty())
                        {
                            return None;
                        }
                        self.field_value(place.local, &path)
                            .filter(|value| value.ty == place_ty)
                            .cloned()
                    })
                    .unwrap_or_else(|| self.unknown_value_for_place(place)),
            );
        }
        let last_is_index = place.projection.last().is_some_and(|projection| {
            matches!(
                projection.kind(),
                ProjectionElem::Index(_) | ProjectionElem::ConstantIndex { .. }
            )
        });
        let indexed_target_modified = last_is_index
            && self
                .indexed_element_target(place)
                .is_some_and(|(alloc_id, _)| self.content(alloc_id).indexed_elements_modified);
        let index_count = place
            .projection
            .iter()
            .filter(|projection| {
                matches!(
                    projection.kind(),
                    ProjectionElem::Index(_) | ProjectionElem::ConstantIndex { .. }
                )
            })
            .count();
        let indexed_value = last_is_index
            && (matches!(place_ty.kind_ref(), TyKind::RawPtr(..) | TyKind::Ref(..))
                || index_count > 1
                || indexed_target_modified);
        if last_is_index && let Some((alloc_id, index)) = self.indexed_element_target(place) {
            let offset = Int::mul(&[&index, &self.int(self.size_of_ty(place_ty))]);
            if let Some(value) = self.shared_input_scalar(alloc_id, &offset, place_ty) {
                return Some(value);
            }
        }
        if indexed_value {
            if let Some(value) = self
                .indexed_element_target(place)
                .and_then(|(alloc_id, index)| self.stored_indexed_value(alloc_id, &index, place_ty))
            {
                return Some(value);
            }
            if indexed_target_modified {
                return Some(self.unknown_value_for_place(place));
            }
            if let Some(&alloc_id) = self.path_state.current_frame.local_alloc.get(&place.local)
                && !self.content(alloc_id).indexed_elements_modified
            {
                let mut path = Vec::new();
                let mut supported = true;
                for projection in place.projection.iter() {
                    match projection {
                        ProjectionElem::Field(field, _) => path.push(field.as_usize()),
                        ProjectionElem::Index(local) => {
                            let index = self
                                .local_value(local)
                                .and_then(|value| value.z3_term.simplify().as_u64())
                                .and_then(|index| usize::try_from(index).ok())
                                .unwrap_or(ARRAY_INDEX_MAX);
                            path.push(index);
                        }
                        ProjectionElem::ConstantIndex {
                            offset,
                            from_end: false,
                            ..
                        } => {
                            path.push(offset as usize);
                        }
                        _ => supported = false,
                    }
                }
                if supported && let Some(value) = self.field_value(place.local, &path) {
                    return Some(value.clone());
                }
            }
        }
        if let Some(ProjectionElem::Index(index_local)) = place.projection.last()
            && place.projection[..place.projection.len() - 1]
                .iter()
                .all(|projection| matches!(projection.kind(), ProjectionElem::Field(..)))
            && let Some(index) = self
                .local_value(*index_local)
                .and_then(|value| value.z3_term.simplify().as_u64())
        {
            let mut path = place.projection[..place.projection.len() - 1]
                .iter()
                .filter_map(|projection| match projection.kind() {
                    ProjectionElem::Field(index, _) => Some(index.as_usize()),
                    _ => None,
                })
                .collect::<Vec<_>>();
            path.push(index as usize);
            if let Some(value) = self.field_value(place.local, &path) {
                return Some(value.clone());
            }
        }
        if indexed_value {
            return Some(self.unknown_value_for_place(place));
        }
        if place.projection.len() == 1
            && matches!(place.projection[0], ProjectionElem::Deref)
            && let Some(pointer) = self.local_value(place.local)
            && let Some(provenance) = &pointer.provenance
            && self.alloc(provenance.alloc_id).element_ty.as_ty() == Some(place_ty)
            && let Some(offset) = provenance.offset.simplify().as_u64()
            && let size = self.size_of_ty(place_ty)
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
        if place.projection.len() == 1
            && matches!(place.projection[0], ProjectionElem::Deref)
            && let Some(pointer) = self.local_value(place.local)
            && let Some(provenance) = &pointer.provenance
            && provenance.offset.simplify().as_u64() == Some(0)
            && let ValueSource::FieldBorrow { fields, .. } = &pointer.source
            && fields.as_slice() == [0]
            && let Some(container_ty) = self.alloc(provenance.alloc_id).element_ty.as_ty()
            && matches!(container_ty.kind(), TyKind::Adt(adt, _) if crate::def_ids::lang_api::matches(self.tcx, adt.did(), crate::def_ids::lang_api::LangItem::Option))
            && mir_utils::projected_field_ty(self.tcx, container_ty, fields) == Some(place_ty)
            && let Some(value) = self.load_value(provenance.alloc_id, container_ty, fields)
        {
            return Some(value.clone());
        }
        if place.projection.len() == 1
            && matches!(place.projection[0], ProjectionElem::Deref)
            && let Some(pointer) = self.local_value(place.local)
            && let Some(provenance) = &pointer.provenance
            && provenance.offset.simplify().as_u64() == Some(0)
            && let Some(stored_ty) = self.alloc(provenance.alloc_id).element_ty.as_ty()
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
        if place.projection.len() == 1
            && matches!(place.projection[0], ProjectionElem::Deref)
            && (matches!(
                place_ty.kind_ref(),
                TyKind::Int(_)
                    | TyKind::Uint(_)
                    | TyKind::Bool
                    | TyKind::Char
                    | TyKind::Float(_)
                    | TyKind::Ref(..)
                    | TyKind::RawPtr(..)
            ) || matches!(place_ty.kind_ref(), TyKind::Adt(adt, _) if type_ids::is_std_nonnull(adt.did())))
        {
            let pointer = self.local_value(place.local)?;
            if let Some(provenance) = &pointer.provenance {
                // Match a slice iterator's dereference with earlier indexed writes.
                let size = self.size_of_ty(place_ty);
                if size > 0
                    && self.path_implies(&provenance.offset.rem(&self.int(size)).eq(&self.int(0)))
                {
                    let index = provenance.offset.div(&self.int(size));
                    if let Some(value) = self
                        .stored_indexed_value(provenance.alloc_id, &index, place_ty)
                        .filter(|value| value.ty == place_ty)
                    {
                        return Some(value);
                    }
                }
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
            // A loaded pointer is distinct from the address of its storage slot.
            return Some(self.unknown_value_for_place(place));
        }

        let field_path: Vec<usize> = place
            .projection
            .iter()
            .filter_map(|proj| match proj.kind() {
                ProjectionElem::Field(field_idx, _) => Some(field_idx.as_usize()),
                _ => None,
            })
            .collect();

        // If we have a pure field path (only Field / Downcast projections),
        // look up in the per-field value map first.  For `Option`/`ControlFlow`,
        // the variant's data is stored under the same field index as the enum
        // field (the discriminant is tracked separately, not in the field map),
        // so `(x as Some).0` resolves to `x`'s field `[0]`.
        let is_pure_field = place.projection.iter().all(|p| {
            matches!(
                p.kind(),
                ProjectionElem::Field(..) | ProjectionElem::Downcast(..)
            )
        });
        let has_downcast = place
            .projection
            .iter()
            .any(|p| matches!(p.kind(), ProjectionElem::Downcast(..)));
        if !field_path.is_empty() && is_pure_field {
            if let Some(val) = self.field_value(place.local, &field_path).cloned() {
                return Some(val);
            }
            if let Some(base_val) = self.local_value(place.local)
                && self.is_len_field_read(base_val.ty, &field_path)
                && let Some(len) = self.len_from_value(base_val)
            {
                return Some(VmValue::new(len, place_ty));
            }
            if !has_downcast {
                // Fallback: when the base local has provenance, propagate it
                // to field accesses. This handles pointer-wrapper types (Box,
                // Unique, NonNull) where accessing inner pointer fields yields
                // the same provenance as the container.
                if let Some(base_val) = self.local_value(place.local)
                    && let Some(ref prov) = base_val.provenance
                    && !matches!(
                        place_ty.kind_ref(),
                        TyKind::Int(_)
                            | TyKind::Uint(_)
                            | TyKind::Bool
                            | TyKind::Char
                            | TyKind::Float(_)
                    )
                {
                    let source = match (&base_val.source, base_val.ty.kind()) {
                        // BoxRaw carries the slice metadata of the unsized Box.
                        (ValueSource::SliceLen(_), TyKind::Adt(adt, _))
                            if type_ids::is_std_box(adt.did()) && field_path == [0] =>
                        {
                            base_val.source.clone()
                        }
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
            // A Downcast may still resolve through a dereferenced allocation
            // below; otherwise its payload is unknown.
        }

        if !field_path.is_empty()
            && field_path.len() < place.projection.len()
            && place
                .projection
                .iter()
                .any(|p| matches!(p.kind(), ProjectionElem::Deref))
        {
            let non_field_deref = place.projection.iter().all(|p| {
                matches!(
                    p.kind(),
                    ProjectionElem::Field(..)
                        | ProjectionElem::Deref
                        | ProjectionElem::Subslice { .. }
                )
            });
            if non_field_deref {
                if let Some(val) = self.field_value(place.local, &field_path).cloned() {
                    return Some(val);
                }
                if let Some(value) = self
                    .allocated_place_address(place)
                    .and_then(|address| self.read_field_allocation(&address, place_ty))
                {
                    return Some(value);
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
                    if let Some(val) = self.load_value(alloc_id, view_ty, &field_path).cloned() {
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
                        path.extend(&field_path);
                        if let Some(val) = self.load_value(alloc_id, root_ty, &path).cloned() {
                            return Some(val);
                        }
                        return Some(self.unknown_value_for_place(place));
                    }
                }
                if let Some(base_val) = self.local_value(place.local)
                    && self.is_len_field_read(base_val.ty, &field_path)
                    && let Some(len) = self.len_from_value(base_val)
                {
                    return Some(VmValue::new(len, place_ty));
                }
                if let [ProjectionElem::Deref, ProjectionElem::Field(field, _)] =
                    &place.projection[..]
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
        }

        let mut base = self.local_value(place.local)?.clone();
        for proj in place.projection.iter() {
            match proj.kind() {
                ProjectionElem::Deref => {
                    base.ty = place_ty;
                }
                ProjectionElem::Field(_field_idx, _) => {
                    if !field_path.is_empty()
                        && let Some(val) = self.field_value(place.local, &field_path).cloned()
                    {
                        return Some(val);
                    }
                    base.ty = place_ty;
                }
                _ => {}
            }
        }

        let proj = place.projection.last().expect("non-empty projection");
        let prefix_is_deref = place.projection[..place.projection.len() - 1]
            .iter()
            .all(|p| matches!(p.kind(), ProjectionElem::Deref));
        if prefix_is_deref {
            let index = match proj {
                ProjectionElem::Index(local) => self
                    .local_value(*local)
                    .and_then(|value| value.z3_term.simplify().as_u64()),
                ProjectionElem::ConstantIndex {
                    offset,
                    from_end: false,
                    ..
                } => Some(*offset),
                _ => None,
            };
            if let Some(index) = index
                && let Some(value) = self.field_value(place.local, &[index as usize])
            {
                return Some(value.clone());
            }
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
        if let ProjectionElem::Index(local) = proj {
            if prefix_is_deref && let Some(ref prov) = base.provenance {
                let alloc_id = prov.alloc_id;
                // The base's type may have been overwritten to the
                // element type by the Deref strip above; recover the
                // pointee element type from the base local's declared
                // type (`&[u8]` → `u8`, `&[T; N]` → `T`).
                let decl_ty = self.frame_body().local_decls[place.local].ty;
                let inner_ty = match decl_ty.kind_ref() {
                    TyKind::Array(inner, _) => *inner,
                    TyKind::Ref(_, inner, _) => match inner.kind_ref() {
                        TyKind::Slice(e) => *e,
                        TyKind::Array(e, _)
                            if matches!(
                                e.kind_ref(),
                                TyKind::Uint(UintTy::U8) | TyKind::Int(IntTy::I8)
                            ) =>
                        {
                            *e
                        }
                        _ => return Some(base.clone()),
                    },
                    TyKind::Slice(e) => *e,
                    _ => return Some(base.clone()),
                };
                let elem_sz = self.size_of_ty(inner_ty) as usize;
                let step = elem_sz.max(1);
                if let Some(index_val) = self.local_value(*local) {
                    let scaled = Int::mul(&[&index_val.z3_term, &self.int(step as u64)]);
                    let offset = Int::add(&[&prov.offset, &scaled]);
                    // Byte storage holds unsigned bit patterns. Decode only
                    // byte-sized integers here; wider values need assembly of
                    // all their bytes before applying the integer layout.
                    let byte_layout = self
                        .integer_layout(place_ty)
                        .filter(|layout| layout.bits == 8);
                    // Byte-level tracking only exists once some byte of the
                    // allocation has been written; otherwise fall through to
                    // the field→byte materialization below.  Even when the
                    // allocation has a byte array, the byte may still read
                    // `UNINIT` (e.g. a struct whose fields were written in
                    // the value layer only), so also fall through to the
                    // field→byte materialization in that case.
                    if self.path_state.mem_units[self.root_alloc(alloc_id).0]
                        .content
                        .byte_array
                        .is_some()
                        && let Some(layout) = byte_layout
                    {
                        let term = self.byte_read(alloc_id, &offset);
                        let is_uninit = offset
                            .simplify()
                            .as_u64()
                            .map(|off| !self.is_byte_init(alloc_id, off as usize))
                            .unwrap_or(false);
                        if !is_uninit {
                            return Some(VmValue {
                                z3_term: layout.wrap(&term).simplify(),
                                ty: place_ty,
                                provenance: None,
                                facts: ValueFacts::default(),
                                source: ValueSource::None,
                            });
                        }
                    }
                    // Field→byte direction of the cast cross-view
                    // materialization: the buffer was reinterpreted from a
                    // struct whose scalar fields were written in the value
                    // layer, so read the byte back out of the field value.
                    if let Some(off) = offset.simplify().as_u64()
                        && let Some(layout) = byte_layout
                        && let Some(ty) = self.alloc(alloc_id).element_ty.as_ty()
                        && let Some(b) = self.byte_from_field(alloc_id, ty, off as usize)
                    {
                        return Some(VmValue {
                            z3_term: layout.wrap(&b).simplify(),
                            ty: place_ty,
                            provenance: None,
                            facts: ValueFacts::default(),
                            source: ValueSource::None,
                        });
                    }
                }
            }
            return Some(self.unknown_value_for_place(place));
        }
        if has_downcast
            || (!field_path.is_empty()
                && matches!(
                    place_ty.kind_ref(),
                    TyKind::Int(_)
                        | TyKind::Uint(_)
                        | TyKind::Bool
                        | TyKind::Char
                        | TyKind::Float(_)
                ))
        {
            return Some(self.unknown_value_for_place(place));
        }
        let mut val = base;
        val.ty = place_ty;
        Some(val)
    }

    /// Whether `field_path` selects a length field.
    fn is_len_field_read(&self, ty: Ty<'tcx>, field_path: &[usize]) -> bool {
        if field_path.is_empty() {
            return false;
        }
        let mut view_ty = match ty.kind_ref() {
            TyKind::Ref(_, inner, _) | TyKind::RawPtr(inner, _) => match inner.kind_ref() {
                TyKind::Slice(_) | TyKind::Str => {
                    return field_path == [1];
                }
                TyKind::Adt(..) => *inner,
                _ => return false,
            },
            TyKind::Adt(..) => ty,
            _ => return false,
        };
        for (index, &field_idx) in field_path.iter().enumerate() {
            let TyKind::Adt(adt, substs) = view_ty.kind_ref() else {
                return false;
            };
            if !adt.is_struct() {
                return false;
            }
            let Some(field) = adt
                .non_enum_variant()
                .fields
                .get(rustc_abi::FieldIdx::from_usize(field_idx))
            else {
                return false;
            };
            if index + 1 == field_path.len() {
                return field.name.as_str() == "len";
            }
            view_ty = mir_utils::field_ty(self.tcx, field, substs);
        }
        false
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
