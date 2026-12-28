//! Standard iterator lengths, cursor induction, and slice byte ranges.

use rustc_hir::def_id::DefId;
use rustc_middle::{
    mir::Local,
    ty::{Ty, TyCtxt, TyKind},
};
use z3::ast::{Ast, Int};

use super::state::{
    AllocBoundFact, AllocId, OffsetKind, Provenance, ValueFacts, ValueSource, VmExecutor, VmValue,
};
use crate::compat::FxHashSet;
use crate::def_ids::{diagnostic_api, type_ids};
use crate::util::mir_utils;

#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum ByteOrder {
    Forward,
    Reverse,
}

impl ByteOrder {
    fn reversed(self) -> Self {
        match self {
            Self::Forward => Self::Reverse,
            Self::Reverse => Self::Forward,
        }
    }
}

impl<'tcx> VmExecutor<'tcx> {
    /// Materialize the pointer, alignment, and remaining length of a slice iterator parameter or referent.
    pub(crate) fn init_slice_iter_param(&mut self, local: Local) {
        let ty = self.frame_body().local_decls[local].ty;
        let TyKind::Adt(adt, args) = ty.peel_refs().kind() else {
            return;
        };
        if !type_ids::is_std_iter_or_itermut(adt.did()) {
            return;
        }
        let Some(elem_ty) = args.iter().find_map(|arg| arg.as_type()) else {
            return;
        };
        let Some(mut start) = self.field_value(local, &[0]).cloned() else {
            return;
        };
        let Some(start_prov) = start.provenance.as_mut() else {
            return;
        };
        let Some(end_ty) = adt
            .non_enum_variant()
            .fields
            .iter()
            .nth(1)
            .map(|field| mir_utils::field_ty(self.tcx, field, args))
        else {
            return;
        };
        let alloc_id = start_prov.alloc_id;
        let offset = start_prov.offset.clone();
        let size = self.size_sym(elem_ty);
        let align = self.align_sym(elem_ty);
        let len = self.fresh_integer_input("slice_iter_len", self.tcx.types.usize);
        start.z3_term = self.alloc(alloc_id).base.clone();
        self.alloc_mut(alloc_id).align = align;
        start_prov.offset_kind = Some(OffsetKind::Element {
            index: self.int(0),
            stride: size.clone(),
        });
        self.set_field_value(local, vec![0], start.clone());
        let byte_len = Int::mul(&[&len, &size]);
        self.push_path_constraint(byte_len.le(&self.isize_max()));
        let end_addr = Int::add(&[&start.z3_term, &byte_len]);
        let end_addr = size.eq(&self.int(0)).ite(&len, &end_addr);
        let end_offset = Int::add(&[&offset, &byte_len]);
        self.set_field_value(
            local,
            vec![1],
            VmValue {
                z3_term: end_addr,
                ty: end_ty,
                provenance: Some(Provenance {
                    alloc_id,
                    offset: end_offset,
                    offset_kind: Some(OffsetKind::Element {
                        index: len,
                        stride: size,
                    }),
                }),
                facts: ValueFacts {
                    init: true,
                    ..Default::default()
                },
                source: ValueSource::None,
            },
        );
    }

    /// Read the remaining item count of a supported standard iterator.
    pub(crate) fn std_iter_remaining(&self, local: Local) -> Option<Int> {
        let ty = self.local_value(local)?.ty;
        let TyKind::Adt(adt, args) = ty.peel_refs().kind() else {
            return None;
        };
        if type_ids::is_std_vec_into_iter(adt.did()) {
            let (ptr, end) = iterator_endpoints(ty)?;
            return self.vec_iterator_remaining(local, ptr, end, args.types().next()?);
        }
        self.std_slice_iter_len(local)
    }

    /// Read the slice cursor's `end_or_len` representation.
    pub(crate) fn std_slice_iter_len(&self, local: Local) -> Option<Int> {
        let TyKind::Adt(adt, args) = self.local_value(local)?.ty.peel_refs().kind() else {
            return None;
        };
        if !type_ids::is_std_iter_or_itermut(adt.did()) {
            return None;
        }
        let elem_ty = args.iter().find_map(|arg| arg.as_type())?;
        let ptr = self.field_value(local, &[0])?;
        let end = self.field_value(local, &[1])?;
        let size = self.size_sym_read(elem_ty);
        if size.simplify().as_u64() == Some(0) {
            return Some(end.z3_term.clone());
        }
        let mut ptr = ptr.clone();
        ptr.ty = end.ty;
        let distance = self.pointer_element_distance(&ptr, end)?;
        Some(size.eq(&self.int(0)).ite(&end.z3_term, &distance))
    }

    fn vec_iterator_remaining(
        &self,
        local: Local,
        ptr: usize,
        end: usize,
        element: Ty<'tcx>,
    ) -> Option<Int> {
        let ptr = self.field_value(local, &[ptr])?;
        let end = self.field_value(local, &[end])?;
        if !ptr.facts.init
            || !end.facts.init
            || mir_utils::pointee_ty(ptr.ty) != Some(element)
            || mir_utils::pointee_ty(end.ty) != Some(element)
        {
            return None;
        }
        if ptr.z3_term == end.z3_term {
            return Some(self.int(0));
        }
        // For a ZST, `end` encodes a wrapping byte distance from `ptr`.
        // Unlike slice iterators it does not hold the count directly.
        let modulus = super::integer::u128_term(
            1u128.checked_shl(self.tcx.data_layout.pointer_size().bits().try_into().ok()?)?,
        );
        let zst_count = (&end.z3_term - &ptr.z3_term).modulo(&modulus);
        let size = match self.known_size_of_ty(element) {
            Some(size) => self.int(size),
            None => self
                .path_state
                .constraints
                .term_caches
                .sizes
                .get(&element)?
                .clone(),
        };
        if size.simplify().as_u64() == Some(0)
            || (size.as_u64().is_none() && self.path_implies(&size.eq(0)))
        {
            return Some(zst_count);
        }
        let distance = self.pointer_element_distance(ptr, end)?;
        Some(size.eq(&self.int(0)).ite(&zst_count, &distance))
    }

    /// `Vec::into_iter` transfers its initialized element range to the cursor.
    /// Record only that range, since the buffer's capacity can be larger.
    pub(crate) fn record_vec_iterator_span(&mut self, local: Local) {
        let ty = self.frame_body().local_decls[local].ty;
        let TyKind::Adt(adt, args) = ty.kind() else {
            return;
        };
        if !type_ids::is_std_vec_into_iter(adt.did()) {
            return;
        }
        let Some(element) = args.types().next() else {
            return;
        };
        if self.known_size_of_ty(element).is_none() && !matches!(element.kind(), TyKind::Param(_)) {
            return;
        }
        let size = self.size_sym(element);
        let Some(len) = self.std_iter_remaining(local) else {
            return;
        };
        let Some((ptr, _)) = iterator_endpoints(ty) else {
            return;
        };
        let Some(ptr) = self.field_value(local, &[ptr]) else {
            return;
        };
        let Some(id) = ptr.provenance_alloc_id() else {
            return;
        };
        if self.path_implies(&size.eq(0)) || self.allocation_is_dead(id) {
            return;
        }
        let root = self.root_alloc(id);
        let address = ptr.z3_term.clone();
        let bytes = &len * &size;
        self.push_path_constraint(len.ge(0) & bytes.le(self.isize_max()));
        self.alloc_mut(root).record_bound(AllocBoundFact::Bytes {
            address,
            size: bytes,
        });
    }

    /// Byte range and order yielded by a slice iterator with known adapters.
    pub(crate) fn iter_byte_range(
        &self,
        value: &VmValue<'tcx>,
    ) -> Option<(AllocId, Int, Int, ByteOrder)> {
        let local = self.find_local_by_address(&value.z3_term)?;
        let mut range = None;
        let local_ty = self.frame_body().local_decls[local].ty;
        'candidate: for path in self.field_paths(local) {
            if path.last() != Some(&1) {
                continue;
            }
            let mut order = ByteOrder::Forward;
            for depth in 0..path.len() - 1 {
                let Some(adapter_ty) =
                    mir_utils::projected_field_ty(self.tcx, local_ty, &path[..depth])
                else {
                    continue 'candidate;
                };
                let TyKind::Adt(adapter, _) = adapter_ty.peel_refs().kind() else {
                    continue 'candidate;
                };
                if path[depth] != 0 {
                    continue 'candidate;
                }
                if type_ids::is_std_reverse_iter_adapter(adapter.did()) {
                    order = order.reversed();
                } else if !type_ids::is_std_byte_preserving_iter_adapter(adapter.did()) {
                    continue 'candidate;
                }
            }
            let Some(owner_ty) =
                mir_utils::projected_field_ty(self.tcx, local_ty, &path[..path.len() - 1])
            else {
                continue;
            };
            let TyKind::Adt(adt, args) = owner_ty.peel_refs().kind() else {
                continue;
            };
            if !type_ids::is_std_iter_or_itermut(adt.did())
                || args.iter().find_map(|arg| arg.as_type()) != Some(self.tcx.types.u8)
            {
                continue;
            }
            let Some(v) = self.field_value(local, &path) else {
                continue;
            };
            let Some(prov) = v.provenance.as_ref() else {
                continue;
            };
            let mut start_path = path.clone();
            *start_path.last_mut()? = 0;
            let Some(start) = self
                .field_value(local, &start_path)
                .and_then(|v| v.provenance.as_ref())
            else {
                continue;
            };
            if start.alloc_id != prov.alloc_id {
                continue;
            }
            if range.is_some() {
                return None;
            }
            let len = &prov.offset - &start.offset;
            range = Some((prov.alloc_id, start.offset.clone(), len, order));
        }
        range
    }
}

fn iterator_endpoints(ty: Ty<'_>) -> Option<(usize, usize)> {
    let TyKind::Adt(adt, _) = ty.peel_refs().kind() else {
        return None;
    };
    if type_ids::is_std_iter_or_itermut(adt.did()) {
        return Some((0, 1));
    }
    if !type_ids::is_std_vec_into_iter(adt.did()) {
        return None;
    }
    let fields = &adt.non_enum_variant().fields;
    let ptr = fields
        .iter()
        .position(|field| field.name.as_str() == "ptr")?;
    let end = fields
        .iter()
        .position(|field| field.name.as_str() == "end")?;
    Some((ptr, end))
}

/// An iterator whose traversal state can be generalized at a loop header.
pub(crate) struct SliceCursor {
    pub(crate) local: Local,
    pub(crate) custom_wrapper: bool,
    pub(crate) borrowed_slice: bool,
    stride: Option<u64>,
    count: Option<usize>,
    fields: Vec<usize>,
    stable_fields: Vec<Vec<usize>>,
    checked_call_depth: usize,
}

impl SliceCursor {
    pub(crate) fn new<'tcx>(
        tcx: TyCtxt<'tcx>,
        caller: DefId,
        local: Local,
        ty: Ty<'tcx>,
        check_wrapper: impl Fn(TyCtxt<'tcx>, DefId, usize) -> Option<usize>,
    ) -> Option<Self> {
        let TyKind::Adt(def, args) = ty.kind() else {
            return None;
        };
        let (mut iter, count, mut fields) = if diagnostic_api::is_enumerate(tcx, def.did()) {
            let fields = &def.non_enum_variant().fields;
            let (index, field) = fields
                .iter()
                .enumerate()
                .find(|(_, field)| field.name.as_str() == "iter")?;
            let count = fields
                .iter()
                .position(|field| field.name.as_str() == "count")?;
            (
                mir_utils::field_ty(tcx, field, args),
                Some(count),
                vec![index],
            )
        } else {
            (ty, None, Vec::new())
        };
        // A local wrapper can expose the same slice cursor when exactly one
        // field holds the iterator and other fields are stable scalars.
        // Every normal `next` outcome is checked against the cursor transition
        // after the VM executes the loop edge.
        let mut custom_wrapper = false;
        let mut stable_fields = Vec::new();
        let mut checked_call_depth = 0;
        let mut seen = FxHashSet::default();
        loop {
            if iterator_endpoints(iter).is_some() {
                break;
            }
            if !seen.insert(iter) {
                return None;
            }
            let TyKind::Adt(wrapper, args) = iter.kind() else {
                return None;
            };
            if !wrapper.did().is_local()
                || !wrapper.is_struct()
                || !mir_utils::trivial_drop(tcx, caller, iter)
            {
                return None;
            }
            let wrapper_fields = &wrapper.non_enum_variant().fields;
            let mut inner = None;
            for (index, field) in wrapper_fields.iter().enumerate() {
                let field_ty = mir_utils::field_ty(tcx, field, args);
                if field_ty.is_bool() || field_ty.is_integral() {
                    let mut path = fields.clone();
                    path.push(index);
                    stable_fields.push(path);
                } else if inner.replace((index, field_ty)).is_some() {
                    return None;
                }
            }
            let (index, inner_ty) = inner?;
            checked_call_depth = checked_call_depth.max(check_wrapper(tcx, wrapper.did(), index)?);
            iter = inner_ty;
            fields.push(index);
            custom_wrapper = true;
        }
        let TyKind::Adt(def, args) = iter.kind() else {
            return None;
        };
        let elem = args.types().next()?;
        let owned = type_ids::is_std_vec_into_iter(def.did());
        iterator_endpoints(iter)?;
        if custom_wrapper && owned {
            return None;
        }
        let stride = mir_utils::layout_of_ty(tcx, caller, elem).map(|layout| layout.size.bytes());
        if owned {
            let scalar = elem.is_integral() || elem.is_bool() || elem.is_unit();
            // `next` moves the element out. The loop's write and call checks
            // still reject any unmodeled effects of using or dropping it.
            let symbolic_element = stride.is_none() && matches!(elem.kind(), TyKind::Param(_));
            if count.is_some() || !(scalar || symbolic_element) {
                return None;
            }
        } else if stride == Some(0)
            || (stride.is_none() && !mir_utils::frozen_non_zst_param(tcx, caller, elem))
        {
            return None;
        }
        Some(Self {
            local,
            custom_wrapper,
            borrowed_slice: !owned,
            stride,
            count,
            fields,
            stable_fields,
            checked_call_depth,
        })
    }

    pub(crate) fn checked_call_depth(&self) -> usize {
        self.checked_call_depth
    }
}

#[derive(Clone)]
pub(crate) struct CursorStorage {
    alloc: AllocId,
    start: Int,
    end: Int,
}

impl<'tcx> VmExecutor<'tcx> {
    /// Check one normal `Iterator::next` outcome against the generalized slice
    /// cursor. The caller must check every outcome of the call.
    pub(crate) fn preserves_slice_next_transition(
        &self,
        after: &Self,
        cursor: &SliceCursor,
        result: Local,
    ) -> bool {
        let Some(stride) = cursor.stride.filter(|stride| *stride > 0) else {
            return false;
        };
        let (Some((alloc, old_ptr, old_end, _)), Some((new_alloc, new_ptr, new_end, _))) = (
            self.slice_cursor_span(cursor),
            after.slice_cursor_span(cursor),
        ) else {
            return false;
        };
        if alloc != new_alloc || !after.path_implies(&new_end.eq(&old_end)) {
            return false;
        }
        for path in &cursor.stable_fields {
            let (Some(old), Some(new)) = (
                self.field_value(cursor.local, path),
                after.field_value(cursor.local, path),
            ) else {
                return false;
            };
            if !after.path_implies(&new.z3_term.eq(&old.z3_term)) {
                return false;
            }
        }
        let old_count = cursor
            .count
            .and_then(|index| self.field_value(cursor.local, &[index]));
        let new_count = cursor
            .count
            .and_then(|index| after.field_value(cursor.local, &[index]));
        if cursor.count.is_some() && (old_count.is_none() || new_count.is_none()) {
            return false;
        }
        let Some(discriminant) = after.local_value(result).and_then(VmValue::discriminant) else {
            return false;
        };
        if after.path_implies(&discriminant.eq(0)) {
            after.path_implies(&(old_ptr.eq(&old_end) & new_ptr.eq(&old_ptr)))
                && old_count
                    .zip(new_count)
                    .is_none_or(|(old, new)| after.path_implies(&new.z3_term.eq(&old.z3_term)))
        } else if after.path_implies(&discriminant.eq(1)) {
            let payload_path: &[usize] = if cursor.count.is_some() {
                &[0, 1]
            } else {
                &[0]
            };
            let Some(payload) = after.field_value(result, payload_path) else {
                return false;
            };
            let Some(provenance) = payload.provenance.as_ref() else {
                return false;
            };
            let (payload_alloc, payload_offset) =
                after.storage_location(provenance.alloc_id, &provenance.offset);
            let stride = after.int(stride);
            payload_alloc == alloc
                && after.path_implies(
                    &(old_ptr.lt(&old_end)
                        & (&old_ptr + &stride).le(&old_end)
                        & new_ptr.eq(&old_ptr + &stride)
                        & payload_offset.eq(&old_ptr)),
                )
                && old_count
                    .zip(new_count)
                    .is_none_or(|(old, new)| after.path_implies(&new.z3_term.eq(&old.z3_term + 1)))
        } else {
            false
        }
    }

    /// Lift the initialized cursor to an arbitrary position in its original range.
    pub(crate) fn generalize_slice_cursor(
        &mut self,
        cursor: &SliceCursor,
    ) -> Option<CursorStorage> {
        if self.cursor_is_zero_sized(cursor) {
            let storage = self.zst_cursor_state(cursor)?;
            let (_, end_path) = self.cursor_field_paths(cursor)?;
            let ty = self.field_value(cursor.local, &end_path)?.ty;
            let remaining = self.fresh_integer_input("iterator_remaining", self.tcx.types.usize);
            self.push_path_constraint(remaining.le(&storage.end));
            // ZST iteration leaves the aligned pointer fixed and changes the
            // byte displacement encoded in `end`. VM address arithmetic
            // uses an integer representative for this wrapping distance.
            let mut end = VmValue::new(&storage.start + remaining, ty);
            end.facts.init = true;
            self.write_local_path(cursor.local, end_path, end);
            return Some(storage);
        }
        if cursor.stride.is_none() {
            if cursor.count.is_some_and(|count| {
                !self
                    .field_value(cursor.local, &[count])
                    .is_some_and(|v| self.path_implies(&v.z3_term.eq(0)))
            }) {
                return None;
            }
            let (storage, stride, mut ptr) = self.symbolic_cursor_state(cursor)?;
            let (path, _) = self.cursor_field_paths(cursor)?;
            let index = self.fresh_integer_input("iterator_index", self.tcx.types.usize);
            self.push_path_constraint(index.le(&storage.end - &storage.start));
            let displacement = &index * &stride;
            ptr.z3_term += &displacement;
            ptr.facts.in_bounds = false;
            let provenance = ptr.provenance.as_mut()?;
            provenance.offset += displacement;
            provenance.offset_kind = Some(OffsetKind::Element {
                index: &storage.start + &index,
                stride,
            });
            self.write_local_path(cursor.local, path, ptr);
            if let Some(count) = cursor.count {
                self.set_field_value(
                    cursor.local,
                    vec![count],
                    VmValue::new(index, self.tcx.types.usize),
                );
            }
            return Some(storage);
        }
        let (alloc, start, end, ptr) = self.slice_cursor_span(cursor)?;
        let bytes = &end - &start;
        let ty = self.frame_body().local_decls[cursor.local].ty;
        let owned = ty
            .ty_adt_def()
            .is_some_and(|adt| type_ids::is_std_vec_into_iter(adt.did()));
        if self.alloc(alloc).has_unbounded_size()
            && !(owned && self.has_bounded_range(alloc, &ptr.z3_term, &bytes))
        {
            return None;
        }
        let mut ptr = ptr.clone();
        let stride = self.int(cursor.stride?);
        if !self.path_implies(&ptr.provenance.as_ref()?.offset.rem(&stride).eq(0)) {
            return None;
        }
        if cursor.count.is_some_and(|count| {
            !self
                .field_value(cursor.local, &[count])
                .is_some_and(|value| self.path_implies(&value.z3_term.eq(0)))
        }) || !self.path_implies(
            &(start.ge(0)
                & start.le(&end)
                & end.le(self.allocation_size(alloc))
                & start.rem(&stride).eq(0)
                & end.rem(&stride).eq(0)),
        ) {
            return None;
        }
        let index = self.fresh_integer_input("iterator_index", self.tcx.types.usize);
        let displacement = &index * &stride;
        self.push_path_constraint((&start + &displacement).le(&end));
        ptr.z3_term += &displacement;
        ptr.facts.in_bounds = false;
        let provenance = ptr.provenance.as_mut()?;
        let actual_index = &index + provenance.offset.div(&stride);
        provenance.offset += displacement;
        provenance.offset_kind = Some(OffsetKind::Element {
            index: actual_index,
            stride,
        });
        let (path, _) = self.cursor_field_paths(cursor)?;
        self.set_field_value(cursor.local, path, ptr);
        if let Some(count) = cursor.count {
            self.set_field_value(
                cursor.local,
                vec![count],
                VmValue::new(index, self.tcx.types.usize),
            );
        }
        Some(CursorStorage { alloc, start, end })
    }

    pub(crate) fn preserves_slice_cursor(
        &self,
        cursor: &SliceCursor,
        storage: &CursorStorage,
    ) -> bool {
        if self.cursor_is_zero_sized(cursor) {
            return self.zst_cursor_state(cursor).is_some_and(|current| {
                current.alloc == storage.alloc
                    && self.path_implies(
                        &(current.start.eq(&storage.start) & current.end.le(&storage.end)),
                    )
            });
        }
        let Some(stride) = cursor.stride else {
            return self
                .symbolic_cursor_state(cursor)
                .is_some_and(|(current, _, _)| {
                    let mut preserved =
                        current.start.ge(&storage.start) & current.end.eq(&storage.end);
                    if let Some(count) = cursor.count {
                        let Some(value) = self.field_value(cursor.local, &[count]) else {
                            return false;
                        };
                        preserved =
                            preserved & (&current.start - &storage.start).eq(&value.z3_term);
                    }
                    current.alloc == storage.alloc && self.path_implies(&preserved)
                });
        };
        let Some((alloc, current, end, _)) = self.slice_cursor_span(cursor) else {
            return false;
        };
        let stride = self.int(stride);
        let displacement = &current - &storage.start;
        let position = if let Some(count) = cursor.count {
            let Some(value) = self.field_value(cursor.local, &[count]) else {
                return false;
            };
            displacement.eq(&value.z3_term * &stride) & value.z3_term.ge(0)
        } else {
            displacement.rem(&stride).eq(0)
        };
        alloc == storage.alloc
            && self.path_implies(
                &(end.eq(&storage.end) & current.ge(&storage.start) & current.le(end) & position),
            )
    }

    fn cursor_is_zero_sized(&self, cursor: &SliceCursor) -> bool {
        cursor.stride.map_or_else(
            || {
                let ty = self.frame_body().local_decls[cursor.local].ty;
                matches!(ty.kind(), TyKind::Adt(_, args) if args.types().next()
                .is_some_and(|elem| self.path_implies(&self.size_sym_read(elem).eq(0))))
            },
            |stride| stride == 0,
        )
    }

    /// Use element indices rather than dividing symbolic byte offsets.
    fn symbolic_cursor_state(
        &self,
        cursor: &SliceCursor,
    ) -> Option<(CursorStorage, Int, VmValue<'tcx>)> {
        let (alloc, start_offset, end_offset, ptr) = self.slice_cursor_span(cursor)?;
        let (_, end_path) = self.cursor_field_paths(cursor)?;
        let end = self.field_value(cursor.local, &end_path)?;
        let ptr_prov = ptr.provenance.as_ref()?;
        let end_prov = end.provenance.as_ref()?;
        let Some(OffsetKind::Element {
            index: limit,
            stride,
        }) = &end_prov.offset_kind
        else {
            return None;
        };
        let start = match &ptr_prov.offset_kind {
            Some(OffsetKind::Element {
                index,
                stride: ptr_stride,
            }) if ptr_stride == stride => index.clone(),
            None | Some(OffsetKind::Field) if ptr_prov.offset.simplify().as_u64() == Some(0) => {
                self.int(0)
            }
            _ => return None,
        };
        let bytes = (limit - &start) * stride;
        if !self.path_implies(&(stride.gt(0) & start.ge(0) & start.le(limit))) {
            return None;
        }
        // Vec iteration uses the recorded initialized byte range. For a shared
        // slice, relate both cursor offsets to the original allocation, even
        // when the iterator was created from a borrowed prefix.
        let owned = self.frame_body().local_decls[cursor.local]
            .ty
            .ty_adt_def()
            .is_some_and(|adt| type_ids::is_std_vec_into_iter(adt.did()));
        let bounded = if owned {
            ptr_prov.alloc_id == alloc
                && end_prov.alloc_id == alloc
                && self.has_bounded_range(alloc, &ptr.z3_term, &bytes)
        } else {
            !self.alloc(alloc).has_unbounded_size()
                && self.path_implies(
                    &(start_offset.eq(&start * stride)
                        & end_offset.eq(limit * stride)
                        & end_offset.le(self.allocation_size(alloc))),
                )
        };
        if !bounded {
            return None;
        }
        Some((
            CursorStorage {
                alloc,
                start,
                end: limit.clone(),
            },
            stride.clone(),
            ptr.clone(),
        ))
    }

    // For a ZST cursor, keep the fixed pointer and the bound on remaining
    // elements in place of its start and end byte offsets.
    fn zst_cursor_state(&self, cursor: &SliceCursor) -> Option<CursorStorage> {
        let (path, _) = self.cursor_field_paths(cursor)?;
        let ptr = self.field_value(cursor.local, &path)?;
        let alloc = self.root_alloc(ptr.provenance_alloc_id()?);
        if self.allocation_is_dead(alloc) {
            return None;
        }
        Some(CursorStorage {
            alloc,
            start: ptr.z3_term.clone(),
            end: self.std_iter_remaining(cursor.local)?,
        })
    }

    fn slice_cursor_span(
        &self,
        cursor: &SliceCursor,
    ) -> Option<(AllocId, Int, Int, &VmValue<'tcx>)> {
        let (start_path, end_path) = self.cursor_field_paths(cursor)?;
        let start = self.field_value(cursor.local, &start_path)?;
        let end = self.field_value(cursor.local, &end_path)?;
        let start_prov = start.provenance.as_ref()?;
        let end_prov = end.provenance.as_ref()?;
        let (alloc, start_offset) = self.storage_location(start_prov.alloc_id, &start_prov.offset);
        let (end_alloc, end_offset) = self.storage_location(end_prov.alloc_id, &end_prov.offset);
        (alloc == end_alloc && !self.alloc(alloc).dead).then_some((
            alloc,
            start_offset,
            end_offset,
            start,
        ))
    }

    fn cursor_field_paths(&self, cursor: &SliceCursor) -> Option<(Vec<usize>, Vec<usize>)> {
        let root = self.frame_body().local_decls[cursor.local].ty;
        let ty = mir_utils::projected_field_ty(self.tcx, root, &cursor.fields)?;
        let (start_index, end_index) = iterator_endpoints(ty)?;
        let mut start = cursor.fields.clone();
        let mut end = cursor.fields.clone();
        start.push(start_index);
        end.push(end_index);
        Some((start, end))
    }
}
