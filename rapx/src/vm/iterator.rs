//! Slice iterator lengths and byte ranges with known item order.

use rustc_hir::def_id::DefId;
use rustc_middle::{
    mir::Local,
    ty::{Ty, TyCtxt, TyKind},
};
use z3::ast::{Ast, Int};

use super::state::{AllocId, OffsetKind, Provenance, ValueFacts, ValueSource, VmExecutor, VmValue};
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

    /// Read `end_or_len` as a count for ZSTs, or as a pointer distance otherwise.
    pub(crate) fn std_slice_iter_len(&self, local: Local) -> Option<Int> {
        let ty = self.local_value(local)?.ty;
        let TyKind::Adt(adt, args) = ty.peel_refs().kind() else {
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

/// A fixed slice backing a cursor induction. Endpoints are byte offsets into
/// the allocation of the immutable array parameter.
pub(crate) struct SliceCursor {
    pub(crate) local: Local,
    stride: u64,
    count: Option<usize>,
    fields: Vec<usize>,
}

impl SliceCursor {
    pub(crate) fn new<'tcx>(
        tcx: TyCtxt<'tcx>,
        caller: DefId,
        local: Local,
        ty: Ty<'tcx>,
    ) -> Option<Self> {
        let TyKind::Adt(def, args) = ty.kind() else {
            return None;
        };
        let (iter, count, fields) = if diagnostic_api::is_enumerate(tcx, def.did()) {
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
        let TyKind::Adt(def, args) = iter.kind() else {
            return None;
        };
        if !type_ids::is_std_iter_or_itermut(def.did()) {
            return None;
        }
        let elem = args.types().next()?;
        let stride = mir_utils::layout_of_ty(tcx, caller, elem)?.size.bytes();
        (stride != 0).then_some(Self {
            local,
            stride,
            count,
            fields,
        })
    }
}

#[derive(Clone)]
pub(crate) struct CursorStorage {
    alloc: AllocId,
    start: Int,
    end: Int,
}

impl<'tcx> VmExecutor<'tcx> {
    /// Lift the initialized cursor to an arbitrary aligned position in the same slice.
    pub(crate) fn generalize_slice_cursor(
        &mut self,
        cursor: &SliceCursor,
    ) -> Option<CursorStorage> {
        let (alloc, start, end, ptr) = self.slice_cursor_span(cursor)?;
        let mut ptr = ptr.clone();
        let stride = self.int(cursor.stride);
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
        let mut path = cursor.fields.clone();
        path.push(0);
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
        let Some((alloc, current, end, _)) = self.slice_cursor_span(cursor) else {
            return false;
        };
        let stride = self.int(cursor.stride);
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

    fn slice_cursor_span(
        &self,
        cursor: &SliceCursor,
    ) -> Option<(AllocId, Int, Int, &VmValue<'tcx>)> {
        let mut path = cursor.fields.clone();
        path.push(0);
        let start = self.field_value(cursor.local, &path)?;
        *path.last_mut()? = 1;
        let end = self.field_value(cursor.local, &path)?;
        let start_prov = start.provenance.as_ref()?;
        let end_prov = end.provenance.as_ref()?;
        let (alloc, start_offset) = self.storage_location(start_prov.alloc_id, &start_prov.offset);
        let (end_alloc, end_offset) = self.storage_location(end_prov.alloc_id, &end_prov.offset);
        let storage = self.alloc(alloc);
        (alloc == end_alloc && !storage.dead && !storage.has_unbounded_size()).then_some((
            alloc,
            start_offset,
            end_offset,
            start,
        ))
    }
}
