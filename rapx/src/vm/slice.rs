//! Slice metadata, views, and range-based indexing.

#[cfg(not(rapx_ty_kind_ref))]
use crate::compat::TyKindRef as _;
use rustc_middle::{
    mir::Local,
    ty::{Ty, TyKind},
};
use z3::ast::{Bool, Int};

use crate::def_ids::{
    lang_api::{self, LangItem},
    type_ids,
};
use crate::util::mir_utils;

use super::state::{AllocId, Provenance, ValueSource, VmExecutor, VmValue};

impl<'tcx> VmExecutor<'tcx> {
    /// Whether a declared index bound applies to this slice and index value.
    pub(crate) fn has_matching_index_access_fact(
        &self,
        slice_val: &VmValue<'tcx>,
        index_val: &VmValue<'tcx>,
    ) -> bool {
        let Some(slice_len) = self.len_from_value(slice_val) else {
            return false;
        };
        index_val
            .facts
            .index_bounds
            .as_deref()
            .is_some_and(|facts| {
                facts.iter().any(|fact| {
                    fact.slice_addr == slice_val.z3_term
                        && fact.slice_len == slice_len
                        && fact.index_term == index_val.z3_term
                })
            })
    }

    /// Give a returned slice reference its own bounds while sharing its parent's storage.
    pub(crate) fn materialize_slice_ref_return(&mut self, dest: Local) {
        let Some(mut result) = self.local_value(dest).cloned() else {
            return;
        };
        let TyKind::Ref(_, slice_ty, _) = result.ty.kind() else {
            return;
        };
        // Only explicit slice metadata can distinguish a subslice from its parent.
        let ValueSource::SliceLen(slice_len) = &result.source else {
            return;
        };
        let Some(parent) = result.provenance.as_ref() else {
            return;
        };
        let parent_id = parent.alloc_id;
        let elem_ty = match slice_ty.kind_ref() {
            TyKind::Slice(elem) => *elem,
            TyKind::Alias(..) => match self.alloc(parent_id).element_ty.as_ty() {
                Some(elem) => elem,
                None => return,
            },
            _ => return,
        };

        let align = self.align_sym(elem_ty);
        let size = self.size_sym(elem_ty);
        let (view_id, _) =
            self.allocate_slice(slice_len.clone(), size, align.clone(), Some(elem_ty));
        let view = self.alloc_mut(view_id);
        view.base = result.z3_term.clone();
        view.parent = Some(parent.clone());

        // A live parent may still contain uninitialized elements.
        let initialized = !self.alloc(parent_id).dead && self.content(parent_id).facts.init;
        self.content_mut(view_id).facts.init = initialized;

        result.provenance = Some(Provenance {
            alloc_id: view_id,
            offset: self.int(0),
            offset_kind: None,
        });
        result.facts.non_null = true;
        result.facts.in_bounds = true;
        result.facts.align_n = Some(align);
        self.set_local(dest, result);
    }

    /// Return a recorded slice length or an array type's declared length.
    pub(crate) fn slice_len_of_alloc(&self, alloc_id: AllocId) -> Option<Int> {
        let alloc = self.alloc(alloc_id);
        if let Some(len) = alloc.slice_len() {
            return Some(len.clone());
        }
        let elem_ty = alloc.element_ty.as_ty()?;
        let TyKind::Array(_, count) = elem_ty.kind_ref() else {
            return None;
        };
        Some(self.const_len_term(count))
    }

    /// Resolve `core::ops::IndexRange::len()` as `end - start`.
    pub(crate) fn try_index_range_len(&self, val: &VmValue<'tcx>) -> Option<Int> {
        let TyKind::Adt(adt_def, _) = val.ty.kind() else {
            return None;
        };
        if !type_ids::is_index_range(adt_def.did()) {
            return None;
        }
        let alloc_id = val.provenance_alloc_id()?;
        let field_index = |name| {
            adt_def
                .non_enum_variant()
                .fields
                .iter()
                .position(|field| field.name.as_str() == name)
        };
        let values = &self.content(alloc_id).values;
        let start = values
            .get(&(val.ty, vec![field_index("start")?]))?
            .z3_term
            .clone();
        let end = values
            .get(&(val.ty, vec![field_index("end")?]))?
            .z3_term
            .clone();
        Some(Int::sub(&[&end, &start]))
    }

    /// Resolve range length or slice length from metadata and backing storage.
    pub(crate) fn len_from_value(&self, val: &VmValue<'tcx>) -> Option<Int> {
        if let ValueSource::SliceLen(len) = &val.source {
            return Some(len.clone());
        }
        if let Some(len) = self.try_index_range_len(val) {
            return Some(len);
        }
        let mut ty = val.ty;
        while let TyKind::Ref(_, inner, _) | TyKind::RawPtr(inner, _) = ty.kind_ref() {
            ty = *inner;
        }
        if matches!(
            ty.kind(),
            TyKind::Slice(..) | TyKind::Str | TyKind::Array(..)
        ) {
            self.slice_len_of_alloc(val.provenance_alloc_id()?)
        } else {
            None
        }
    }

    pub(crate) fn apply_slice_offset(
        &mut self,
        dest: Local,
        base: &VmValue<'tcx>,
        index: &VmValue<'tcx>,
        index_local: Local,
    ) -> bool {
        let dest_ty = self.frame_body().local_decls[dest].ty;
        // A projection such as `I::Output` may be a slice, so it is treated as
        // one: its start may equal the length, and it has its own length.
        let is_slice = mir_utils::pointee_ty(dest_ty).is_some_and(|ty| {
            matches!(
                ty.kind(),
                TyKind::Slice(_) | TyKind::Str | TyKind::Alias(..)
            )
        });
        let start = if let Some(start) = self.slice_index_start(index, index_local) {
            start
        } else {
            let Some(len) = self.len_from_value(base) else {
                return false;
            };
            let start = Int::fresh_const("slice_offset_index");
            self.push_path_constraint(start.ge(&self.int(0)));
            self.push_path_constraint(if is_slice {
                start.le(&len)
            } else {
                start.lt(&len)
            });
            start
        };
        let offset = VmValue::new(start, self.tcx.types.usize);
        self.apply_pointer_add(dest, base, &offset, None, base.facts.in_bounds);
        // A sub-slice has its own length. When it cannot be computed, it is
        // unknown; it is never the length of the whole base slice.
        if is_slice && let Some(mut value) = self.local_value(dest).cloned() {
            let len = self
                .slice_index_output_len(base, index, index_local)
                .unwrap_or_else(|| Int::fresh_const("slice_offset_len"));
            value.source = ValueSource::SliceLen(len);
            self.set_local(dest, value);
        }
        true
    }

    pub(crate) fn slice_index_start(
        &self,
        index: &VmValue<'tcx>,
        index_local: Local,
    ) -> Option<Int> {
        self.slice_index_start_at(index.ty, &index.z3_term, index_local, &[])
    }

    /// [`Self::slice_index_start`] for an index of type `ty` and value `term`
    /// stored at field `path` of `index_local`, such as one element of an
    /// array of indices. An empty `path` is the whole local.
    pub(crate) fn slice_index_start_at(
        &self,
        ty: Ty<'tcx>,
        term: &Int,
        index_local: Local,
        path: &[usize],
    ) -> Option<Int> {
        let start_field = || self.index_field(index_local, path, 0);
        match ty.kind() {
            TyKind::Uint(rustc_middle::ty::UintTy::Usize) => Some(term.clone()),
            TyKind::Adt(def, _) => match mir_utils::range_kind(self.tcx, def.did()) {
                mir_utils::RangeKind::RangeTo => Some(self.int(0)),
                mir_utils::RangeKind::RangeFrom
                | mir_utils::RangeKind::Range
                | mir_utils::RangeKind::RangeInclusive => start_field(),
                mir_utils::RangeKind::Other => {
                    if type_ids::is_index_range(def.did()) {
                        start_field()
                    } else {
                        (lang_api::matches(self.tcx, def.did(), LangItem::RangeToInclusive)
                            || lang_api::matches(self.tcx, def.did(), LangItem::RangeFull))
                        .then(|| self.int(0))
                    }
                }
            },
            _ => None,
        }
    }

    pub(crate) fn slice_index_output_len(
        &self,
        base: &VmValue<'tcx>,
        index: &VmValue<'tcx>,
        index_local: Local,
    ) -> Option<Int> {
        self.slice_index_output_len_at(base, index.ty, &index.z3_term, index_local, &[])
    }

    /// [`Self::slice_index_output_len`] for an index stored at field `path` of
    /// `index_local`, as in [`Self::slice_index_start_at`].
    pub(crate) fn slice_index_output_len_at(
        &self,
        base: &VmValue<'tcx>,
        ty: Ty<'tcx>,
        term: &Int,
        index_local: Local,
        path: &[usize],
    ) -> Option<Int> {
        if !ty.is_adt() {
            return None;
        }
        let (start, end) = self.slice_index_range_at(ty, term, index_local, path)?;
        let end = match end {
            Some(end) => end,
            None => self.len_from_value(base)?,
        };
        Some(end - &start)
    }

    /// The positions an index selects, as in [`Self::slice_index_start_at`]:
    /// the first one, and the one after the last, which is `None` when the
    /// index runs to the end of the slice.
    fn slice_index_range_at(
        &self,
        ty: Ty<'tcx>,
        term: &Int,
        index_local: Local,
        path: &[usize],
    ) -> Option<(Int, Option<Int>)> {
        let start = self.slice_index_start_at(ty, term, index_local, path)?;
        let TyKind::Adt(def, _) = ty.kind() else {
            let end = &start + &self.int(1);
            return Some((start, Some(end)));
        };
        let field = |k: usize| self.index_field(index_local, path, k);
        let end = match mir_utils::range_kind(self.tcx, def.did()) {
            mir_utils::RangeKind::Range => Some(field(1)?),
            mir_utils::RangeKind::RangeInclusive => Some(field(1)? + &self.int(1)),
            mir_utils::RangeKind::RangeTo => Some(field(0)?),
            mir_utils::RangeKind::RangeFrom => None,
            mir_utils::RangeKind::Other if type_ids::is_index_range(def.did()) => Some(field(1)?),
            mir_utils::RangeKind::Other => {
                if lang_api::matches(self.tcx, def.did(), LangItem::RangeToInclusive) {
                    Some(field(0)? + &self.int(1))
                } else if lang_api::matches(self.tcx, def.did(), LangItem::RangeFull) {
                    None
                } else {
                    return None;
                }
            }
        };
        Some((start, end))
    }

    /// For every pair of elements of the index array `local`, the condition
    /// that they overlap, as `GetDisjointMutIndex::is_overlapping` defines it.
    /// `None` when the length is not known or an element has no value.
    pub(crate) fn index_pair_overlaps(&self, local: Local) -> Option<Vec<Bool>> {
        let TyKind::Array(elem_ty, len) = self.frame_body().local_decls[local].ty.kind_ref() else {
            return None;
        };
        let n = usize::try_from(mir_utils::eval_array_len(self.tcx, len)?).ok()?;
        let ranges = (0..n)
            .map(|i| {
                let element = self.field_value(local, &[i])?;
                self.slice_index_range_at(*elem_ty, &element.z3_term, local, &[i])
            })
            .collect::<Option<Vec<_>>>()?;
        // An index without an end, such as `start..`, ends after every start.
        let starts_before = |start: &Int, end: &Option<Int>| match end {
            Some(end) => start.lt(end),
            None => Bool::from_bool(true),
        };
        let mut overlaps = Vec::new();
        for (i, (left_start, left_end)) in ranges.iter().enumerate() {
            for (right_start, right_end) in &ranges[i + 1..] {
                overlaps.push(Bool::and(&[
                    &starts_before(left_start, right_end),
                    &starts_before(right_start, left_end),
                ]));
            }
        }
        Some(overlaps)
    }

    /// Field `k` of the index stored at field `path` of `index_local`.
    fn index_field(&self, index_local: Local, path: &[usize], k: usize) -> Option<Int> {
        let mut path = path.to_vec();
        path.push(k);
        self.field_value(index_local, &path)
            .map(|value| value.z3_term.clone())
    }
}
