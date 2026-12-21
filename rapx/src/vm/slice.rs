//! Slice metadata, views, and range-based indexing.

#[cfg(not(rapx_ty_kind_ref))]
use crate::compat::TyKindRef as _;
use rustc_middle::{
    mir::Local,
    ty::{Ty, TyKind},
};
use z3::ast::{Ast, Bool, Int, forall_const};

use crate::contract::{
    ContractExpr, ContractPlace, PlaceBase, Property, PropertyArg, PropertyKind,
};
use crate::def_ids::{
    lang_api::{self, LangItem},
    type_ids,
};
use crate::util::mir_utils;
use crate::vm::query_context::QueryContext;

use super::state::{AllocId, Provenance, ValueSource, VmExecutor, VmValue};

const MAX_EXPANDED_INDEX_PREFIX: u64 = 64;

struct IndexArray<'tcx> {
    ty: Ty<'tcx>,
    index_ty: Ty<'tcx>,
    capacity: Int,
    storage: Option<AllocId>,
}

impl IndexArray<'_> {
    fn prefix_count(&self, prefix: &Int) -> Option<u64> {
        match (prefix.simplify().as_u64(), self.capacity.as_u64()) {
            (Some(prefix), Some(capacity)) => Some(prefix.min(capacity)),
            (Some(count), None) | (None, Some(count)) => Some(count),
            (None, None) => None,
        }
        .filter(|count| *count <= MAX_EXPANDED_INDEX_PREFIX)
    }
}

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
        self.slice_index_start_with(ty, term, || self.index_field(index_local, path, 0))
    }

    fn slice_index_start_with(
        &self,
        ty: Ty<'tcx>,
        term: &Int,
        start_field: impl Fn() -> Option<Int>,
    ) -> Option<Int> {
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
        self.slice_index_range_with(ty, term, |field| self.index_field(index_local, path, field))
    }

    fn slice_index_range_with(
        &self,
        ty: Ty<'tcx>,
        term: &Int,
        field: impl Fn(usize) -> Option<Int>,
    ) -> Option<(Int, Option<Int>)> {
        let start = self.slice_index_start_with(ty, term, || field(0))?;
        let TyKind::Adt(def, _) = ty.kind() else {
            let end = &start + &self.int(1);
            return Some((start, Some(end)));
        };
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

    pub(crate) fn index_contract_condition(
        &self,
        property: &Property<'tcx>,
        query: Option<&QueryContext<'tcx>>,
    ) -> Option<Bool> {
        match property.kind()? {
            PropertyKind::IndicesInBound => self.indices_in_bound_condition(property, query),
            PropertyKind::NonOverlapPrefix => self.non_overlap_prefix_condition(property, query),
            _ => None,
        }
    }

    fn eval_index_contract_term(
        &self,
        expression: &ContractExpr<'tcx>,
        query: Option<&QueryContext<'tcx>>,
    ) -> Option<Int> {
        match query {
            Some(query) => self.eval_contract_tree(expression, Some(query)),
            None => self.eval_contract_expr_simple(expression),
        }
    }

    /// Check index values against a logical slice length independently of pointer bounds.
    fn indices_in_bound_condition(
        &self,
        property: &Property<'tcx>,
        query: Option<&QueryContext<'tcx>>,
    ) -> Option<Bool> {
        let [
            PropertyArg::Expr(ContractExpr::Place(place)),
            PropertyArg::Expr(length),
            tail @ ..,
        ] = property.args()
        else {
            return None;
        };
        let array = self.contract_index_array(place, query)?;
        let eval = |expr| self.eval_index_contract_term(expr, query);
        let length = eval(length)?;
        let capacity_term = &array.capacity;
        let prefix = match tail {
            [] => capacity_term.clone(),
            [PropertyArg::Expr(prefix)] => eval(prefix)?,
            _ => return None,
        };
        let prefix_ok = prefix.ge(0) & prefix.le(capacity_term);
        let strict = match array.index_ty.kind_ref() {
            TyKind::Uint(rustc_middle::ty::UintTy::Usize) => true,
            TyKind::Adt(def, _) => match mir_utils::range_kind(self.tcx, def.did()) {
                mir_utils::RangeKind::Range => false,
                mir_utils::RangeKind::RangeInclusive => true,
                _ => return None,
            },
            _ => return None,
        };
        let index_in_bound = |index: &Int| {
            let (start, end) = self.contract_index_range(&array, index)?;
            let end = end?;
            let valid_range = if strict {
                start.lt(&end)
            } else {
                start.le(&end)
            };
            Some(valid_range & end.le(&length))
        };
        let all_in_bounds = if let Some(count) = array.prefix_count(&prefix) {
            let conditions = (0..count)
                .map(|k| {
                    let index = self.int(k);
                    Some(index.lt(&prefix).implies(&index_in_bound(&index)?))
                })
                .collect::<Option<Vec<_>>>()?;
            Bool::and(&conditions)
        } else {
            let index = Int::fresh_const("index");
            forall_const(
                &[&index],
                &[],
                &(index.ge(0) & index.lt(&prefix)).implies(&index_in_bound(&index)?),
            )
        };
        Some(prefix_ok & all_in_bounds)
    }

    fn non_overlap_prefix_condition(
        &self,
        property: &Property<'tcx>,
        query: Option<&QueryContext<'tcx>>,
    ) -> Option<Bool> {
        let [
            PropertyArg::Expr(ContractExpr::Place(place)),
            PropertyArg::Expr(prefix),
            tail @ ..,
        ] = property.args()
        else {
            return None;
        };
        let array = self.contract_index_array(place, query)?;
        let prefix = self.eval_index_contract_term(prefix, query)?;
        let mut conditions = vec![prefix.ge(0), prefix.le(&array.capacity)];
        let other = match tail {
            [] => None,
            [PropertyArg::Expr(other)] => {
                let other = self.eval_index_contract_term(other, query)?;
                conditions.extend([other.ge(0), other.lt(&array.capacity)]);
                Some(other)
            }
            _ => return None,
        };
        let other_needs_quantifier = other.as_ref().is_some_and(|other| {
            other.simplify().as_u64().is_none()
                && !array
                    .capacity
                    .as_u64()
                    .is_some_and(|capacity| capacity <= MAX_EXPANDED_INDEX_PREFIX)
        });
        let Some(count) = array
            .prefix_count(&prefix)
            .filter(|_| !other_needs_quantifier)
        else {
            let left = Int::fresh_const("left_index");
            let left_range = self.contract_index_range(&array, &left)?;
            let domain = left.ge(0) & left.lt(&prefix);
            let disjoint = if let Some(other) = other {
                let right_range = self.contract_index_range(&array, &other)?;
                forall_const(
                    &[&left],
                    &[],
                    &domain.implies(&Self::index_ranges_overlap(&left_range, &right_range).not()),
                )
            } else {
                let right = Int::fresh_const("right_index");
                let right_range = self.contract_index_range(&array, &right)?;
                let domain = domain & left.lt(&right) & right.lt(&prefix);
                forall_const(
                    &[&left, &right],
                    &[],
                    &domain.implies(&Self::index_ranges_overlap(&left_range, &right_range).not()),
                )
            };
            conditions.push(disjoint);
            return Some(Bool::and(&conditions));
        };
        let ranges = (0..count)
            .map(|index| self.contract_index_range(&array, &self.int(index)))
            .collect::<Option<Vec<_>>>()?;
        if let Some(other) = other {
            if !ranges.is_empty() {
                let candidates = if let Some(index) = other.simplify().as_u64() {
                    index..index.checked_add(1)?
                } else {
                    0..array.capacity.as_u64()?
                };
                for candidate in candidates {
                    let other_range = self.contract_index_range(&array, &self.int(candidate))?;
                    for (k, left) in ranges.iter().enumerate() {
                        let compare =
                            other.eq(self.int(candidate)) & self.int(k as u64).lt(&prefix);
                        conditions.push(
                            compare.implies(&Self::index_ranges_overlap(left, &other_range).not()),
                        );
                    }
                }
            }
        } else {
            for (i, left) in ranges.iter().enumerate() {
                for (j, right) in ranges.iter().enumerate().skip(i + 1) {
                    conditions.push(
                        self.int(j as u64)
                            .lt(&prefix)
                            .implies(&Self::index_ranges_overlap(left, right).not()),
                    );
                }
            }
        }
        Some(Bool::and(&conditions))
    }

    /// Give immutable array arguments and MIR reads of their elements the
    /// same symbolic values during replay of index predicates.
    pub(crate) fn materialize_index_array_parameter(&mut self, local: Local) {
        let Some(value) = self.local_value(local) else {
            return;
        };
        let TyKind::Ref(_, array, rustc_middle::ty::Mutability::Not) = value.ty.kind_ref() else {
            return;
        };
        let TyKind::Array(element, length) = array.kind_ref() else {
            return;
        };
        let (array, element) = (*array, *element);
        let Some(count) =
            mir_utils::eval_array_len(self.tcx, length).and_then(|len| usize::try_from(len).ok())
        else {
            return;
        };
        let Some(storage) = value.provenance_alloc_id() else {
            return;
        };
        if !value.facts.read_only || !self.content(storage).values.is_empty() {
            return;
        }
        if !element.is_usize() || count as u64 > MAX_EXPANDED_INDEX_PREFIX {
            return;
        }
        for index in 0..count {
            let term = self.fresh_integer_input("index_element", element);
            let mut element_value = VmValue::new(term, element);
            element_value.facts.init = true;
            self.store_value(storage, array, vec![index], element_value);
        }
    }

    fn contract_index_array(
        &self,
        place: &ContractPlace,
        query: Option<&QueryContext<'tcx>>,
    ) -> Option<IndexArray<'tcx>> {
        if !place.projections.is_empty() {
            return None;
        }
        let local = match (place.base, query) {
            (PlaceBase::Arg(index), Some(query)) => query.args.get(index)?.place()?.as_local()?,
            (PlaceBase::Local(index), Some(query)) if query.callee.is_some() => self
                .callsite_operand_for_local(query, index)?
                .place()?
                .as_local()?,
            (base, _) => base.to_local(),
        };
        let ty = self.frame_body().local_decls[local].ty;
        let (array_ty, storage) = match ty.kind_ref() {
            TyKind::Array(..) => (ty, self.local_alloc_id(local)),
            TyKind::Ref(_, array, _) => {
                let value = self.local_value(local)?;
                let provenance = value.provenance.as_ref()?;
                if provenance.offset.simplify().as_u64() != Some(0) {
                    return None;
                }
                (*array, Some(provenance.alloc_id))
            }
            _ => return None,
        };
        let TyKind::Array(index_ty, capacity) = array_ty.kind_ref() else {
            return None;
        };
        let capacity = match mir_utils::eval_array_len(self.tcx, capacity) {
            Some(capacity) => self.int(capacity),
            None if matches!(capacity.kind(), rustc_middle::ty::ConstKind::Param(_)) => {
                self.const_len_term(capacity)
            }
            None => return None,
        };
        Some(IndexArray {
            ty: array_ty,
            index_ty: *index_ty,
            capacity,
            storage,
        })
    }

    pub(crate) fn index_array_element(&self, local: Local, index: &Int) -> Option<Int> {
        let array =
            self.contract_index_array(&ContractPlace::local(local.as_usize(), vec![]), None)?;
        if !array.index_ty.is_usize() {
            return None;
        }
        self.contract_index_range(&array, index)
            .map(|(start, _)| start)
    }

    fn contract_index_range(
        &self,
        array: &IndexArray<'tcx>,
        index: &Int,
    ) -> Option<(Int, Option<Int>)> {
        let storage = array.storage?;
        if self.alloc(storage).dead
            || self
                .content(self.root_alloc(storage))
                .indexed_elements_modified
        {
            return None;
        }
        if let Some(index) = index
            .simplify()
            .as_u64()
            .and_then(|i| usize::try_from(i).ok())
            && let Some(value) = self.load_value(storage, array.ty, &[index])
        {
            let field = |i| {
                self.load_value(storage, array.ty, &[index, i])
                    .map(|v| v.z3_term.clone())
            };
            return self.slice_index_range_with(array.index_ty, &value.z3_term, field);
        }
        // Match the byte offsets used by MIR reads of the same immutable input.
        let offset = index * self.int(self.known_size_of_ty(array.index_ty)?);
        if array.index_ty.is_usize() {
            let value = self.shared_input_scalar(storage, &offset, array.index_ty)?;
            return self.slice_index_range_with(array.index_ty, &value.z3_term, |_| None);
        }
        let field = |field| {
            self.shared_input_field(storage, &offset, array.index_ty, field)
                .map(|value| value.z3_term)
        };
        self.slice_index_range_with(array.index_ty, &field(0)?, field)
    }

    fn index_ranges_overlap(
        (left_start, left_end): &(Int, Option<Int>),
        (right_start, right_end): &(Int, Option<Int>),
    ) -> Bool {
        let starts_before = |start: &Int, end: &Option<Int>| match end {
            Some(end) => start.lt(end),
            None => Bool::from_bool(true),
        };
        starts_before(left_start, right_end) & starts_before(right_start, left_end)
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
        let mut overlaps = Vec::new();
        for (i, left) in ranges.iter().enumerate() {
            for right in &ranges[i + 1..] {
                overlaps.push(Self::index_ranges_overlap(left, right));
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
