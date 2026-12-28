//! Slice metadata, views, and range-based indexing.

#[cfg(not(rapx_ty_kind_ref))]
use crate::compat::TyKindRef as _;
use crate::contract::MirBase as _;
use rustc_hir::def_id::DefId;
use rustc_middle::{
    mir::Local,
    ty::{Ty, TyKind},
};
use safety_tags::logic::slice::{self, SliceIndexKind};
use safety_tags::spec::{
    InBound, IndexInBound, IndexInBoundArgs, IndicesDisjoint, IndicesDisjointArgs, IndicesInBound,
    IndicesInBoundArgs, NonOverlap, SliceOffset, SliceResult, SliceSelection,
};
use z3::{
    FuncDecl, Sort,
    ast::{Ast, Bool, Int, forall_const},
};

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

impl slice::SliceLogic for VmExecutor<'_> {
    fn one(&self) -> Int {
        self.int(1)
    }

    fn select(&self, condition: &Bool, yes: &Int, no: &Int) -> Int {
        condition.ite(yes, no)
    }
}

const MAX_EXPANDED_INDEX_PREFIX: u64 = 64;

/// An opaque index is identified by its slot in an immutable array. Do not
/// infer a particular range representation or equality of different slots.
#[derive(Clone)]
pub(super) enum IndexValue {
    Range(Int, Option<Int>),
    Slot { allocation: Int, position: Int },
}

impl IndexValue {
    // Abstract endpoints belong to an immutable index value. Neither the
    // address of the cloned temporary nor the caller's element size is a key.
    fn region(&self, limit: &Int) -> Option<(Int, Int)> {
        let Self::Slot {
            allocation,
            position,
        } = self
        else {
            return None;
        };
        let int = Sort::int();
        let endpoint = |name: &'static str| {
            FuncDecl::new(name, &[&int, &int, &int], &int)
                .apply(&[allocation, position, limit])
                .as_int()
        };
        Some((endpoint("index_start")?, endpoint("index_end")?))
    }
}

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
    pub(crate) fn is_core_align_to(&self, callee: DefId) -> bool {
        if self.tcx.crate_name(callee.krate).as_str() != "core" {
            return false;
        }
        let name = self.tcx.def_path_str(callee);
        name.ends_with("::align_to") || name.ends_with("::align_to_mut")
    }

    /// Core's align_to partitions a bounded input; its output slices share that storage.
    pub(crate) fn record_align_to_result_spans(
        &mut self,
        callee: DefId,
        source: &VmValue<'tcx>,
        destination: Local,
    ) {
        if !self.is_core_align_to(callee) {
            return;
        }
        let Some(source_id) = source.provenance_alloc_id() else {
            return;
        };
        let Some(source_ty) = mir_utils::pointee_ty(source.ty) else {
            return;
        };
        if !matches!(source_ty.kind(), TyKind::Slice(_)) {
            return;
        }
        let source_bytes = self.access_bytes(source, Some(source_ty), self.int(1));
        if !self.has_bounded_range(source_id, &source.z3_term, &source_bytes) {
            return;
        }
        for index in 0..3 {
            let Some(result) = self.field_value(destination, &[index]).cloned() else {
                continue;
            };
            if result.provenance_alloc_id() != Some(source_id) {
                continue;
            }
            let Some(slice_ty) = mir_utils::pointee_ty(result.ty) else {
                continue;
            };
            if !matches!(slice_ty.kind(), TyKind::Slice(_)) {
                continue;
            }
            if let Some(span) = self.bounded_span(&result, slice_ty) {
                self.alloc_mut(source_id).record_bound(span);
            }
        }
    }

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
        // A Vec's initialized length is stored in its header, independently
        // of the allocation backing its spare capacity.
        if let TyKind::Adt(adt, _) = ty.kind()
            && type_ids::is_std_vec(adt.did())
        {
            let index = adt
                .non_enum_variant()
                .fields
                .iter()
                .position(|f| f.name.as_str() == "len")?;
            return self
                .load_value(val.provenance_alloc_id()?, ty, &[index])
                .map(|v| v.z3_term.clone());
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

    pub(crate) fn slice_offset_index(
        &self,
        dest: Local,
        index: safety_tags::ir::SliceOffsetIndex,
    ) -> Option<(Local, VmValue<'tcx>)> {
        use safety_tags::ir::SliceOffsetIndex;
        match index {
            SliceOffsetIndex::Place(place) => {
                let local = place.to_local();
                Some((local, self.local_value(local)?.clone()))
            }
            // A usize has no range fields, so its local is never read.
            SliceOffsetIndex::Literal(value) => Some((
                dest,
                VmValue::new(self.int(u64::try_from(value).ok()?), self.tcx.types.usize),
            )),
        }
    }

    /// An unresolved associated output may still require slice metadata.
    fn slice_output_is_slice(&self, ty: Ty<'tcx>) -> Option<bool> {
        let mut pointee = mir_utils::pointee_ty(ty)?;
        if matches!(pointee.kind(), TyKind::Alias(..)) {
            pointee = self
                .tcx
                .try_normalize_erasing_regions(
                    crate::compat::typing_env_post_analysis(
                        self.tcx,
                        self.path_state.current_frame.typing_owner(),
                    ),
                    rustc_type_ir::Unnormalized::dummy(pointee),
                )
                .ok()?;
        }
        match pointee.kind() {
            TyKind::Slice(_) | TyKind::Str => Some(true),
            TyKind::Alias(..) => None,
            _ => Some(false),
        }
    }

    /// Missing metadata must never select the thin-pointer comparison.
    pub(crate) fn slice_result_shape<'a>(
        &self,
        result: &'a VmValue<'tcx>,
        expected_len: Option<&'a Int>,
    ) -> Option<SliceResult<'a, Int>> {
        if self.slice_output_is_slice(result.ty)? {
            Some(SliceResult::Slice {
                actual: result.slice_metadata_len()?,
                expected: expected_len?,
            })
        } else {
            Some(SliceResult::Thin)
        }
    }

    pub(crate) fn slice_offset_condition(
        &self,
        result: &VmValue<'tcx>,
        slice: &VmValue<'tcx>,
        start: &Int,
        stride: &Int,
        shape: SliceResult<'_, Int>,
    ) -> Option<Bool> {
        if result.provenance_alloc_id()? != slice.provenance_alloc_id()? {
            return None;
        }
        Some(SliceOffset::check_condition(
            self,
            &result.z3_term,
            &slice.z3_term,
            start,
            stride,
            shape,
        ))
    }

    pub(crate) fn apply_slice_offset(
        &mut self,
        dest: Local,
        base: &VmValue<'tcx>,
        index: &VmValue<'tcx>,
        index_local: Local,
        previous: Option<&VmValue<'tcx>>,
    ) -> bool {
        let dest_ty = self.frame_body().local_decls[dest].ty;
        // A projection such as `I::Output` may be a slice, so it is treated as
        // one: its start may equal the length, and it has its own length.
        let is_slice = self.slice_output_is_slice(dest_ty).unwrap_or(true);
        // The selected span is measured in elements, even for a ZST.
        // A proved entry snapshot identifies the same slot across calls.
        let limit = self.len_from_value(base);
        let (exact_start, exact_len) =
            match self.slice_index_parts(index, index_local, limit.as_ref()) {
                Some((start, len)) => (Some(start), len),
                None => (None, None),
            };
        let selected = self
            .snapshot_slot(index)
            .and_then(|slot| self.select_region(slot, limit.as_ref()?));
        let start = exact_start
            .clone()
            .or_else(|| selected.as_ref().map(|(start, _)| start.clone()))
            .unwrap_or_else(|| Int::fresh_const("slice_offset_index"));
        let output_len = is_slice.then(|| {
            exact_len
                .or_else(|| {
                    selected
                        .as_ref()
                        .map(|(_, end)| safety_tags::formula::range_len(self, &start, end))
                })
                .unwrap_or_else(|| Int::fresh_const("slice_offset_len"))
        });
        // Only constrain abstract results. Implementation checks must prove
        // concrete offsets without assuming the equality being checked.
        if exact_start.is_none() {
            let Some(limit) = limit else {
                return false;
            };
            self.push_path_constraint(InBound::check_slice_span(
                self,
                &start,
                output_len.as_ref(),
                &limit,
            ));
        }
        let offset = VmValue::new(start, self.tcx.types.usize);
        self.apply_pointer_add(dest, base, &offset, None, base.facts.in_bounds);
        // A call may already have a symbolic result. Bind it to the same
        // relation checked at return. An opaque placeholder may only have an
        // address, in which case the materialized value supplies the metadata.
        if let Some(previous) = previous {
            let shape = self.slice_result_shape(previous, output_len.as_ref());
            let condition = shape.and_then(|shape| {
                let stride = self.pointer_stride_term(dest, base, None);
                self.slice_offset_condition(previous, base, &offset.z3_term, &stride, shape)
            });
            if let Some(condition) = condition {
                self.push_path_constraint(condition);
            } else if let Some(expected) = self.local_value(dest) {
                self.push_path_constraint(previous.z3_term.eq(&expected.z3_term));
            }
        }
        if let Some(len) = output_len
            && let Some(mut value) = self.local_value(dest).cloned()
        {
            value.source = ValueSource::SliceLen(len);
            self.set_local(dest, value);
        }
        true
    }

    pub(crate) fn is_bound_pair(ty: Ty<'tcx>) -> bool {
        let TyKind::Tuple(fields) = ty.kind() else {
            return false;
        };
        fields.len() == 2
            && fields.iter().all(|field| {
                matches!(field.kind(), TyKind::Adt(adt, args)
                if type_ids::is_range_bound(adt.did()) && args.type_at(0).is_usize())
            })
    }

    /// Whether the slice length is needed to tell what this index selects.
    pub(crate) fn index_depends_on_len(ty: Ty<'tcx>) -> bool {
        Self::is_bound_pair(ty)
            || matches!(ty.kind(), TyKind::Adt(def, _)
                if type_ids::is_clamp_index(def.did()) || type_ids::is_last_index(def.did()))
    }

    /// Both data-carrying variants share one usize field. Keep the tag
    /// separate so the MIR match and the contract read the same input.
    pub(super) fn materialize_bound_pair(&mut self, local: Local, ty: Ty<'tcx>) {
        let TyKind::Tuple(fields) = ty.kind() else {
            return;
        };
        for (i, field) in fields.iter().enumerate() {
            let mut bound = VmValue::new(Int::fresh_const("bound"), field);
            bound.source = self.symbolic_enum_source(field);
            self.set_field_value(local, vec![i], bound);
            let payload = VmValue::new(Int::fresh_const("bound_value"), self.tcx.types.usize);
            self.set_field_value(local, vec![i, 0], payload);
        }
    }

    fn bound_pair_selection(
        &self,
        local: Local,
        path: &[usize],
        limit: &Int,
    ) -> Option<SliceSelection<Int>> {
        let bound = |i| {
            let mut path = path.to_vec();
            path.push(i);
            let field = self.field_value(local, &path)?;
            let tag = field.discriminant()?;
            let TyKind::Adt(adt, _) = field.ty.kind() else {
                return None;
            };
            let variant = |name: &str| {
                let (id, _) = adt
                    .variants()
                    .iter_enumerated()
                    .find(|(_, v)| v.name.as_str() == name)?;
                Some(tag.eq(self.variant_discriminant_term(field.ty, id)?))
            };
            let included = variant("Included")?;
            let excluded = variant("Excluded")?;
            path.push(0);
            let value = match self.field_value(local, &path) {
                Some(v) => v.z3_term.clone(),
                None if self.path_implies(&variant("Unbounded")?) => self.int(0),
                None => return None,
            };
            Some(slice::SliceBound {
                included,
                excluded,
                value,
            })
        };
        Some(slice::bound_pair(self, bound(0)?, bound(1)?, limit))
    }

    /// `Clamp` replaces each endpoint of its inner index by the largest valid
    /// one if it is too big. `Last` is the largest valid element index.
    fn clamped_selection(
        &self,
        ty: Ty<'tcx>,
        local: Local,
        path: &[usize],
        limit: &Int,
    ) -> Option<SliceSelection<Int>> {
        let TyKind::Adt(def, args) = ty.kind() else {
            return None;
        };
        // `len - 1` wraps for an empty slice, so no element index is valid.
        let (_, usize_max, ..) = self.integer_limits(self.tcx.types.usize)?;
        let is_empty = limit.eq(self.int(0));
        let last = is_empty.ite(&usize_max, &(limit - self.int(1)));
        if type_ids::is_last_index(def.did()) {
            return Some(SliceSelection::Element(last));
        }
        let inner = args.type_at(0);
        let kind = match self.slice_index_kind(inner)? {
            // Only the endpoints are read, not the iterator state.
            SliceIndexKind::RangeInclusiveIter => SliceIndexKind::RangeInclusive,
            kind => kind,
        };
        let max = match kind {
            SliceIndexKind::Element
            | SliceIndexKind::RangeInclusive
            | SliceIndexKind::RangeToInclusive => &last,
            _ => limit,
        };
        slice::normalize(self, kind, |i| {
            let mut path = path.to_vec();
            path.push(0);
            if kind != SliceIndexKind::Element {
                path.push(i);
            }
            let value = &self.field_value(local, &path)?.z3_term;
            Some(value.le(max).ite(value, max))
        })
    }

    /// Keep a known start when the slice length cannot be resolved. A
    /// slice result still needs its expected length before it can be proved.
    pub(crate) fn slice_index_parts(
        &self,
        index: &VmValue<'tcx>,
        index_local: Local,
        limit: Option<&Int>,
    ) -> Option<(Int, Option<Int>)> {
        let selection = if Self::index_depends_on_len(index.ty) {
            self.slice_selection_at(index.ty, &index.z3_term, index_local, &[], limit?)?
        } else {
            let kind = self.slice_index_kind(index.ty)?;
            let read = |i| self.index_field(index_local, &[], i);
            if kind == SliceIndexKind::Element {
                return Some((index.z3_term.clone(), None));
            }
            let Some(selection) = slice::normalize(self, kind, read) else {
                return Some((slice::start(self, kind, read)?, None));
            };
            selection
        };
        let len = slice::output_len(self, &selection, limit);
        let (SliceSelection::Element(start) | SliceSelection::Range { start, .. }) = selection;
        Some((start, len))
    }

    fn slice_index_kind(&self, ty: Ty<'tcx>) -> Option<SliceIndexKind> {
        use mir_utils::RangeKind;
        if ty.is_usize() {
            return Some(SliceIndexKind::Element);
        }
        let TyKind::Adt(def, _) = ty.kind() else {
            return None;
        };
        let id = def.did();
        Some(match mir_utils::range_kind(self.tcx, id) {
            RangeKind::Range => SliceIndexKind::Range,
            RangeKind::RangeFrom => SliceIndexKind::RangeFrom,
            RangeKind::RangeTo => SliceIndexKind::RangeTo,
            RangeKind::RangeInclusive
                if lang_api::matches(self.tcx, id, LangItem::RangeInclusiveStruct) =>
            {
                SliceIndexKind::RangeInclusiveIter
            }
            RangeKind::RangeInclusive => SliceIndexKind::RangeInclusive,
            RangeKind::Other if type_ids::is_index_range(id) => SliceIndexKind::Range,
            RangeKind::Other
                if lang_api::matches(self.tcx, id, LangItem::RangeToInclusive)
                    || lang_api::matches(self.tcx, id, LangItem::RangeToInclusiveCopy) =>
            {
                SliceIndexKind::RangeToInclusive
            }
            RangeKind::Other if lang_api::matches(self.tcx, id, LangItem::RangeFull) => {
                SliceIndexKind::RangeFull
            }
            RangeKind::Other => return None,
        })
    }

    pub(crate) fn slice_selection_at(
        &self,
        ty: Ty<'tcx>,
        term: &Int,
        local: Local,
        path: &[usize],
        limit: &Int,
    ) -> Option<SliceSelection<Int>> {
        if Self::is_bound_pair(ty) {
            return self.bound_pair_selection(local, path, limit);
        }
        if Self::index_depends_on_len(ty) {
            return self.clamped_selection(ty, local, path, limit);
        }
        self.slice_selection_with(ty, term, |i| self.index_field(local, path, i))
    }

    /// Stored index endpoints for disjointness checks, with an open end
    /// represented by `None`.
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
        let kind = self.slice_index_kind(ty)?;
        slice::stored_bounds(self, kind, |i| {
            if kind == SliceIndexKind::Element {
                Some(term.clone())
            } else {
                field(i)
            }
        })
    }

    pub(crate) fn slice_selection_with(
        &self,
        ty: Ty<'tcx>,
        term: &Int,
        field: impl Fn(usize) -> Option<Int>,
    ) -> Option<SliceSelection<Int>> {
        let kind = self.slice_index_kind(ty)?;
        slice::normalize(self, kind, |i| {
            if kind == SliceIndexKind::Element {
                Some(term.clone())
            } else {
                field(i)
            }
        })
    }

    fn index_contract_local(
        &self,
        place: &ContractPlace,
        query: Option<&QueryContext<'tcx>>,
    ) -> Option<Local> {
        if !place.projections.is_empty() {
            return None;
        }
        // A JSON Arg_N refers to a formal local when checking the impl itself.
        let Some(query) = query.filter(|q| q.callee.is_some()) else {
            return Some(place.base.to_local());
        };
        match place.base {
            PlaceBase::Arg(index) => query.args.get(index)?.place()?.as_local(),
            PlaceBase::Local(index) => self
                .callsite_operand_for_local(query, index)?
                .place()?
                .as_local(),
            PlaceBase::Return => None,
        }
    }

    /// Read the index through the shared reference passed to a trait method.
    /// The same range conversion is used for elements of an index array.
    fn referenced_index(
        &self,
        arg: &PropertyArg<'tcx>,
        query: Option<&QueryContext<'tcx>>,
    ) -> Option<(Ty<'tcx>, IndexValue)> {
        let PropertyArg::Expr(ContractExpr::Place(place)) = arg else {
            return None;
        };
        let local = self.index_contract_local(place, query)?;
        let value = self.local_value(local)?;
        let TyKind::Ref(_, ty, _) = value.ty.kind_ref() else {
            return None;
        };
        let ty = *ty;
        let provenance = value.provenance.as_ref()?;
        let id = provenance.alloc_id;
        if self.alloc(id).dead || self.content(self.root_alloc(id)).indexed_elements_modified {
            return None;
        }
        let offset = &provenance.offset;
        if matches!(ty.kind(), TyKind::Param(_)) {
            return Some((ty, self.referenced_slot(provenance, ty)?));
        }
        let read = |field: Option<usize>| {
            if offset.simplify().as_u64() == Some(0)
                && let Some(v) = self.load_value(id, ty, field.as_slice())
            {
                return Some(v.z3_term.clone());
            }
            if let Some(i) = field
                && let Some(term) = self.index_field(local, &[], i)
            {
                return Some(term);
            }
            match field {
                Some(i) => self.shared_input_field(id, offset, ty, i),
                None => self.shared_input_scalar(id, offset, ty),
            }
            .map(|v| v.z3_term)
        };
        let term = if ty.is_usize() {
            read(None)?
        } else {
            read(Some(0))?
        };
        let (start, end) = self.slice_index_range_with(ty, &term, |i| read(Some(i)))?;
        Some((ty, IndexValue::Range(start, end)))
    }

    pub(super) fn referenced_slot(
        &self,
        provenance: &Provenance,
        ty: Ty<'tcx>,
    ) -> Option<IndexValue> {
        let position = match &provenance.offset_kind {
            Some(super::state::OffsetKind::Element { index, stride })
                if Some(stride) == self.cached_size(ty) =>
            {
                index.clone()
            }
            _ if provenance.offset.simplify().as_u64() == Some(0) => self.int(0),
            _ => return None,
        };
        self.index_slot(provenance.alloc_id, ty, &position)
    }

    pub(crate) fn snapshot_index_bound(
        &self,
        slice: &VmValue<'tcx>,
        index: &VmValue<'tcx>,
    ) -> Option<Bool> {
        self.index_in_bound(
            index.ty,
            self.snapshot_slot(index)?,
            &self.len_from_value(slice)?,
        )
    }

    // Instantiate the separation implication only for actual projections.
    // Expanding every quantified loop invariant into endpoint arithmetic
    // would also burden unrelated bounds and iterator queries.
    fn select_region(&mut self, slot: IndexValue, limit: &Int) -> Option<(Int, Int)> {
        let (start, end) = slot.region(limit)?;
        for i in 0..self.path_state.constraints.selected_slots.len() {
            let (previous, previous_limit) = &self.path_state.constraints.selected_slots[i];
            if limit != previous_limit {
                continue;
            }
            let (left, right) = previous.region(limit)?;
            if left == start && right == end {
                return Some((start, end));
            }
            let disjoint = self.indices_disjoint(previous, &slot)?;
            self.path_state
                .constraints
                .disjoint_ranges
                .push(disjoint.implies(&(right.le(&start) | end.le(&left))));
        }
        self.path_state
            .constraints
            .selected_slots
            .push((slot, limit.clone()));
        Some((start, end))
    }

    fn snapshot_slot(&self, index: &VmValue<'tcx>) -> Option<IndexValue> {
        let ValueSource::EntryIndex {
            allocation,
            position,
        } = &index.source
        else {
            return None;
        };
        Some(IndexValue::Slot {
            allocation: allocation.clone(),
            position: position.clone(),
        })
    }

    fn index_slot(&self, storage: AllocId, ty: Ty<'tcx>, index: &Int) -> Option<IndexValue> {
        let (root, origin) = self.storage_location(storage, &self.int(0));
        if origin.as_u64() != Some(0)
            || self.allocation_is_dead(storage)
            || self.content(root).indexed_elements_modified
            || !mir_utils::frozen_non_zst_param(self.tcx, self.path_state.current_frame.typing_owner(), ty)
            || !self.frame_body().args_iter().any(|local| {
                let Some(value) = self.local_value(local) else { return false };
                if let ValueSource::IndexArrayInput(original) = &value.source {
                    return *original == root && self.local_alloc_id(local) == Some(root)
                        && matches!(value.ty.kind_ref(), TyKind::Array(element, _) if *element == ty);
                }
                value.facts.read_only && value.provenance_alloc_id() == Some(root)
                    && matches!(value.ty.kind(), TyKind::Ref(_, array, rustc_middle::ty::Mutability::Not)
                        if matches!(array.kind_ref(), TyKind::Array(element, _) if *element == ty))
            })
        {
            return None;
        }
        Some(IndexValue::Slot {
            allocation: self.int(root.0 as u64),
            position: index.clone(),
        })
    }

    fn index_in_bound(&self, ty: Ty<'tcx>, value: IndexValue, len: &Int) -> Option<Bool> {
        let (start, end) = match &value {
            IndexValue::Range(start, end) => (start, end.as_ref()?),
            IndexValue::Slot {
                allocation,
                position,
            } => {
                let i = Sort::int();
                return FuncDecl::new("index_in_bound", &[&i, &i, &i], &Sort::bool())
                    .apply(&[allocation, position, len])
                    .as_bool();
            }
        };
        let allow_empty = match ty.kind_ref() {
            TyKind::Uint(rustc_middle::ty::UintTy::Usize) => false,
            TyKind::Adt(def, _) => match mir_utils::range_kind(self.tcx, def.did()) {
                mir_utils::RangeKind::Range => true,
                mir_utils::RangeKind::RangeInclusive => false,
                _ => return None,
            },
            _ => return None,
        };
        Some(IndexInBound::check_range(self, start, end, len, allow_empty))
    }

    pub(crate) fn index_contract_condition(
        &self,
        property: &Property<'tcx>,
        query: Option<&QueryContext<'tcx>>,
    ) -> Option<Bool> {
        match property.kind()? {
            PropertyKind::IndexInBound => {
                let args = IndexInBoundArgs::from_property(property)?;
                let (ty, index) = self.referenced_index(args.index, query)?;
                self.index_in_bound(
                    ty,
                    index,
                    &self.eval_index_contract_term(args.len, query.filter(|q| q.callee.is_some()))?,
                )
            }
            PropertyKind::IndicesDisjoint => {
                let args = IndicesDisjointArgs::from_property(property)?;
                let (ty, left) = self.referenced_index(args.left, query)?;
                let (other, right) = self.referenced_index(args.right, query)?;
                (ty == other).then_some(())?;
                self.indices_disjoint(&left, &right)
            }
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
        let (indices, length, prefix) = match property.args() {
            // Loop proofs add a private prefix operand to the public contract.
            [indices, PropertyArg::Expr(len), PropertyArg::Expr(prefix)] => {
                (indices, len, Some(prefix))
            }
            _ => {
                let args = IndicesInBoundArgs::from_property(property)?;
                (args.indices, args.len, None)
            }
        };
        let PropertyArg::Expr(ContractExpr::Place(place)) = indices else {
            return None;
        };
        let array = self.contract_index_array(place, query)?;
        let eval = |expr| self.eval_index_contract_term(expr, query);
        let length = eval(length)?;
        let capacity_term = &array.capacity;
        let prefix = match prefix {
            None => capacity_term.clone(),
            Some(prefix) => eval(prefix)?,
        };
        let prefix_ok = IndicesInBound::check_prefix(self, &prefix, capacity_term);
        let index_in_bound = |index: &Int| {
            let value = self.contract_index_value(&array, index)?;
            self.index_in_bound(array.index_ty, value, &length)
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
                &IndicesInBound::check_member(self, &index, &prefix).implies(&index_in_bound(&index)?),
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
        let mut conditions = vec![IndicesInBound::check_prefix(self, &prefix, &array.capacity)];
        let other = match tail {
            [] => None,
            [PropertyArg::Expr(other)] => {
                let other = self.eval_index_contract_term(other, query)?;
                conditions.push(IndicesInBound::check_member(self, &other, &array.capacity));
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
            let left_range = self.contract_index_value(&array, &left)?;
            let domain = IndicesInBound::check_member(self, &left, &prefix);
            let disjoint = if let Some(other) = other {
                let right_range = self.contract_index_value(&array, &other)?;
                forall_const(
                    &[&left],
                    &[],
                    &domain.implies(&self.indices_disjoint(&left_range, &right_range)?),
                )
            } else {
                let right = Int::fresh_const("right_index");
                let right_range = self.contract_index_value(&array, &right)?;
                let domain = domain & left.lt(&right) & right.lt(&prefix);
                forall_const(
                    &[&left, &right],
                    &[],
                    &domain.implies(&self.indices_disjoint(&left_range, &right_range)?),
                )
            };
            conditions.push(disjoint);
            return Some(Bool::and(&conditions));
        };
        let ranges = (0..count)
            .map(|index| self.contract_index_value(&array, &self.int(index)))
            .collect::<Option<Vec<_>>>()?;
        if let Some(other) = other {
            if !ranges.is_empty() {
                let candidates = if let Some(index) = other.simplify().as_u64() {
                    index..index.checked_add(1)?
                } else {
                    0..array.capacity.as_u64()?
                };
                for candidate in candidates {
                    let other_range = self.contract_index_value(&array, &self.int(candidate))?;
                    for (k, left) in ranges.iter().enumerate() {
                        let compare =
                            other.eq(self.int(candidate)) & self.int(k as u64).lt(&prefix);
                        conditions
                            .push(compare.implies(&self.indices_disjoint(left, &other_range)?));
                    }
                }
            }
        } else {
            for (i, left) in ranges.iter().enumerate() {
                for (j, right) in ranges.iter().enumerate().skip(i + 1) {
                    conditions.push(
                        self.int(j as u64)
                            .lt(&prefix)
                            .implies(&self.indices_disjoint(left, right)?),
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
        let local = self.index_contract_local(place, query)?;
        let ty = self.frame_body().local_decls[local].ty;
        let (array_ty, storage) = match ty.kind_ref() {
            TyKind::Array(element, _) if matches!(element.kind(), TyKind::Param(_)) => {
                let storage = self.local_alloc_id(local)?;
                if self.allocation_is_dead(storage)
                    || self.content(storage).indexed_elements_modified
                {
                    return None;
                }
                let ValueSource::IndexArrayInput(original) = self.local_value(local)?.source else {
                    return None;
                };
                (ty, Some(original))
            }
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

    pub(crate) fn index_array_region(
        &self,
        local: Local,
        index: &Int,
        slice: Local,
    ) -> Option<(Int, Option<Int>)> {
        let array =
            self.contract_index_array(&ContractPlace::local(local.as_usize(), vec![]), None)?;
        if array.index_ty.is_usize() {
            return self
                .contract_index_range(&array, index)
                .map(|(start, _)| (start, None));
        }
        let limit = self.len_from_value(self.local_value(slice)?)?;
        let (start, end) = self.contract_index_value(&array, index)?.region(&limit)?;
        let len = end - &start;
        Some((start, Some(len)))
    }

    fn contract_index_value(&self, array: &IndexArray<'tcx>, index: &Int) -> Option<IndexValue> {
        if matches!(array.index_ty.kind(), TyKind::Param(_)) {
            return self.index_slot(array.storage?, array.index_ty, index);
        }
        let (start, end) = self.contract_index_range(array, index)?;
        Some(IndexValue::Range(start, end))
    }

    /// Pairwise disjointness is symmetric. The two orientations share one
    /// uninterpreted relation, with no additional axioms about index values.
    fn indices_disjoint(&self, left: &IndexValue, right: &IndexValue) -> Option<Bool> {
        match (left, right) {
            (IndexValue::Range(a, b), IndexValue::Range(c, d)) => Some(IndicesDisjoint::check_ranges(
                self,
                (a, b.as_ref()),
                (c, d.as_ref()),
            )),
            (
                IndexValue::Slot {
                    allocation: a,
                    position: i,
                },
                IndexValue::Slot {
                    allocation: b,
                    position: j,
                },
            ) => {
                let int = Sort::int();
                let overlap =
                    FuncDecl::new("index_overlap", &[&int, &int, &int, &int], &Sort::bool());
                let overlap_forward = overlap.apply(&[a, i, b, j]).as_bool()?;
                let overlap_reverse = overlap.apply(&[b, j, a, i]).as_bool()?;
                Some(IndicesDisjoint::check_opaque(overlap_forward, overlap_reverse))
            }
            _ => None,
        }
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
                overlaps.push(NonOverlap::check_index_overlap(
                    self,
                    (&left.0, left.1.as_ref()),
                    (&right.0, right.1.as_ref()),
                ));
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
