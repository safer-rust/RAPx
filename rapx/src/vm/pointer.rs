//! Pointer fields, transparent wrappers, and provenance-preserving arithmetic.

use super::layout::FieldVisit;
#[cfg(not(rapx_ty_kind_ref))]
use crate::compat::TyKindRef as _;
use rustc_abi::VariantIdx;
use rustc_middle::{
    mir::{BinOp, Local},
    ty::{Ty, TyKind},
};
use z3::{
    SatResult, Solver,
    ast::{Ast, Bool, Int},
};

use super::state::{AllocId, OffsetKind, Provenance, ValueFacts, ValueSource, VmExecutor, VmValue};
use crate::{
    contract::{PropertyKind, type_invariants::has_owner_ptr_invariant},
    def_ids::type_ids,
    util::mir_utils,
};

impl<'tcx> VmExecutor<'tcx> {
    fn live_box_bases(&self) -> impl Iterator<Item = &Int> {
        // Only simultaneously live, non-ZST boxes have distinct bases.
        // External objects can alias even when their allocation IDs differ.
        self.path_state
            .mem_units
            .iter()
            .map(|unit| &unit.allocation)
            .filter(|a| a.fresh_box && !a.dead && !a.function_var_may_free && !a.drop_may_free)
            .map(|a| &a.base)
    }

    /// Resolve exact allocation bases before asking SMT about expressions
    /// such as offsets. A nonempty live box also cannot have a null base.
    pub(super) fn same_address(&self, a: &Int, b: &Int) -> Option<bool> {
        if a == b {
            return Some(true);
        }
        let known = |p: &Int| p.as_u64() == Some(0) || self.live_box_bases().any(|base| base == p);
        if known(a) && known(b) {
            return Some(false);
        }
        self.decided(a.eq(b))
    }

    pub(super) fn decided(&self, condition: Bool) -> Option<bool> {
        if let Some(value) = condition.simplify().as_bool() {
            return Some(value);
        }
        let solver = Solver::new();
        self.assert_all(&solver);
        let live: Vec<_> = self.live_box_bases().collect();
        if live.len() > 1 {
            solver.assert(Int::distinct(&live));
        }
        solver.push();
        solver.assert(&condition);
        if crate::solver::check(&solver) == SatResult::Unsat {
            return Some(false);
        }
        solver.pop(1).ok()?;
        solver.assert(condition.not());
        (crate::solver::check(&solver) == SatResult::Unsat).then_some(true)
    }

    /// Pointee size, using a concrete allocation type when the pointer is generic.
    fn pointer_element_size(&self, ptr: &VmValue<'tcx>) -> Option<Int> {
        let pointee = mir_utils::pointee_ty(ptr.ty)?;
        let ty = if matches!(pointee.kind(), TyKind::Param(_)) {
            ptr.provenance_alloc_id()
                .and_then(|id| self.alloc(id).element_ty.as_ty())
                .filter(|ty| !matches!(ty.kind(), TyKind::Param(_)))
                .unwrap_or(pointee)
        } else {
            pointee
        };
        Some(self.size_sym_read(ty))
    }

    /// Distance in elements between pointers into one allocation.
    /// Use tracked element indices before dividing byte offsets by element size.
    pub(crate) fn pointer_element_distance(
        &self,
        ptr: &VmValue<'tcx>,
        end: &VmValue<'tcx>,
    ) -> Option<Int> {
        let pp = ptr.provenance.as_ref()?;
        let ep = end.provenance.as_ref()?;
        if pp.alloc_id != ep.alloc_id {
            return None;
        }
        if mir_utils::pointee_ty(ptr.ty)? != mir_utils::pointee_ty(end.ty)? {
            return None;
        }
        let elem_of = |p: &Provenance| -> Option<Int> {
            match &p.offset_kind {
                Some(OffsetKind::Element { index, .. }) => Some(index.clone()),
                None if p.offset.simplify().as_u64() == Some(0) => Some(self.int(0)),
                _ => None,
            }
        };
        let same_stride = match (&pp.offset_kind, &ep.offset_kind) {
            (
                Some(OffsetKind::Element { stride: left, .. }),
                Some(OffsetKind::Element { stride: right, .. }),
            ) => left.simplify() == right.simplify(),
            _ => true,
        };
        if same_stride && let (Some(pe), Some(ee)) = (elem_of(pp), elem_of(ep)) {
            return Some(Int::sub(&[&ee, &pe]));
        }
        let size = self.pointer_element_size(ptr)?;
        let positive = size.simplify().as_u64().is_some_and(|size| size > 0)
            || self
                .path_state
                .constraints
                .term_caches
                .non_zst
                .contains(&size)
            || self.path_implies(&size.gt(&self.int(0)));
        if !positive {
            return None;
        }
        let diff = Int::sub(&[&ep.offset, &pp.offset]);
        Some(diff.div(&size))
    }

    /// Compare same-allocation pointers through their element indices when the stride is positive.
    pub(crate) fn pointer_index_comparison(
        &mut self,
        op: BinOp,
        lhs: &VmValue<'tcx>,
        rhs: &VmValue<'tcx>,
    ) -> Option<Bool> {
        if !matches!(op, BinOp::Eq | BinOp::Ne) {
            return None;
        }
        let lp = lhs.provenance.as_ref()?;
        let rp = rhs.provenance.as_ref()?;
        if lp.alloc_id != rp.alloc_id {
            return None;
        }
        let pointee = mir_utils::pointee_ty(lhs.ty)?;
        if Some(pointee) != mir_utils::pointee_ty(rhs.ty)
            || !pointee.is_sized(
                self.tcx,
                crate::compat::typing_env_post_analysis(self.tcx, self.current_def_id()),
            )
        {
            return None;
        }
        let element = |prov: &Provenance| match &prov.offset_kind {
            Some(OffsetKind::Element { index, .. }) => Some(index.clone()),
            None if prov.offset.simplify().as_u64() == Some(0) => Some(self.int(0)),
            _ => None,
        };
        let stride = match (&lp.offset_kind, &rp.offset_kind) {
            (
                Some(OffsetKind::Element { stride: left, .. }),
                Some(OffsetKind::Element { stride: right, .. }),
            ) if left.simplify() == right.simplify() => Some(left.clone()),
            (Some(OffsetKind::Element { stride, .. }), None) if element(rp).is_some() => {
                Some(stride.clone())
            }
            (None, Some(OffsetKind::Element { stride, .. })) if element(lp).is_some() => {
                Some(stride.clone())
            }
            _ => None,
        };
        let stride = stride?;
        let (left, right) = element(lp).zip(element(rp))?;
        let positive = self
            .path_state
            .constraints
            .term_caches
            .non_zst
            .contains(&stride)
            || self.path_implies(&stride.gt(&self.int(0)));
        if !positive {
            return None;
        }
        self.path_state
            .constraints
            .term_caches
            .non_zst
            .insert(stride);
        let eq = left.eq(&right);
        Some(if matches!(op, BinOp::Eq) {
            eq
        } else {
            eq.not()
        })
    }

    /// Follow only representation-preserving projections. The pointer in
    /// Box is an owning field even when the allocator is not zero-sized.
    pub(super) fn pointer_representation_path(&self, mut ty: Ty<'tcx>, path: &[usize]) -> bool {
        for &index in path {
            if matches!(ty.kind(), TyKind::Adt(def, _) if type_ids::is_std_box(def.did())) {
                let Some(pointer) = self.container_ptr_field(ty) else {
                    return false;
                };
                if pointer.first() != Some(&index) {
                    return false;
                }
                let Some(field) = mir_utils::projected_field_ty(self.tcx, ty, &[index]) else {
                    return false;
                };
                ty = field;
            } else if let Some((field, inner)) = self.transparent_field(ty)
                && index == field
            {
                ty = inner;
            } else {
                return false;
            }
        }
        while let Some(inner) = self.transparent_field_ty(ty) {
            ty = inner;
        }
        if let TyKind::Pat(inner, _) = ty.kind_ref() {
            ty = *inner;
        }
        matches!(ty.kind(), TyKind::RawPtr(..) | TyKind::Ref(..))
    }

    /// Return the pointee of a direct raw-pointer field in a transparent struct.
    pub(crate) fn transparent_struct_ptr_pointee(&self, ty: Ty<'tcx>) -> Option<Ty<'tcx>> {
        let (_, field_ty) = self.transparent_field(ty)?;
        // Newer toolchains represent NonNull's pointer as a pattern type.
        let field_ty = match field_ty.kind_ref() {
            TyKind::Pat(inner, _) => *inner,
            _ => field_ty,
        };
        match field_ty.kind_ref() {
            TyKind::RawPtr(pointee, _) => Some(*pointee),
            _ => None,
        }
    }

    /// Return the variant and pointee when exactly one enum variant contains
    /// a transparent pointer struct.
    /// Limitation: only a sole field containing a transparent struct with a
    /// direct raw-pointer field is recognized. Direct pointer payloads, nested
    /// wrappers, and multiple matching variants are not covered.
    pub(crate) fn transparent_enum_ptr_pointee(&self, ty: Ty<'tcx>) -> Option<(usize, Ty<'tcx>)> {
        let TyKind::Adt(adt, args) = ty.kind() else {
            return None;
        };
        if !adt.is_enum() {
            return None;
        }
        let mut candidates = adt
            .variants()
            .iter_enumerated()
            .filter_map(|(index, variant)| {
                if variant.fields.len() != 1 {
                    return None;
                }
                let field_ty = mir_utils::field_ty(self.tcx, variant.fields.iter().next()?, args);
                self.transparent_struct_ptr_pointee(field_ty)
                    .map(|pointee| (index.as_usize(), pointee))
            });
        let candidate = candidates.next()?;
        candidates.next().is_none().then_some(candidate)
    }

    /// Return the pointee of a transparent pointer struct or an enum containing one.
    pub(crate) fn transparent_wrapped_ptr_pointee(&self, ty: Ty<'tcx>) -> Option<Ty<'tcx>> {
        self.transparent_struct_ptr_pointee(ty).or_else(|| {
            self.transparent_enum_ptr_pointee(ty)
                .map(|(_, pointee)| pointee)
        })
    }

    /// Recover a transparent pointer payload when its field was not stored.
    pub(crate) fn transparent_enum_payload_value(
        &self,
        enum_value: &VmValue<'tcx>,
        variant_index: usize,
    ) -> Option<VmValue<'tcx>> {
        let (pointer_variant, _) = self.transparent_enum_ptr_pointee(enum_value.ty)?;
        if pointer_variant != variant_index {
            return None;
        }
        enum_value.provenance.as_ref()?;
        let TyKind::Adt(adt, args) = enum_value.ty.kind() else {
            return None;
        };
        let variant = adt.variants().get(VariantIdx::from_usize(variant_index))?;
        let payload_ty = mir_utils::field_ty(self.tcx, variant.fields.iter().next()?, args);
        let mut facts = enum_value.facts.clone();
        if matches!(payload_ty.kind(), TyKind::Adt(def, _) if type_ids::is_std_nonnull(def.did())) {
            facts.non_null = true;
        }
        Some(VmValue {
            z3_term: enum_value.z3_term.clone(),
            ty: payload_ty,
            provenance: enum_value.provenance.clone(),
            facts,
            source: ValueSource::None,
        })
    }

    /// Select a unique declared ownership pointer, or a unique pointer field.
    pub(crate) fn container_ptr_field(&self, ty: Ty<'tcx>) -> Option<Vec<usize>> {
        let mut paths = self.container_ptr_fields(ty).ok()?;
        let mut owned = paths
            .iter()
            .filter(|path| self.pointer_ownership_at_path(ty, path).is_some());
        if let Some(path) = owned.next() {
            return owned.next().is_none().then(|| path.clone());
        }
        (paths.len() == 1).then(|| paths.pop().unwrap())
    }

    /// A partial list can still provide positive evidence of dangling pointers.
    pub(crate) fn container_ptr_fields(
        &self,
        ty: Ty<'tcx>,
    ) -> Result<Vec<Vec<usize>>, Vec<Vec<usize>>> {
        let mut paths = Vec::new();
        let complete = self.visit_aggregate_fields(ty, |field, path| {
            let pointer = !path.is_empty()
                && (matches!(field.kind(), TyKind::RawPtr(..))
                    || self.transparent_wrapped_ptr_pointee(field).is_some());
            if pointer {
                paths.push(path.to_vec());
                return Some(FieldVisit::Match);
            }
            Some(FieldVisit::Descend)
        });
        if complete.is_some() {
            Ok(paths)
        } else {
            Err(paths)
        }
    }

    /// Moves and drops require a complete list to model all ownership changes.
    pub(super) fn pointer_fields_for_effect(&mut self, ty: Ty<'tcx>) -> Vec<Vec<usize>> {
        self.container_ptr_fields(ty).unwrap_or_else(|partial| {
            self.record_unsupported_effect("incomplete aggregate pointer search");
            partial
        })
    }

    /// Find the nested owner declared by `Owning`, or a shared Rc/Arc owner.
    pub(crate) fn pointer_ownership_at_path(
        &self,
        ty: Ty<'tcx>,
        path: &[usize],
    ) -> Option<(Ty<'tcx>, bool)> {
        // Resolve each prefix once, then search from the innermost owner.
        let mut parents = Vec::with_capacity(path.len());
        let mut parent = ty;
        for &index in path {
            parents.push(parent);
            if parents.len() < path.len() {
                parent = mir_utils::projected_field_ty(self.tcx, parent, &[index])?;
            }
        }
        for (prefix_len, owner_ty) in parents.into_iter().enumerate().rev() {
            let field = &path[prefix_len..];
            if has_owner_ptr_invariant(self.tcx, owner_ty, field, PropertyKind::Owning) {
                return Some((owner_ty, true));
            }
            if matches!(owner_ty.kind(), TyKind::Adt(adt, _) if type_ids::is_std_rc(adt.did()) || type_ids::is_std_arc(adt.did()))
                && has_owner_ptr_invariant(self.tcx, owner_ty, field, PropertyKind::Allocated)
            {
                return Some((owner_ty, false));
            }
        }
        None
    }

    /// Return the allocation referenced by a container's unique pointer field.
    pub(crate) fn container_data_alloc(&self, header: AllocId, ty: Ty<'tcx>) -> Option<AllocId> {
        let mut view_ty = ty;
        while let TyKind::Ref(_, inner, _) | TyKind::RawPtr(inner, _) = view_ty.kind_ref() {
            view_ty = *inner;
        }
        let path = self.container_ptr_field(view_ty)?;
        self.load_value(header, view_ty, &path)?
            .provenance_alloc_id()
    }

    /// Return `None` for byte alignment, which adds no alignment guarantee.
    pub(crate) fn non_trivial_align(align: Int) -> Option<Int> {
        (align.simplify().as_u64() != Some(1)).then_some(align)
    }

    /// The provenance allocation's alignment, when it is non-trivial (≠ 1).
    pub(crate) fn alloc_align_of(&self, val: &VmValue<'tcx>) -> Option<Int> {
        val.provenance
            .as_ref()
            .map(|p| self.alloc(p.alloc_id).align.clone())
            .and_then(Self::non_trivial_align)
    }

    /// Preserve base alignment only when the byte offset is its multiple.
    fn compute_pointer_add_align(
        &self,
        base: &VmValue<'tcx>,
        offset: &VmValue<'tcx>,
        stride: &Int,
    ) -> Option<Int> {
        let base_align = base.facts.align_n.as_ref()?;
        if stride.simplify().as_u64() == Some(0) || offset.z3_term.simplify().as_u64() == Some(0) {
            return Some(base_align.clone());
        }
        if let (Some(n), Some(stride_bytes)) =
            (base_align.simplify().as_u64(), stride.simplify().as_u64())
        {
            if n == 0 {
                return None;
            }
            if stride_bytes.is_multiple_of(n)
                || offset
                    .facts
                    .align_n
                    .as_ref()
                    .and_then(|align| align.simplify().as_u64())
                    .and_then(|align| align.checked_mul(stride_bytes))
                    .is_some_and(|multiple| multiple.is_multiple_of(n))
            {
                return Some(base_align.clone());
            }
            return None;
        }
        let stride_divisible = stride.rem(base_align).eq(&self.int(0));
        if self
            .path_state
            .constraints
            .assertions
            .contains(&stride_divisible)
            || self.path_implies(&stride_divisible)
        {
            return Some(base_align.clone());
        }
        let offset_align = offset.facts.align_n.as_ref()?;
        let combined = Int::mul(&[offset_align, stride]);
        let divisible = combined.rem(base_align).eq(&self.int(0));
        (self.path_state.constraints.assertions.contains(&divisible)
            || self.path_implies(&divisible))
        .then(|| base_align.clone())
    }

    /// The byte stride for a pointer add/sub: the fixed `stride`, or the pointee's
    /// symbolic size when the stride is element-sized (a generic `T`).
    pub(crate) fn pointer_stride_term(
        &mut self,
        dest: Local,
        base: &VmValue<'tcx>,
        stride: Option<u64>,
    ) -> Int {
        match stride {
            Some(s) => self.int(s),
            None => {
                let dest_ty = self.frame_body().local_decls[dest].ty;
                let dest_pointee = mir_utils::pointee_ty(dest_ty).unwrap_or(dest_ty);
                let base_pointee = mir_utils::pointee_ty(base.ty).unwrap_or(base.ty);
                // A generic callee can name the caller's element type with a
                // distinct Ty::Param. Pointer arithmetic uses the incoming
                // pointer's element size when the callee parameter stands
                // for a generic element or a reference with unknown layout.
                let generic_pointer = matches!(
                    (base_pointee.kind(), dest_pointee.kind()),
                    (TyKind::Param(_) | TyKind::Ref(..), TyKind::Param(_))
                );
                let pointee = match base_pointee.kind_ref() {
                    TyKind::Array(element, _) | TyKind::Slice(element) => *element,
                    TyKind::Str => return self.int(1),
                    _ if generic_pointer => base_pointee,
                    _ => dest_pointee,
                };
                self.size_sym(pointee)
            }
        }
    }

    // Provenance alone does not rule out a wrapped address of zero.
    pub(crate) fn known_non_null(&self, value: &VmValue<'tcx>) -> bool {
        value.facts.non_null
            || value.provenance.as_ref().is_some_and(|prov| {
                prov.offset.as_u64() == Some(0) && !self.alloc(prov.alloc_id).is_raw_storage()
            })
    }

    pub(crate) fn apply_wrapping_offset(
        &mut self,
        dest: Local,
        base: &VmValue<'tcx>,
        offset: &VmValue<'tcx>,
    ) {
        let stride = mir_utils::pointee_ty(base.ty).and_then(|ty| self.known_size_of_ty(ty));
        self.pointer_offset(dest, base, offset, stride, true);
    }

    /// In-bounds pointer arithmetic with an element or byte stride.
    pub(crate) fn apply_pointer_add(
        &mut self,
        dest: Local,
        base: &VmValue<'tcx>,
        offset: &VmValue<'tcx>,
        stride: Option<u64>,
    ) {
        self.pointer_offset(dest, base, offset, stride, false);
    }

    fn pointer_offset(
        &mut self,
        dest: Local,
        base: &VmValue<'tcx>,
        offset: &VmValue<'tcx>,
        stride: Option<u64>,
        wrapping: bool,
    ) {
        // `sub` lowers `intrinsics::unchecked_sub(0, n)` to a unary negation `-n`
        // (`eval_binary_op` folds `0 - x` to `-x`).  Recover the positive count
        // and model the result as `base - count*stride` (a negated product) so a
        // later `+ count*stride` in `Allocated`'s byte-coverage query cancels
        // linearly, instead of `base + (-count)*stride` whose `(-count)*stride`
        // product Z3's nonlinear solver cannot factor out.
        let (offset_term, subtract) = if offset.z3_term.decl().kind() == z3::DeclKind::Uminus
            && let Some(positive) = offset.z3_term.nth_child(0).and_then(|c| c.as_int())
        {
            (positive, true)
        } else {
            (offset.z3_term.clone(), false)
        };
        let stride_term = self.pointer_stride_term(dest, base, stride);
        let combine = |l: &Int, r: &Int| {
            if subtract {
                Int::sub(&[l, r])
            } else {
                Int::add(&[l, r])
            }
        };
        let (new_term, adjusted_offset) = if stride == Some(1) {
            (combine(&base.z3_term, &offset_term), offset_term.clone())
        } else if subtract {
            let bytes = safety_tags::formula::byte_len(self, &offset_term, &stride_term);
            (combine(&base.z3_term, &bytes), bytes)
        } else {
            safety_tags::formula::element_address(self, &base.z3_term, &offset_term, &stride_term)
        };
        // A wrapping offset keeps the allocation identity but can leave
        // its range. Keep the displacement consistent with the machine address.
        // A displacement proved inside the allocation (including one past)
        // cannot wrap. Keep its element index for subsequent bounds checks.
        let wraps = wrapping
            && adjusted_offset.simplify().as_u64() != Some(0)
            && !base.provenance.as_ref().is_some_and(|prov| {
                let alloc = self.alloc(prov.alloc_id);
                let end = combine(&prov.offset, &adjusted_offset);
                !alloc.is_raw_storage()
                    && alloc
                        .known_extent()
                        .is_some_and(|size| self.path_implies(&(end.ge(0) & end.le(size))))
            });
        let new_term = if wraps {
            let address = self
                .integer_layout(self.tcx.types.usize)
                .expect("supported pointer width");
            // Preserve the input address domain through modular arithmetic,
            // including a later offset that returns to the original pointer.
            self.push_path_constraint(address.in_range(&base.z3_term));
            if self.known_non_null(base) {
                self.push_path_constraint(base.z3_term.ne(0));
            }
            address.wrap(&new_term).simplify()
        } else {
            new_term
        };
        let element_offset = if wraps || stride == Some(1) {
            None
        } else {
            match base.provenance.as_ref().and_then(|p| match &p.offset_kind {
                Some(OffsetKind::Element { index, stride })
                    if stride.simplify() == stride_term.simplify() =>
                {
                    Some(index.clone())
                }
                _ => None,
            }) {
                Some(e) => Some(combine(&e, &offset_term)),
                None if base
                    .provenance
                    .as_ref()
                    .is_some_and(|p| p.offset.as_u64() == Some(0)) =>
                {
                    Some(if subtract {
                        -offset_term.clone()
                    } else {
                        offset_term.clone()
                    })
                }
                None => None,
            }
        };
        let offset_kind = if let Some(e) = element_offset {
            Some(OffsetKind::Element {
                index: e,
                stride: stride_term.clone(),
            })
        } else {
            Some(OffsetKind::Byte)
        };
        let adjusted_provenance = base.provenance.as_ref().map(|prov| Provenance {
            alloc_id: prov.alloc_id,
            offset: if wraps {
                (&new_term - &self.alloc(prov.alloc_id).base).simplify()
            } else {
                combine(&prov.offset, &adjusted_offset)
            },
            offset_kind,
        });
        let align_n = self.compute_pointer_add_align(base, offset, &stride_term);
        let val = VmValue {
            z3_term: new_term,
            ty: self.frame_body().local_decls[dest].ty,
            provenance: adjusted_provenance,
            facts: ValueFacts {
                non_null: !wraps && self.known_non_null(base),
                read_only: base.facts.read_only,
                interior_mutability_scopes: base.facts.interior_mutability_scopes.clone(),
                dangling: base.facts.dangling,
                received: false,
                index_bounds: None,
                align_n,
                init: base.facts.init,
                into_raw_id: base.facts.into_raw_id,
                read_by: None,
            },
            source: match base.source {
                ValueSource::ExternalStatic(def_id) => ValueSource::ExternalStatic(def_id),
                _ => ValueSource::None,
            },
        };
        self.set_local(dest, val);
    }
}
