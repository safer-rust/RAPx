//! Concrete target layouts and their symbolic constraints.
use super::{VmExecutor, state::AllocId};
#[cfg(not(rapx_ty_kind_ref))]
use crate::compat::TyKindRef as _;
use crate::util::mir_utils;
use rustc_middle::ty::{AdtDef, Ty, TyKind};
use z3::ast::{Ast, Bool, Int};

/// Peel a slice type `[T]` to its element `T` (other types unchanged).
fn peel_slice_elem<'tcx>(tcx: rustc_middle::ty::TyCtxt<'tcx>, ty: Ty<'tcx>) -> Ty<'tcx> {
    match ty.kind_ref() {
        TyKind::Str => tcx.types.u8,
        TyKind::Slice(elem) => *elem,
        _ => ty,
    }
}

/// Look up a field in declaration order, after the caller identifies the type.
/// An enum requires a specific variant and cannot use this lookup.
pub(super) fn field_index(adt: &AdtDef<'_>, name: &str) -> Option<usize> {
    if adt.is_enum() {
        return None;
    }
    adt.non_enum_variant()
        .fields
        .iter()
        .position(|field| field.name.as_str() == name)
}

impl<'tcx> VmExecutor<'tcx> {
    /// Resolve a named or numbered field path against a materialized header view.
    pub(super) fn named_field_path(
        &self,
        mut ty: Ty<'tcx>,
        fields: &[impl AsRef<str>],
    ) -> Option<Vec<usize>> {
        let mut path = Vec::with_capacity(fields.len());
        for field in fields {
            let field = field.as_ref();
            let TyKind::Adt(adt, args) = ty.kind() else {
                return None;
            };
            if adt.is_enum() {
                return None;
            }
            let index = field
                .parse::<usize>()
                .ok()
                .or_else(|| field_index(&adt, field))?;
            let field_def = adt.non_enum_variant().fields.iter().nth(index)?;
            path.push(index);
            ty = mir_utils::field_ty(self.tcx, field_def, args);
        }
        Some(path)
    }

    /// Map between memory order and byte significance. This mapping is its own inverse.
    pub(super) fn byte_index(&self, size: u64, offset: u64) -> u64 {
        match self.tcx.data_layout.endian {
            rustc_abi::Endian::Little => offset,
            rustc_abi::Endian::Big => size - 1 - offset,
        }
    }

    /// A missing layout cannot establish that a field starts at byte zero.
    pub(super) fn field_offset_in_bytes(&self, ty: Ty<'tcx>, index: usize) -> Option<u64> {
        if let TyKind::Adt(def, _) = ty.kind_ref() {
            if def.is_enum() || index >= def.non_enum_variant().fields.len() {
                return None;
            }
            if def.is_union() {
                return Some(0);
            }
        }
        let layout = mir_utils::layout_of_ty(self.tcx, self.current_def_id(), ty)?;
        (index < layout.fields.count()).then(|| layout.fields.offset(index).bytes())
    }

    pub(super) fn field_offset_term(&self, ty: Ty<'tcx>, index: usize) -> Option<Int> {
        let offsets = &self.path_state.constraints.term_caches.field_offsets;
        offsets
            .get(&(ty, index))
            .cloned()
            .or_else(|| self.field_offset_in_bytes(ty, index).map(|n| self.int(n)))
    }

    /// Taking a field address does not require a concrete byte layout.
    /// Cache only bounds guaranteed by the layout, independent of field order.
    pub(super) fn ensure_field_offset(&mut self, ty: Ty<'tcx>, index: usize, field: Ty<'tcx>) {
        let key = (ty, index);
        if !matches!(ty.kind_ref(), TyKind::Adt(def, _) if def.is_struct())
            && !matches!(ty.kind_ref(), TyKind::Tuple(_))
        {
            return;
        }
        if self.field_offset_term(ty, index).is_some()
            || !ty.is_sized(
                self.tcx,
                crate::compat::typing_env_post_analysis(self.tcx, self.current_def_id()),
            )
        {
            return;
        }
        let offset = Int::fresh_const("field_offset");
        let size = self.size_sym(ty);
        let width = self.size_sym(field);
        self.push_path_constraint(offset.ge(0));
        self.push_path_constraint((&offset + width).le(size));
        self.path_state
            .constraints
            .term_caches
            .field_offsets
            .insert(key, offset);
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

    pub(crate) fn known_align_of_ty(&self, ty: Ty<'tcx>) -> Option<u64> {
        mir_utils::layout_of_ty(self.tcx, self.path_state.current_frame.current_def_id, ty)
            .map(|l| mir_utils::layout_align_bytes(&l))
    }

    /// Get the element size (in bytes) for a pointer type, peeling
    /// through `*const T`, `*mut T`, `&T`, and `&[T]` to find `size_of(T)`.
    pub(crate) fn pointee_elem_size(&self, ty: Ty<'tcx>) -> Option<u64> {
        let inner = match ty.kind_ref() {
            TyKind::RawPtr(inner_ty, _) | TyKind::Ref(_, inner_ty, _) => *inner_ty,
            _ => ty,
        };
        match inner.kind_ref() {
            TyKind::Slice(elem) => self.known_size_of_ty(*elem),
            _ => self.known_size_of_ty(inner),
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
        if let Some(size) = self.known_size_of_ty(ty) {
            return self.int(size);
        }
        if let Some(field_ty) = self.transparent_field_ty(ty) {
            return self.size_sym(field_ty);
        }
        if let Some(s) = self.cached_size(ty) {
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
        // Struct fields occupy disjoint storage. Union fields overlap.
        if let TyKind::Adt(def, args) = ty.kind_ref()
            && !def.is_enum()
        {
            let mut sum = self.int(0);
            for field in &def.non_enum_variant().fields {
                let field_size = self.size_sym(mir_utils::field_ty(self.tcx, field, args));
                if def.is_union() {
                    self.push_path_constraint(s.ge(&field_size));
                } else {
                    sum += field_size;
                }
            }
            if def.is_struct() {
                self.push_path_constraint(s.ge(&sum));
            }
        }
        s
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

    /// Preserve zero sizes. Without a cached layout, a read-only query
    /// cannot assume a particular byte size.
    pub(crate) fn size_sym_read(&self, ty: Ty<'tcx>) -> Int {
        let ty = peel_slice_elem(self.tcx, ty);
        if let TyKind::Array(elem, count) = ty.kind_ref() {
            let count = self.const_len_term(count);
            let elem_size = self.size_sym_read(*elem);
            return Int::mul(&[&count, &elem_size]);
        }
        if let Some(size) = self.known_size_of_ty(ty) {
            return self.int(size);
        }
        if let Some(field_ty) = self.transparent_field_ty(ty) {
            return self.size_sym_read(field_ty);
        }
        self.cached_size(ty)
            .cloned()
            .unwrap_or_else(|| Int::fresh_const("unknown_size"))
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

    /// The field whose layout a generic `repr(transparent)` type has, such as
    /// `T` in `ManuallyDrop<T>`: its only field that is not a known ZST.
    pub(super) fn transparent_field_ty(&self, ty: Ty<'tcx>) -> Option<Ty<'tcx>> {
        self.transparent_field(ty).map(|(_, ty)| ty)
    }

    pub(super) fn transparent_field(&self, ty: Ty<'tcx>) -> Option<(usize, Ty<'tcx>)> {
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
            .enumerate()
            .map(|(index, field)| (index, mir_utils::field_ty(self.tcx, field, args)))
            .filter(|(_, field_ty)| self.known_size_of_ty(*field_ty) != Some(0));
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
    /// constrained by each field's effective alignment after packing.
    pub(crate) fn align_sym(&mut self, ty: Ty<'tcx>) -> Int {
        let ty = peel_slice_elem(self.tcx, ty);
        if let TyKind::Array(elem, _) = ty.kind_ref() {
            return self.align_sym(*elem);
        }
        if let Some(align) = self.known_align_of_ty(ty) {
            return self.int(align);
        }
        if let Some(field_ty) = self.transparent_field_ty(ty) {
            return self.align_sym(field_ty);
        }
        if let Some(a) = self.cached_align(ty) {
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
        if let TyKind::Adt(def, args) = ty.kind_ref()
            && !def.is_enum()
        {
            let pack = def.repr().pack.map(|p| self.int(p.bytes()));
            if let Some(cap) = &pack {
                self.push_path_constraint(a.le(cap));
            }
            for field in &def.non_enum_variant().fields {
                let natural = self.align_sym(mir_utils::field_ty(self.tcx, field, args));
                // repr(packed(N)) caps the alignment of each field at N.
                let effective = match &pack {
                    Some(cap) => natural.gt(cap).ite(cap, &natural),
                    None => natural,
                };
                self.push_path_constraint(a.rem(&effective).eq(0));
                self.push_path_constraint(a.ge(&effective));
            }
        }
        let size = self.size_sym(ty);
        self.push_path_constraint(size.rem(&a).eq(&self.int(0)));
        a
    }

    pub(crate) fn align_sym_read(&self, ty: Ty<'tcx>) -> Int {
        let ty = peel_slice_elem(self.tcx, ty);
        if let TyKind::Array(elem, _) = ty.kind_ref() {
            return self.align_sym_read(*elem);
        }
        if let Some(align) = self.known_align_of_ty(ty) {
            return self.int(align);
        }
        if let Some(field_ty) = self.transparent_field_ty(ty) {
            return self.align_sym_read(field_ty);
        }
        self.cached_align(ty)
            .cloned()
            .unwrap_or_else(|| Int::fresh_const("unknown_align"))
    }
}
