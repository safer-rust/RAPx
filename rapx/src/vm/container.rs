//! Container layout, length, and backing-allocation queries.

use rustc_middle::{
    mir::Local,
    ty::{Ty, TyKind},
};
use z3::ast::{Ast, Int};

use crate::contract::{PropertyKind, type_invariants::has_owner_ptr_invariant};
use crate::def_ids::type_ids;
use crate::compat::GenericArgsRef;
use crate::util::mir_utils;

use super::state::{AllocId, Provenance, ValueSource, VmExecutor, VmValue};

impl<'z3, 'tcx> VmExecutor<'z3, 'tcx> {
    /// Give a returned slice reference its own bounds while sharing its parent's storage.
    pub(crate) fn materialize_slice_ref_return(&mut self, dest: Local) {
        // Read the returned slice, its length, and its parent allocation.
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
        let parent_offset = parent.offset.simplify().as_u64();
        let elem_ty = match slice_ty.kind() {
            TyKind::Slice(elem) => *elem,
            TyKind::Alias(..) => match self.alloc(parent_id).element_ty.as_ty() {
                Some(elem) => elem,
                None => return,
            },
            _ => return,
        };

        // Create a view of the parent storage with the returned slice's extent.
        let align = self.align_sym(elem_ty);
        let size = self.size_sym(elem_ty);
        let (view_id, _) =
            self.allocate_slice(slice_len.clone(), size, align.clone(), Some(elem_ty));
        let view = self.alloc_mut(view_id);
        view.base = result.z3_term.clone();
        view.parent = Some(parent_id);

        // Carry the parent's initialization and byte facts into the view.
        // A live parent may still contain uninitialized elements.
        let initialized = !self.alloc(parent_id).dead && self.content(parent_id).facts.initialized;
        self.content_mut(view_id).facts.initialized = initialized;
        if let Some(offset) = parent_offset {
            self.copy_byte_tracking(parent_id, offset as usize, view_id);
        }

        // Bind the returned reference to the view.
        result.provenance = Some(Provenance {
            alloc_id: view_id,
            offset: Int::from_u64(self.z3_ctx, 0),
            offset_kind: None,
        });
        result.facts.non_null = true;
        result.facts.in_bounds = true;
        result.facts.align_n = Some(align);
        self.set_local(dest, result);
    }

    /// Return a recorded slice length or an array type's declared length.
    pub(crate) fn slice_len_of_alloc(&self, alloc_id: AllocId) -> Option<Int<'z3>> {
        let alloc = self.alloc(alloc_id);
        if let Some(len) = alloc.slice_len() {
            return Some(len.clone());
        }
        let elem_ty = alloc.element_ty.as_ty()?;
        let TyKind::Array(_, count) = elem_ty.kind() else { return None };
        Some(self.const_len_term(count))
    }

    /// Return slice length from value metadata or its provenance allocation.
    pub(crate) fn slice_len_from_value(&self, val: &VmValue<'z3, 'tcx>) -> Option<Int<'z3>> {
        if let ValueSource::SliceLen(len) = &val.source {
            return Some(len.clone());
        }
        self.slice_len_of_alloc(val.provenance_alloc_id()?)
    }

    /// Resolve `core::ops::IndexRange::len()` as `end - start`.
    pub(crate) fn try_index_range_len(&self, val: &VmValue<'z3, 'tcx>) -> Option<Int<'z3>> {
        let TyKind::Adt(adt_def, _) = val.ty.kind() else { return None };
        if !type_ids::is_index_range(adt_def.did()) {
            return None;
        }
        let alloc_id = val.provenance_alloc_id()?;
        let field_index = |name| adt_def.non_enum_variant().fields.iter().position(|field| field.name.as_str() == name);
        let values = &self.content(alloc_id).values;
        let start = values.get(&(val.ty, vec![field_index("start")?]))?.z3_term.clone();
        let end = values.get(&(val.ty, vec![field_index("end")?]))?.z3_term.clone();
        Some(Int::sub(self.z3_ctx, &[&end, &start]))
    }

    /// Resolve length from known container semantics or slice metadata.
    pub(crate) fn len_from_value(&self, val: &VmValue<'z3, 'tcx>) -> Option<Int<'z3>> {
        if let Some(len) = self.try_index_range_len(val) {
            return Some(len);
        }
        let mut ty = val.ty;
        while let TyKind::Ref(_, inner, _) | TyKind::RawPtr(inner, _) = ty.kind() {
            ty = *inner;
        }
        if let TyKind::Adt(adt, _) = ty.kind()
            && (type_ids::is_std_vec(adt.did()) || type_ids::is_std_string(adt.did()))
        {
            if let Some(data_id) = val.provenance_alloc_id().and_then(|id| self.container_data_alloc(id, val.ty)) {
                return self.slice_len_of_alloc(data_id);
            }
            return self.slice_len_from_value(val);
        }
        if matches!(ty.kind(), TyKind::Slice(..) | TyKind::Str | TyKind::Array(..)) {
            self.slice_len_from_value(val)
        } else {
            None
        }
    }

    pub(crate) fn capacity_from_value(&self, val: &VmValue<'z3, 'tcx>) -> Option<Int<'z3>> {
        let mut ty = val.ty;
        while let TyKind::Ref(_, inner, _) | TyKind::RawPtr(inner, _) = ty.kind() {
            ty = *inner;
        }
        let TyKind::Adt(adt, args) = ty.kind() else {
            return None;
        };
        if !type_ids::is_std_vec(adt.did()) && !type_ids::is_std_string(adt.did()) {
            return None;
        }
        let root_id = val.provenance_alloc_id()?;
        let expected_elem = if type_ids::is_std_vec(adt.did()) {
            args.first().and_then(|arg| arg.as_type())?
        } else {
            self.tcx.types.u8
        };
        // A parameter Vec may point directly to its modeled slice allocation.
        let data_id = self.container_data_alloc(root_id, val.ty).or_else(|| {
            let root = self.alloc(root_id);
            (root.slice_len().is_some() && root.element_ty.as_ty() == Some(expected_elem)).then_some(root_id)
        })?;
        let alloc = self.alloc(data_id);
        let elem_ty = alloc.element_ty.as_ty()?;
        if self.size_of_ty(elem_ty) == 0 && !mir_utils::ty_has_type_param(elem_ty) {
            return Some(Int::from_u64(self.z3_ctx, usize::MAX as u64));
        }
        if alloc.has_unbounded_size() {
            return None;
        }
        Some(alloc.size.div(&self.size_sym_read(elem_ty)))
    }

    /// Resolve the type of a local plus its field-index path.
    pub(crate) fn field_type_at(&self, local: Local, field_path: &[usize]) -> Option<Ty<'tcx>> {
        mir_utils::projected_field_ty(self.tcx, self.body().local_decls[local].ty, field_path)
    }

    /// Extract the pointee of a transparent raw-pointer wrapper or its `Option`.
    ///
    /// Detected structurally (via `#[repr(transparent)]` + a raw-pointer field)
    /// rather than by name, so re-implemented std types in the challenge
    /// suites are modelled identically to their std counterparts.
    pub(crate) fn find_nn_pointee(&self, ty: Ty<'tcx>) -> Option<Ty<'tcx>> {
        match ty.kind() {
            TyKind::Adt(adt_def, substs) => {
                if let Some(pointee) = self.transparent_ptr_pointee(adt_def, *substs) {
                    return Some(pointee);
                }
                if self
                    .tcx
                    .is_diagnostic_item(rustc_span::sym::Option, adt_def.did())
                    && let Some(inner) = substs.first().and_then(|s| s.as_type())
                        && let TyKind::Adt(ia, is_) = inner.kind() {
                            return self.transparent_ptr_pointee(ia, *is_);
                        }
                None
            }
            _ => None,
        }
    }

    /// Find the raw-pointer field of a transparent wrapper, ignoring ZST fields.
    fn transparent_ptr_pointee(
        &self,
        adt_def: &rustc_middle::ty::AdtDef,
        substs: GenericArgsRef<'tcx>,
    ) -> Option<Ty<'tcx>> {
        if !adt_def.repr().transparent() {
            return None;
        }
        adt_def.non_enum_variant().fields.iter().find_map(|field| {
            let field_ty = mir_utils::field_ty(self.tcx, field, substs);
            match field_ty.kind() {
                TyKind::RawPtr(pointee, _) => Some(*pointee),
                // Newer toolchains represent NonNull's pointer as a pattern type.
                TyKind::Pat(inner, _) => match inner.kind() {
                    TyKind::RawPtr(pointee, _) => Some(*pointee),
                    _ => None,
                },
                _ => None,
            }
        })
    }

    /// Whether `ty` is a `#[repr(transparent)]` newtype (a single non-zero-sized
    /// field whose value *is* that field, e.g. `MaybeUninit<T>`, `ManuallyDrop<T>`,
    /// `Wrapping<T>`, `NonNull<T>`).  Construction and field reads are modelled
    /// transparently: the wrapper value is the field value itself.
    pub(crate) fn is_transparent_newtype(&self, ty: Ty<'tcx>) -> bool {
        match ty.kind() {
            rustc_middle::ty::TyKind::Adt(adt_def, _) => adt_def.repr().transparent(),
            _ => false,
        }
    }

    /// Select a unique declared ownership pointer, or a unique pointer field.
    pub(crate) fn container_ptr_field(&self, ty: Ty<'tcx>) -> Option<Vec<usize>> {
        let mut paths = self.container_ptr_fields(ty);
        let mut owned = paths.iter().filter(|path| self.pointer_ownership_at_path(ty, path).is_some());
        if let Some(path) = owned.next() {
            return owned.next().is_none().then(|| path.clone());
        }
        (paths.len() == 1).then(|| paths.pop().unwrap())
    }

    /// Enumerate pointer fields so callers can choose by ownership or provenance.
    pub(crate) fn container_ptr_fields(&self, ty: Ty<'tcx>) -> Vec<Vec<usize>> {
        let mut paths = Vec::new();
        self.collect_container_ptr_fields(ty, Vec::new(), 0, &mut paths);
        paths
    }

    /// Find the nested owner declared by `Owning`, or a shared Rc/Arc owner.
    pub(crate) fn pointer_ownership_at_path(&self, ty: Ty<'tcx>, path: &[usize]) -> Option<(Ty<'tcx>, bool)> {
        for prefix_len in (0..path.len()).rev() {
            let owner_ty = mir_utils::projected_field_ty(self.tcx, ty, &path[..prefix_len])?;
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

    fn collect_container_ptr_fields(&self, ty: Ty<'tcx>, prefix: Vec<usize>, depth: usize, paths: &mut Vec<Vec<usize>>) {
        if depth > 4 { return; }
        let TyKind::Adt(adt, substs) = ty.kind() else { return };
        if adt.is_enum() { return; }
        for (idx, field_def) in adt.non_enum_variant().fields.iter().enumerate() {
            let field_ty = mir_utils::field_ty(self.tcx, field_def, substs);
            let mut path = prefix.clone();
            path.push(idx);
            if matches!(field_ty.kind(), TyKind::RawPtr(..)) || self.find_nn_pointee(field_ty).is_some() {
                paths.push(path);
            } else {
                self.collect_container_ptr_fields(field_ty, path, depth + 1, paths);
            }
        }
    }

    pub(crate) fn container_data_alloc(
        &self,
        header: AllocId,
        ty: Ty<'tcx>,
    ) -> Option<AllocId> {
        let mut view_ty = ty;
        while let TyKind::Ref(_, inner, _) | TyKind::RawPtr(inner, _) = view_ty.kind() {
            view_ty = *inner;
        }
        if !matches!(view_ty.kind(), TyKind::Adt(..)) {
            return None;
        }
        let path = self.container_ptr_field(view_ty)?;
        self.load_value(header, view_ty, &path)?.provenance_alloc_id()
    }

    /// The data allocation behind a container header or a slice view's header.
    /// Tries the type-driven pointer field first, then scans materialized fields
    /// for a slice view whose header `AllocId` no longer carries a type key.
    pub(crate) fn data_alloc_of(&self, header: AllocId, ty: Ty<'tcx>) -> Option<AllocId> {
        let mut data_ty = ty;
        while let TyKind::Ref(_, inner, _) | TyKind::RawPtr(inner, _) = data_ty.kind() {
            data_ty = *inner;
        }
        let element_ty = match data_ty.kind() {
            TyKind::Slice(element) | TyKind::Array(element, _) => Some(*element),
            _ => None,
        };
        if element_ty.is_some_and(|element| self.alloc(header).element_ty.as_ty() == Some(element)) {
            return None;
        }
        self.container_data_alloc(header, ty).or_else(|| {
            // The header → data fallback is only for local slice views.
            // External parameter headers retain their own contract range facts.
            if self.alloc(header).is_raw_storage() {
                None
            } else {
                self.header_data_alloc(header)
            }
        })
    }

    /// Scan a header allocation's materialized fields for a provenance-bearing
    /// pointer. This is the header → data
    /// fallback for slice views (whose provenance names the container header,
    /// not the data), replacing the old `slice_data` edge.
    ///
    /// Returns the provenance only when exactly one field has it. Multiple
    /// pointer fields are ambiguous, so return `None` rather than guess.
    fn header_data_alloc(&self, header: AllocId) -> Option<AllocId> {
        let mut result = None;
        for ((_, p), v) in self.path_state.mem_units[header.0].content.values.iter() {
            if p.is_empty() {
                continue;
            }
            let Some(prov) = v.provenance_alloc_id() else {
                continue;
            };
            if result.is_some() {
                return None;
            }
            result = Some(prov);
        }
        result
    }
}
