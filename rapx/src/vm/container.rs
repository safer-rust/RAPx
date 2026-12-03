//! Container layout, length, and backing-allocation queries.

use rustc_abi::VariantIdx;
use rustc_middle::{
    mir::Local,
    ty::{Ty, TyKind},
};
use z3::ast::{Ast, Int};

use crate::contract::{PropertyKind, type_invariants::has_owner_ptr_invariant};
use crate::def_ids::type_ids;
use crate::limit::MAX_FIELD_DEPTH;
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

    /// Resolve range length or slice length from metadata and backing storage.
    pub(crate) fn len_from_value(&self, val: &VmValue<'z3, 'tcx>) -> Option<Int<'z3>> {
        if let ValueSource::SliceLen(len) = &val.source {
            return Some(len.clone());
        }
        if let Some(len) = self.try_index_range_len(val) {
            return Some(len);
        }
        let mut ty = val.ty;
        while let TyKind::Ref(_, inner, _) | TyKind::RawPtr(inner, _) = ty.kind() {
            ty = *inner;
        }
        if matches!(ty.kind(), TyKind::Slice(..) | TyKind::Str | TyKind::Array(..)) {
            self.slice_len_of_alloc(val.provenance_alloc_id()?)
        } else {
            None
        }
    }

    /// Return the pointee of a direct raw-pointer field in a transparent struct.
    pub(crate) fn transparent_struct_ptr_pointee(&self, ty: Ty<'tcx>) -> Option<Ty<'tcx>> {
        let TyKind::Adt(adt, args) = ty.kind() else { return None };
        if adt.is_enum() || !adt.repr().transparent() {
            return None;
        }
        adt.non_enum_variant().fields.iter().find_map(|field| {
            let field_ty = mir_utils::field_ty(self.tcx, field, *args);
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
        let mut candidates = adt.variants().iter_enumerated().filter_map(|(index, variant)| {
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
        self.transparent_struct_ptr_pointee(ty)
            .or_else(|| self.transparent_enum_ptr_pointee(ty).map(|(_, pointee)| pointee))
    }

    /// Recover a transparent pointer payload when its field was not stored.
    pub(crate) fn transparent_enum_payload_value(
        &self,
        enum_value: &VmValue<'z3, 'tcx>,
        variant_index: usize,
    ) -> Option<VmValue<'z3, 'tcx>> {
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
        Some(VmValue {
            z3_term: enum_value.z3_term.clone(),
            ty: payload_ty,
            provenance: enum_value.provenance.clone(),
            facts: enum_value.facts.clone(),
            source: enum_value.source.field_offset_only(),
        })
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
        if depth >= MAX_FIELD_DEPTH { return; }
        let TyKind::Adt(adt, substs) = ty.kind() else { return };
        if adt.is_enum() { return; }
        for (idx, field_def) in adt.non_enum_variant().fields.iter().enumerate() {
            let field_ty = mir_utils::field_ty(self.tcx, field_def, substs);
            let mut path = prefix.clone();
            path.push(idx);
            let holds_pointer = matches!(field_ty.kind(), TyKind::RawPtr(..))
                || self.transparent_wrapped_ptr_pointee(field_ty).is_some();
            if holds_pointer {
                paths.push(path);
                continue;
            }
            self.collect_container_ptr_fields(field_ty, path, depth + 1, paths);
        }
    }

    /// Return the allocation referenced by a container's unique pointer field.
    pub(crate) fn container_data_alloc(
        &self,
        header: AllocId,
        ty: Ty<'tcx>,
    ) -> Option<AllocId> {
        let mut view_ty = ty;
        while let TyKind::Ref(_, inner, _) | TyKind::RawPtr(inner, _) = view_ty.kind() {
            view_ty = *inner;
        }
        let path = self.container_ptr_field(view_ty)?;
        self.load_value(header, view_ty, &path)?.provenance_alloc_id()
    }
}
