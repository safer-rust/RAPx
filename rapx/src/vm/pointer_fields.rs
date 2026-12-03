//! Pointer-bearing ADT fields, wrappers, and their backing allocations.

use rustc_abi::VariantIdx;
use rustc_middle::ty::{Ty, TyKind};

use crate::contract::{PropertyKind, type_invariants::has_owner_ptr_invariant};
use crate::def_ids::type_ids;
use crate::limit::MAX_FIELD_DEPTH;
use crate::util::mir_utils;

use super::state::{AllocId, VmExecutor, VmValue};

impl<'z3, 'tcx> VmExecutor<'z3, 'tcx> {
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
