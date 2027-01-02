//! Whether initialized storage holds valid values of a type that views it.
//!
//! Initialized storage holds values of its own type. Another type can accept
//! fewer bytes: the byte 2 is a `u8` but not a `bool`, and padding is not a `u8`.
use super::*;

impl<'tcx> VmExecutor<'tcx> {
    /// Whether the initialized storage from `pointer` on holds `count` valid
    /// values of `ty`, `None` if a generic type leaves this open. Storage of an
    /// unknown type has nothing to compare.
    pub(crate) fn holds_valid(
        &self,
        pointer: &VmValue<'tcx>,
        ty: Ty<'tcx>,
        count: &Int,
    ) -> Option<bool> {
        let Some(prov) = &pointer.provenance else {
            return Some(true);
        };
        let Some(storage) = self.stored_element_ty(prov.alloc_id) else {
            return Some(true);
        };
        if self.accepts_view(storage, &prov.offset, ty, count)
            || self.licenses_view(prov.alloc_id, ty)
            || self.holds_stored_value(prov, storage, ty, count)
        {
            return Some(true);
        }
        let generic = [storage, ty].into_iter().any(mir_utils::ty_has_type_param);
        (!generic).then_some(false)
    }

    /// Whether all values that storage of type `storage` can hold are valid for
    /// `count` values of `ty` at `offset`.
    fn accepts_view(&self, storage: Ty<'tcx>, offset: &Int, ty: Ty<'tcx>, count: &Int) -> bool {
        if self.known_size_of_ty(ty) == Some(0) || is_maybe_uninit(ty) {
            return true;
        }
        let (storage, viewed) = (self.stored_ty(storage), self.stored_ty(ty));
        if storage == viewed || !self.restricts_bits(ty) && self.has_no_padding(storage) {
            return true;
        }
        match storage.kind_ref() {
            _ if matches!(viewed.kind_ref(), TyKind::Dynamic(..)) => true,
            // The active variant is not tracked here, so any payload may match.
            TyKind::Adt(def, _) if def.is_enum() => self.holds_type(storage, viewed),
            TyKind::Adt(..) | TyKind::Tuple(_) => {
                let (Some(size), Some(width)) = (
                    self.known_size_of_ty(storage).filter(|size| *size > 0),
                    self.known_size_of_ty(ty),
                ) else {
                    return self.holds_type(storage, viewed);
                };
                let bytes = count * self.int(width);
                self.field_around(storage, size, offset, &bytes)
                    .is_some_and(|(field, within)| self.accepts_view(field, &within, ty, count))
            }
            _ => false,
        }
    }

    fn has_no_padding(&self, ty: Ty<'tcx>) -> bool {
        ty.is_str()
            || self
                .fully_initialized_type_size(ty, MAX_FIELD_DEPTH)
                .is_some()
    }

    /// Whether the contract promises that the values in `id` are valid for `ty`.
    fn licenses_view(&self, id: AllocId, ty: Ty<'tcx>) -> bool {
        self.content(self.root_alloc(id))
            .facts
            .subslice_transmute_to
            .is_some_and(|licensed| self.stored_ty(licensed) == self.stored_ty(ty))
    }

    /// Whether a contract or a write left values of `ty` at `prov`, or the stored
    /// value is known and valid for `ty`.
    fn holds_stored_value(
        &self,
        prov: &Provenance,
        storage: Ty<'tcx>,
        ty: Ty<'tcx>,
        count: &Int,
    ) -> bool {
        if self.initialized_prefix_covers(prov, ty, count) {
            return true;
        }
        if count.simplify().as_u64() != Some(1) {
            return false;
        }
        let recorded = (prov.offset.clone(), ty);
        if self.content(prov.alloc_id).typed_facts.contains(&recorded) {
            return true;
        }
        let (root, offset) = self.storage_location(prov.alloc_id, &prov.offset);
        let at_base = offset.as_u64() == Some(0);
        if at_base && self.content(root).facts.written_pointee_ty == Some(ty) {
            return true;
        }
        let value = match self.initialized_byte(root, &offset) {
            Some(byte) if self.known_size_of_ty(ty) == Some(1) => {
                Some(VmValue::new(byte, self.tcx.types.u8))
            }
            _ if at_base && storage.is_primitive() => self.load_value(root, storage, &[]).cloned(),
            _ => None,
        };
        value.is_some_and(|value| {
            self.accepts_write(ty, &self.int(0), value.ty, Some(&value), count)
        })
    }
}

/// Whether `ty` is `MaybeUninit<T>` or a sequence of it.
fn is_maybe_uninit(mut ty: Ty<'_>) -> bool {
    while let Some(element) = ty.builtin_index() {
        ty = element;
    }
    matches!(ty.kind_ref(), TyKind::Adt(def, _) if type_ids::is_maybe_uninit_type(def.did()))
}
