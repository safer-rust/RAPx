//! Whether a write leaves valid values in the storage that it reaches.
//!
//! `Init` asks for valid values of the storage type, not only for written bytes.
//! A write through a pointer to that type always leaves one. A pointer cast to
//! another type can store other bytes, such as the byte 2 in a `bool`.
use super::*;

impl<'tcx> VmExecutor<'tcx> {
    /// Record a write of `count` values like `value` through `pointer` in every
    /// view of the storage that may no longer hold valid values after it.
    pub(crate) fn mark_invalid_write(
        &mut self,
        pointer: &VmValue<'tcx>,
        value: &VmValue<'tcx>,
        count: &Int,
    ) {
        let bytes = Int::mul(&[count, &self.size_sym(value.ty)]);
        for id in self.prepare_write_views(pointer, &bytes) {
            if !self.stays_valid(id, pointer, Some(value.ty), Some(value), count) {
                self.invalidate_written_range(id, pointer, &bytes);
            }
        }
    }

    /// Whether any initialized value written through `pointer` is valid there.
    pub(crate) fn keeps_valid(&self, pointer: &VmValue<'tcx>) -> bool {
        pointer
            .provenance_alloc_id()
            .is_none_or(|id| self.stays_valid(id, pointer, None, None, &self.int(1)))
    }

    /// Whether `id` still holds valid values after `count` writes from `pointer` on.
    pub(super) fn stays_valid(
        &self,
        id: AllocId,
        pointer: &VmValue<'tcx>,
        written: Option<Ty<'tcx>>,
        value: Option<&VmValue<'tcx>>,
        count: &Int,
    ) -> bool {
        let written = written.or_else(|| mir_utils::pointee_ty(pointer.ty));
        let Some((storage, written)) = self.stored_element_ty(id).zip(written) else {
            return true;
        };
        let offset = match &pointer.provenance {
            Some(prov) if prov.alloc_id == id => prov.offset.clone(),
            _ => &pointer.z3_term - &self.alloc(id).base,
        };
        self.accepts_write(storage, &offset, written, value, count)
    }

    /// The type of the elements in `id`. The buffer of a `Vec<T>` has the type
    /// `u8`, and only its initialized prefix names `T`.
    pub(super) fn stored_element_ty(&self, id: AllocId) -> Option<Ty<'tcx>> {
        let prefix = self.content(id).copied_prefix.as_ref().map(|(ty, _)| *ty);
        let element = self.alloc(id).element_ty.as_ty();
        match (element, prefix) {
            (Some(element), Some(prefix)) if element == self.tcx.types.u8 => Some(prefix),
            _ => element,
        }
    }

    /// Whether storage of type `storage` accepts `count` values of type `written`
    /// from `offset` on.
    pub(crate) fn accepts_write(
        &self,
        storage: Ty<'tcx>,
        offset: &Int,
        written: Ty<'tcx>,
        value: Option<&VmValue<'tcx>>,
        count: &Int,
    ) -> bool {
        // An inlined generic body can name its own type parameters, which cannot
        // be compared with the types of its caller.
        if mir_utils::ty_has_type_param(written)
            || self.known_size_of_ty(written) == Some(0)
            || !self.restricts_bits(storage)
        {
            return true;
        }
        let (storage, written) = (self.stored_ty(storage), self.stored_ty(written));
        if storage == written {
            return true;
        }
        match storage.kind_ref() {
            TyKind::Bool => value.is_some_and(|value| {
                value.ty.is_integral()
                    && self.path_implies(&Bool::and(&[
                        &value.z3_term.ge(&self.int(0)),
                        &value.z3_term.le(&self.int(1)),
                    ]))
            }),
            // The active variant is not tracked here, so any payload may match.
            TyKind::Adt(def, _) if def.is_enum() => self.holds_type(storage, written),
            TyKind::Adt(..) | TyKind::Tuple(_) => {
                let (Some(size), Some(width)) = (
                    self.known_size_of_ty(storage).filter(|size| *size > 0),
                    self.known_size_of_ty(written),
                ) else {
                    return self.holds_type(storage, written);
                };
                let bytes = count * self.int(width);
                self.field_around(storage, size, offset, &bytes)
                    .is_some_and(|(field, within)| {
                        self.accepts_write(field, &within, written, value, count)
                    })
            }
            _ => false,
        }
    }

    /// The field of `ty` that contains the `bytes` from `offset` on, and where they
    /// start in it.
    pub(super) fn field_around(
        &self,
        ty: Ty<'tcx>,
        size: u64,
        offset: &Int,
        bytes: &Int,
    ) -> Option<(Ty<'tcx>, Int)> {
        let start = offset.rem(self.int(size)).simplify();
        self.aggregate_field_tys(ty)
            .into_iter()
            .enumerate()
            .find_map(|(index, field)| {
                let within = &start - self.int(self.field_offset_in_bytes(ty, index)?);
                let end = &within + bytes;
                self.path_implies(&Bool::and(&[
                    &within.ge(&self.int(0)),
                    &end.le(&self.int(self.known_size_of_ty(field)?)),
                ]))
                .then_some((field, within))
            })
    }

    /// The type whose values fill storage of type `ty`: the element of a sequence
    /// and the content of a transparent wrapper.
    pub(super) fn stored_ty(&self, ty: Ty<'tcx>) -> Ty<'tcx> {
        let mut ty = self.resolve_alias(ty);
        while let Some(inner) = ty.builtin_index().or_else(|| self.transparent_field_ty(ty)) {
            ty = self.resolve_alias(inner);
        }
        self.tcx.erase_and_anonymize_regions(ty)
    }

    /// Whether some initialized bytes are not a value of `ty`.
    pub(super) fn restricts_bits(&self, ty: Ty<'tcx>) -> bool {
        let ty = self.resolve_alias(ty);
        match ty.kind_ref() {
            TyKind::Int(_)
            | TyKind::Uint(_)
            | TyKind::Float(_)
            | TyKind::RawPtr(..)
            | TyKind::Str => false,
            TyKind::Array(element, _) | TyKind::Slice(element) => self.restricts_bits(*element),
            TyKind::Tuple(fields) => fields.iter().any(|field| self.restricts_bits(field)),
            TyKind::Adt(def, _) if def.is_union() => false,
            TyKind::Adt(def, args) if def.is_struct() => def
                .all_fields()
                .any(|field| self.restricts_bits(mir_utils::field_ty(self.tcx, field, args))),
            _ => true,
        }
    }

    /// Whether a value of type `ty` can hold a `part` without a pointer between.
    pub(super) fn holds_type(&self, ty: Ty<'tcx>, part: Ty<'tcx>) -> bool {
        let ty = self.stored_ty(ty);
        ty == part
            || match ty.kind_ref() {
                TyKind::Adt(def, args) => def
                    .all_fields()
                    .any(|field| self.holds_type(mir_utils::field_ty(self.tcx, field, args), part)),
                TyKind::Tuple(fields) => fields.iter().any(|field| self.holds_type(field, part)),
                _ => false,
            }
    }
}
