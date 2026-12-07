use rustc_middle::{mir::Local, ty::TyKind};
use z3::ast::Int;

use crate::def_ids::type_ids;
use crate::util::mir_utils;
use super::state::{AllocId, VmExecutor, VmValue};

impl<'z3, 'tcx> VmExecutor<'z3, 'tcx> {
    /// Remaining length of a standard slice iterator whose pointer fields are materialized.
    pub(crate) fn std_slice_iter_len(&self, local: Local) -> Option<Int<'z3>> {
        if !self.is_std_slice_iter_ref(self.local_value(local)?) {
            return None;
        }
        let ptr = self.field_value(local, &[0])?;
        let end = self.field_value(local, &[1])?;
        self.pointer_element_distance(ptr, end)
    }

    /// The byte range of a unique `Iter`/`IterMut` nested in an iterator adapter.
    pub(crate) fn iter_utf8_buffer(&self, local: Local) -> Option<(AllocId, Int<'z3>, Int<'z3>)> {
        let mut range = None;
        let local_ty = self.frame_body().local_decls[local].ty;
        for path in self.field_paths(local) {
            if path.last() != Some(&1) {
                continue;
            }
            let Some(owner_ty) = mir_utils::projected_field_ty(self.tcx, local_ty, &path[..path.len() - 1]) else {
                continue;
            };
            let TyKind::Adt(adt, _) = owner_ty.peel_refs().kind() else {
                continue;
            };
            if !type_ids::is_std_iter_or_itermut(adt.did()) {
                continue;
            }
            let Some(v) = self.field_value(local, &path) else {
                continue;
            };
            let Some(prov) = v.provenance.as_ref() else {
                continue;
            };
            let mut start_path = path.clone();
            *start_path.last_mut()? = 0;
            let Some(start) = self
                .field_value(local, &start_path)
                .and_then(|v| v.provenance.as_ref())
            else {
                continue;
            };
            if start.alloc_id != prov.alloc_id {
                continue;
            }
            if range.is_some() {
                return None;
            }
            range = Some((prov.alloc_id, start.offset.clone(), prov.offset.clone()));
        }
        range
    }

    /// Whether this value borrows a standard slice `Iter` or `IterMut`.
    pub(crate) fn is_std_slice_iter_ref(&self, val: &VmValue<'z3, 'tcx>) -> bool {
        match val.ty.kind() {
            TyKind::Ref(_, pointee, _) => match pointee.kind() {
                TyKind::Adt(adt_def, _) => {
                    adt_def.did().as_local().is_none()
                        && type_ids::is_std_iter_or_itermut(adt_def.did())
                }
                _ => false,
            },
            _ => false,
        }
    }
}
