use rustc_middle::{mir::Local, ty::{Ty, TyKind}};
use z3::ast::Int;

use crate::def_ids::type_ids;
use crate::util::mir_utils;
use super::state::{AllocId, VmExecutor};

fn is_std_slice_iter(ty: Ty<'_>) -> bool {
    matches!(ty.peel_refs().kind(), TyKind::Adt(adt, _)
        if type_ids::is_std_iter_or_itermut(adt.did()))
}

impl<'z3, 'tcx> VmExecutor<'z3, 'tcx> {
    /// Remaining length of a standard slice iterator whose pointer fields are materialized.
    pub(crate) fn std_slice_iter_len(&self, local: Local) -> Option<Int<'z3>> {
        if !is_std_slice_iter(self.local_value(local)?.ty) {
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
            if !is_std_slice_iter(owner_ty) {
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
}
