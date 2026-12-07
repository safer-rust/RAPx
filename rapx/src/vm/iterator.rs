//! Slice iterator lengths and byte ranges with known item order.

use rustc_middle::{mir::Local, ty::{Ty, TyKind}};
use z3::ast::Int;

use crate::def_ids::type_ids;
use crate::util::mir_utils;
use super::state::{AllocId, VmExecutor, VmValue};

#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum ByteOrder {
    Forward,
    Reverse,
}

impl ByteOrder {
    fn reversed(self) -> Self {
        match self {
            Self::Forward => Self::Reverse,
            Self::Reverse => Self::Forward,
        }
    }
}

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

    /// Byte range and order yielded by a slice iterator with known adapters.
    pub(crate) fn iter_byte_range(&self, value: &VmValue<'z3, 'tcx>) -> Option<(AllocId, Int<'z3>, Int<'z3>, ByteOrder)> {
        let local = self.find_local_by_address(&value.z3_term)?;
        let mut range = None;
        let local_ty = self.frame_body().local_decls[local].ty;
        'candidate: for path in self.field_paths(local) {
            if path.last() != Some(&1) {
                continue;
            }
            let mut order = ByteOrder::Forward;
            for depth in 0..path.len() - 1 {
                let Some(adapter_ty) = mir_utils::projected_field_ty(self.tcx, local_ty, &path[..depth]) else {
                    continue 'candidate;
                };
                let TyKind::Adt(adapter, _) = adapter_ty.peel_refs().kind() else {
                    continue 'candidate;
                };
                if path[depth] != 0 {
                    continue 'candidate;
                }
                if type_ids::is_std_reverse_iter_adapter(adapter.did()) {
                    order = order.reversed();
                } else if !type_ids::is_std_byte_preserving_iter_adapter(adapter.did()) {
                    continue 'candidate;
                }
            }
            let Some(owner_ty) = mir_utils::projected_field_ty(self.tcx, local_ty, &path[..path.len() - 1]) else {
                continue;
            };
            let TyKind::Adt(adt, args) = owner_ty.peel_refs().kind() else {
                continue;
            };
            if !type_ids::is_std_iter_or_itermut(adt.did())
                || args.iter().find_map(|arg| arg.as_type()) != Some(self.tcx.types.u8)
            {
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
            let len = &prov.offset - &start.offset;
            range = Some((prov.alloc_id, start.offset.clone(), len, order));
        }
        range
    }
}
