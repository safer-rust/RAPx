//! Slice iterator lengths and byte ranges with known item order.

use rustc_middle::{mir::Local, ty::TyKind};
use z3::ast::{Ast, Int};

use super::state::{AllocId, OffsetKind, Provenance, ValueFacts, ValueSource, VmExecutor, VmValue};
use crate::def_ids::type_ids;
use crate::util::mir_utils;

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

impl<'z3, 'tcx> VmExecutor<'z3, 'tcx> {
    /// Materialize the pointer, alignment, and remaining length of a slice iterator parameter or referent.
    pub(crate) fn init_slice_iter_param(&mut self, local: Local) {
        let ty = self.frame_body().local_decls[local].ty;
        let TyKind::Adt(adt, args) = ty.peel_refs().kind() else {
            return;
        };
        if !type_ids::is_std_iter_or_itermut(adt.did()) {
            return;
        }
        let Some(elem_ty) = args.iter().find_map(|arg| arg.as_type()) else {
            return;
        };
        let Some(mut start) = self.field_value(local, &[0]).cloned() else {
            return;
        };
        let Some(start_prov) = start.provenance.as_mut() else {
            return;
        };
        let Some(end_ty) = adt
            .non_enum_variant()
            .fields
            .iter()
            .nth(1)
            .map(|field| mir_utils::field_ty(self.tcx, field, args))
        else {
            return;
        };
        let alloc_id = start_prov.alloc_id;
        let offset = start_prov.offset.clone();
        let size = self.size_sym(elem_ty);
        let align = self.align_sym(elem_ty);
        let len = self.fresh_integer_input("slice_iter_len", self.tcx.types.usize);
        start.z3_term = self.alloc(alloc_id).base.clone();
        self.alloc_mut(alloc_id).align = align;
        start_prov.offset_kind = Some(OffsetKind::Element {
            index: self.int(0),
            stride: size.clone(),
        });
        self.set_field_value(local, vec![0], start.clone());
        let byte_len = Int::mul(self.z3_ctx, &[&len, &size]);
        self.push_path_constraint(byte_len.le(&self.isize_max()));
        let end_addr = Int::add(self.z3_ctx, &[&start.z3_term, &byte_len]);
        let end_addr = size._eq(&self.int(0)).ite(&len, &end_addr);
        let end_offset = Int::add(self.z3_ctx, &[&offset, &byte_len]);
        self.set_field_value(
            local,
            vec![1],
            VmValue {
                z3_term: end_addr,
                ty: end_ty,
                provenance: Some(Provenance {
                    alloc_id,
                    offset: end_offset,
                    offset_kind: Some(OffsetKind::Element {
                        index: len,
                        stride: size,
                    }),
                }),
                facts: ValueFacts {
                    init: true,
                    ..Default::default()
                },
                source: ValueSource::None,
            },
        );
    }

    /// Read `end_or_len` as a count for ZSTs, or as a pointer distance otherwise.
    pub(crate) fn std_slice_iter_len(&self, local: Local) -> Option<Int<'z3>> {
        let ty = self.local_value(local)?.ty;
        let TyKind::Adt(adt, args) = ty.peel_refs().kind() else {
            return None;
        };
        if !type_ids::is_std_iter_or_itermut(adt.did()) {
            return None;
        }
        let elem_ty = args.iter().find_map(|arg| arg.as_type())?;
        let ptr = self.field_value(local, &[0])?;
        let end = self.field_value(local, &[1])?;
        let size = self.size_sym_read(elem_ty);
        if size.simplify().as_u64() == Some(0) {
            return Some(end.z3_term.clone());
        }
        let mut ptr = ptr.clone();
        ptr.ty = end.ty;
        let distance = self.pointer_element_distance(&ptr, end)?;
        Some(size._eq(&self.int(0)).ite(&end.z3_term, &distance))
    }

    /// Byte range and order yielded by a slice iterator with known adapters.
    pub(crate) fn iter_byte_range(
        &self,
        value: &VmValue<'z3, 'tcx>,
    ) -> Option<(AllocId, Int<'z3>, Int<'z3>, ByteOrder)> {
        let local = self.find_local_by_address(&value.z3_term)?;
        let mut range = None;
        let local_ty = self.frame_body().local_decls[local].ty;
        'candidate: for path in self.field_paths(local) {
            if path.last() != Some(&1) {
                continue;
            }
            let mut order = ByteOrder::Forward;
            for depth in 0..path.len() - 1 {
                let Some(adapter_ty) =
                    mir_utils::projected_field_ty(self.tcx, local_ty, &path[..depth])
                else {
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
            let Some(owner_ty) =
                mir_utils::projected_field_ty(self.tcx, local_ty, &path[..path.len() - 1])
            else {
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
