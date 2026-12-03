use rustc_middle::{mir::Local, ty::TyKind};
use z3::ast::Int;

use crate::def_ids::type_ids;
use crate::def_ids::lang_api::{self, LangItem};
use crate::util::mir_utils;

use super::state::{ValueSource, VmExecutor, VmValue};

impl<'z3, 'tcx> VmExecutor<'z3, 'tcx> {
    pub(crate) fn apply_slice_offset(
        &mut self,
        dest: Local,
        base: &VmValue<'z3, 'tcx>,
        index: &VmValue<'z3, 'tcx>,
        index_local: Local,
    ) -> bool {
        let dest_ty = self.body().local_decls[dest].ty;
        let is_slice = mir_utils::pointee_ty(dest_ty)
            .is_some_and(|ty| matches!(ty.kind(), TyKind::Slice(_) | TyKind::Str));
        let start = if let Some(start) = self.slice_index_start(index, index_local) {
            start
        } else {
            let Some(len) = self.len_from_value(base) else {
                return false;
            };
            let start = Int::fresh_const(self.z3_ctx, "slice_offset_index");
            let zero = Int::from_u64(self.z3_ctx, 0);
            self.path_state.constraints.assertions.push(start.ge(&zero));
            self.path_state.constraints.assertions.push(if is_slice {
                start.le(&len)
            } else {
                start.lt(&len)
            });
            start
        };
        let offset = VmValue::new(start, self.tcx.types.usize);
        self.apply_pointer_add(dest, base, &offset, None, base.facts.in_bounds);
        // A sub-slice has its own length. When it cannot be computed, it is
        // unknown; it is never the length of the whole base slice.
        if is_slice && let Some(mut value) = self.local_value(dest).cloned() {
            let len = self
                .slice_index_output_len(base, index, index_local)
                .unwrap_or_else(|| Int::fresh_const(self.z3_ctx, "slice_offset_len"));
            value.source = ValueSource::SliceLen(len);
            self.set_local(dest, value);
        }
        true
    }

    pub(crate) fn slice_index_start(
        &self,
        index: &VmValue<'z3, 'tcx>,
        index_local: Local,
    ) -> Option<Int<'z3>> {
        let start_field = || {
            self.field_value(index_local, &[0])
                .map(|value| value.z3_term.clone())
        };
        match index.ty.kind() {
            TyKind::Uint(rustc_middle::ty::UintTy::Usize) => Some(index.z3_term.clone()),
            TyKind::Adt(def, _) => match mir_utils::range_kind(self.tcx, def.did()) {
                mir_utils::RangeKind::RangeTo => Some(Int::from_u64(self.z3_ctx, 0)),
                mir_utils::RangeKind::RangeFrom
                | mir_utils::RangeKind::Range
                | mir_utils::RangeKind::RangeInclusive => start_field(),
                mir_utils::RangeKind::Other => {
                    if type_ids::is_index_range(def.did()) {
                        start_field()
                    } else {
                        (lang_api::matches(self.tcx, def.did(), LangItem::RangeToInclusive)
                            || lang_api::matches(self.tcx, def.did(), LangItem::RangeFull))
                        .then(|| Int::from_u64(self.z3_ctx, 0))
                    }
                }
            },
            _ => None,
        }
    }

    pub(crate) fn slice_index_output_len(
        &self,
        base: &VmValue<'z3, 'tcx>,
        index: &VmValue<'z3, 'tcx>,
        index_local: Local,
    ) -> Option<Int<'z3>> {
        let TyKind::Adt(def, _) = index.ty.kind() else {
            return None;
        };
        let start = self.slice_index_start(index, index_local)?;
        let one = Int::from_u64(self.z3_ctx, 1);
        let end = match mir_utils::range_kind(self.tcx, def.did()) {
            mir_utils::RangeKind::Range => self.field_value(index_local, &[1])?.z3_term.clone(),
            mir_utils::RangeKind::RangeInclusive => {
                self.field_value(index_local, &[1])?.z3_term.clone() + &one
            }
            mir_utils::RangeKind::RangeTo => self.field_value(index_local, &[0])?.z3_term.clone(),
            mir_utils::RangeKind::RangeFrom => self.len_from_value(base)?,
            mir_utils::RangeKind::Other if type_ids::is_index_range(def.did()) => {
                self.field_value(index_local, &[1])?.z3_term.clone()
            }
            mir_utils::RangeKind::Other => {
                if lang_api::matches(self.tcx, def.did(), LangItem::RangeToInclusive) {
                    self.field_value(index_local, &[0])?.z3_term.clone() + &one
                } else if lang_api::matches(self.tcx, def.did(), LangItem::RangeFull) {
                    self.len_from_value(base)?
                } else {
                    return None;
                }
            }
        };
        Some(end - &start)
    }
}
