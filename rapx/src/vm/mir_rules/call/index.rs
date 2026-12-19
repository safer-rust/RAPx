use rustc_middle::{mir::Local, ty::TyKind};
use z3::ast::Int;

use crate::def_ids::lang_api::{self, LangItem};

use super::super::super::state::{VmExecutor, VmValue};

pub(super) struct BuiltinIndexPlan<'tcx> {
    base: VmValue<'tcx>,
    index: VmValue<'tcx>,
    index_local: Local,
    start: Int,
    base_len: Int,
    output_len: Option<Int>,
}

impl<'tcx> VmExecutor<'tcx> {
    pub(super) fn prepare_builtin_index(
        &self,
        callee: Option<rustc_hir::def_id::DefId>,
        args: &[VmValue<'tcx>],
        arg_locals: &[Option<Local>],
        dest: Local,
    ) -> Option<BuiltinIndexPlan<'tcx>> {
        let Some(callee) = callee else {
            return None;
        };
        let Some(trait_id) = self.tcx.trait_of_assoc(callee) else {
            return None;
        };
        if !lang_api::matches(self.tcx, trait_id, LangItem::Index)
            && !lang_api::matches(self.tcx, trait_id, LangItem::IndexMut)
        {
            return None;
        }
        let [base, index] = args else {
            return None;
        };
        let TyKind::Ref(_, base_pointee, _) = base.ty.kind() else {
            return None;
        };
        let (TyKind::Array(_, _) | TyKind::Slice(_)) = base_pointee.kind() else {
            return None;
        };
        let TyKind::Ref(..) = self.frame_body().local_decls[dest].ty.kind() else {
            return None;
        };
        let is_scalar = matches!(
            index.ty.kind(),
            TyKind::Uint(rustc_middle::ty::UintTy::Usize)
        );
        let Some(index_local) = arg_locals.get(1).copied().flatten() else {
            return None;
        };
        let Some(start) = self.slice_index_start(index, index_local) else {
            return None;
        };
        let Some(base_len) = self.len_from_value(base) else {
            return None;
        };
        let output_len = if is_scalar {
            None
        } else {
            let Some(len) = self.slice_index_output_len(base, index, index_local) else {
                return None;
            };
            Some(len)
        };
        Some(BuiltinIndexPlan {
            base: base.clone(),
            index: index.clone(),
            index_local,
            start,
            base_len,
            output_len,
        })
    }

    pub(super) fn apply_builtin_index(&mut self, plan: BuiltinIndexPlan<'tcx>, dest: Local) {
        let BuiltinIndexPlan {
            base,
            index,
            index_local,
            start,
            base_len,
            output_len,
        } = plan;
        self.push_path_constraint(start.ge(&self.int(0)));
        if let Some(len) = output_len {
            self.push_path_constraint(len.ge(&self.int(0)));
            self.push_path_constraint((&start + &len).le(&base_len));
            self.apply_slice_offset(dest, &base, &index, index_local);
            self.materialize_slice_ref_return(dest);
        } else {
            self.push_path_constraint(start.lt(&base_len));
            self.apply_slice_offset(dest, &base, &index, index_local);
        }
    }
}
