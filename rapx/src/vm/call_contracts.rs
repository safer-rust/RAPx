use rustc_hir::{Safety, def_id::DefId};
use rustc_middle::{mir::Local, ty::TyKind};

use super::state::{VmExecutor, VmValue};
use crate::contract::{ContractKind, PropertyKind};
use crate::contract::annotation::{get_call_requires_from_annotation, get_struct_invariants_from_annotation};
use crate::contract::ensures::get_call_ensures;
use crate::contract::json::query_json_contracts;
use crate::contract::place::{CallArgBinding, bind_call_property, index_access_locals, rebind_property_place, slice_offset_locals};
use crate::contract::type_invariants::build_type_invariants_for_fn_param;
use crate::util::mir_utils::is_std_crate_def_id;

impl<'z3, 'tcx> VmExecutor<'z3, 'tcx> {
    /// Assert declared struct invariants for the value returned by a call.
    pub(crate) fn assert_call_result_invariants(&mut self, destination: Local) {
        let Some(result) = self.local_value(destination) else {
            return;
        };
        if self.path_state.inline.inline_truncated_terms.contains(&result.z3_term) {
            return;
        }
        let ty = result.ty;
        let TyKind::Adt(adt_def, _) = ty.kind() else {
            return;
        };
        let invariants = get_struct_invariants_from_annotation(self.tcx, adt_def.did());
        for invariant in invariants {
            let mut bound = invariant;
            rebind_property_place(&mut bound, destination);
            self.assert_contract_fact(&bound);
        }
    }

    /// Assert built-in type invariants for a result produced by a call summary.
    pub(crate) fn assert_summary_result_type_invariants(&mut self, callee: DefId, destination: Local) {
        let Some(result) = self.local_value(destination) else {
            return;
        };
        if self.path_state.inline.inline_truncated_terms.contains(&result.z3_term) {
            return;
        }
        let ty = result.ty;
        let invariants = build_type_invariants_for_fn_param(self.tcx, callee, ty, "return");
        for mut invariant in invariants {
            rebind_property_place(&mut invariant, destination);
            self.assert_contract_fact(&invariant);
        }
    }

    /// Bind and assert trait or foreign-call postconditions in the caller state.
    pub(crate) fn assert_call_postconditions(&mut self, callee: DefId, args: &[CallArgBinding], destination: Local) {
        let ensures = get_call_ensures(self.tcx, callee);
        if ensures.is_empty() {
            return;
        }
        if self.tcx.is_foreign_item(callee) && self.local_value(destination).is_none() {
            let ty = self.body().local_decls[destination].ty;
            let term = self.fresh_int("ffi_return");
            self.set_local(destination, VmValue::new(term, ty));
        }
        // An unsafe call's `InBound` requirement is a checkpoint obligation.
        // After that call, its matched `SliceOffset` result may use the bound.
        let required_index_bounds: Vec<(Local, Local)> = if self.tcx.fn_sig(callee).skip_binder().safety() == Safety::Unsafe
            && ensures.iter().any(|property| property.kind() == Some(PropertyKind::SliceOffset))
        {
            let mut requires = get_call_requires_from_annotation(self.tcx, callee);
            if requires.is_empty() && is_std_crate_def_id(self.tcx, callee) {
                requires = query_json_contracts(self.tcx, callee);
            }
            requires.into_iter().filter_map(|mut requirement| {
                bind_call_property(&mut requirement, args, destination).then(|| index_access_locals(&requirement)).flatten()
            }).collect()
        } else {
            Vec::new()
        };
        for mut property in ensures {
            if bind_call_property(&mut property, args, destination) {
                let bounded_result = slice_offset_locals(&property).is_some_and(|(_, base, index)| {
                    required_index_bounds.contains(&(base, index))
                        && self.local_value(base).zip(self.local_value(index)).is_some_and(|(base_value, index_value)| {
                            self.slice_index_start(index_value, index).is_some()
                                || self.slice_len_from_value(base_value).is_some()
                        })
                });
                property.set_contract_kind(ContractKind::Precond);
                self.assert_contract_fact(&property);
                if bounded_result { self.record_bounded_result_span(destination); }
            } else {
                self.record_unsupported(&format!("postcondition argument binding for {}", self.tcx.def_path_str(callee)));
            }
        }
    }
}
