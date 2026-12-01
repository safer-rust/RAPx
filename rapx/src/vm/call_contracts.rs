use rustc_hir::def_id::DefId;
use rustc_middle::{mir::Local, ty::TyKind};

use super::state::{VmExecutor, VmValue};
use crate::contract::{ContractKind, PlaceBase};
use crate::contract::annotation::get_struct_invariants_from_annotation;
use crate::contract::ensures::get_call_ensures;
use crate::contract::place::{CallArgBinding, bind_call_property, rebind_property_place};
use crate::contract::type_invariants::get_type_invariants_from_json;

impl<'z3, 'tcx> VmExecutor<'z3, 'tcx> {
    /// Assert declared and JSON result invariants established by a call model.
    pub(crate) fn assert_result_invariants(&mut self, destination: Local) {
        if self.path_state.inline.inline_truncated { return; }
        let Some(result) = self.local_value(destination) else { return };
        let mut invariants = match result.ty.kind() {
            TyKind::Adt(adt, _) => get_struct_invariants_from_annotation(self.tcx, adt.did()),
            _ => Vec::new(),
        };
        invariants.extend(get_type_invariants_from_json(self.tcx, result.ty, PlaceBase::Local(destination.as_usize())));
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
        for mut property in ensures {
            if bind_call_property(&mut property, args, destination) {
                property.set_contract_kind(ContractKind::Precond);
                self.assert_contract_fact(&property);
            } else {
                self.record_unsupported(&format!("postcondition argument binding for {}", self.tcx.def_path_str(callee)));
            }
        }
    }
}
