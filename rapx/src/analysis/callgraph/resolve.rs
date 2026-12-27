//! Resolve each call independently of which nodes have already been visited.

use super::CallGraph;
use crate::util::resolve::{instance_def_id, matching_trait_impls, resolve_callee_instance};
use rustc_hir::def_id::DefId;
use rustc_middle::{
    mir::{Operand, Terminator},
    ty::TyCtxt,
};

pub(super) fn record_call<'tcx>(
    tcx: TyCtxt<'tcx>,
    caller: DefId,
    func: &Operand<'tcx>,
    site: &'tcx Terminator<'tcx>,
    graph: &mut CallGraph<'tcx>,
) {
    let Some((declared, args)) = func.const_fn_def() else {
        graph.add_unresolved(caller, site);
        return;
    };
    let Some(instance) = resolve_callee_instance(tcx, caller, func) else {
        graph.add_function_call(caller, declared, Some(site));
        return;
    };
    let (target, is_virtual) = instance_def_id(tcx, instance);
    let Some(target) = target else {
        graph.add_unresolved(caller, site);
        return;
    };
    graph.add_function_call(caller, target, Some(site));
    if !is_virtual {
        return;
    }

    // An inherited default body already has the trait method's DefId.
    let Some(trait_id) = tcx.trait_of_assoc(declared) else {
        return;
    };
    let Some(impls) = matching_trait_impls(tcx, trait_id, args, true) else {
        return;
    };
    let mut overrides = impls
        .filter_map(|id| tcx.impl_item_implementor_ids(id).get(&declared).copied())
        .filter(|&id| id != target)
        .collect::<Vec<_>>();
    overrides.sort_by_cached_key(|&id| tcx.def_path_str(id));
    overrides.dedup();
    for candidate in overrides {
        graph.add_function_call(caller, candidate, Some(site));
    }
}
