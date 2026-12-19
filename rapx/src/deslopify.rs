//! Dispatch deslopify checks and share MIR access collection across fields and parameters.

mod bogus;
mod diagnostics;
mod field;
mod function;
mod param;
mod structure;
mod unsafe_code;

use crate::analysis::dataflow::access;
use crate::cli::DeslopifyArgs;
use crate::compat::FxHashMap;
use rustc_hir::{def::DefKind, def_id::LOCAL_CRATE};
use rustc_middle::ty::TyCtxt;

pub(crate) fn run(tcx: TyCtxt<'_>, args: &DeslopifyArgs) {
    let filter = args.filter.as_filter();
    if let Some(name) = filter.crate_name
        && !filter.crate_matches(tcx, LOCAL_CRATE)
    {
        rap_warn!("[deslopify] --crate \"{name}\" matched no targets");
        return;
    }
    let all = !args.field
        && !args.function
        && !args.param
        && !args.bogus
        && !args.structure
        && !args.r#unsafe;
    let fields_enabled = all || args.field;
    let functions_enabled = all || args.function;
    let params_enabled = all || args.param;
    let bogus_enabled = all || args.bogus;
    let mut fields = fields_enabled.then(|| field::collect(tcx));
    let mut param_accesses = FxHashMap::default();
    let mut bogus_count = 0;

    for local in tcx.mir_keys(()) {
        let def_id = local.to_def_id();
        let def_kind = tcx.def_kind(def_id);
        let is_function = matches!(def_kind, DefKind::Fn | DefKind::AssocFn);
        if fields_enabled || (params_enabled && is_function) {
            let body = match def_kind {
                DefKind::Fn | DefKind::AssocFn | DefKind::Closure => tcx.optimized_mir(def_id),
                DefKind::Const
                | DefKind::Static { .. }
                | DefKind::AssocConst
                | DefKind::AnonConst => tcx.mir_for_ctfe(def_id),
                _ => continue,
            };
            let summary = access::collect(tcx, body);
            if let Some(fields) = &mut fields {
                field::merge(fields, summary.fields);
            }
            if params_enabled && is_function {
                param_accesses.insert(def_id, summary.locals[1..=body.arg_count].to_vec());
            }
        }
        if bogus_enabled && is_function && filter.matches(tcx, def_id) {
            bogus_count += bogus::report(tcx, def_id);
        }
    }
    let param_count = if params_enabled {
        param::report(tcx, &param_accesses, filter)
    } else {
        0
    };
    let field_count = fields
        .as_ref()
        .map_or(0, |fields| field::report(tcx, fields, filter));
    let function_count = if functions_enabled {
        function::report(tcx, filter)
    } else {
        0
    };
    let (unused_structs, single_field_structs) = if args.structure {
        structure::report(tcx, filter)
    } else {
        (0, 0)
    };
    let unsafe_count = if all || args.r#unsafe {
        unsafe_code::report(tcx, filter)
    } else {
        0
    };
    rap_info!(
        "[deslopify] {} redundant fields, {} unused functions, {} parameters, {} unreachable blocks, {} unused structs, {} single-field struct candidates, {} safe API replacements",
        field_count,
        function_count,
        param_count,
        bogus_count,
        unused_structs,
        single_field_structs,
        unsafe_count
    );
}
