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
use crate::util::dashboard::{Dashboard, Task};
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
    let progress = Dashboard::start("deslopify", tcx);
    if let Some(progress) = &progress {
        progress.set_phase("Reviewing fields and MIR");
    }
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
        let task = if fields_enabled || (params_enabled && is_function) {
            let optimized = match def_kind {
                DefKind::Fn | DefKind::AssocFn | DefKind::Closure => true,
                DefKind::Const
                | DefKind::Static { .. }
                | DefKind::AssocConst
                | DefKind::AnonConst => false,
                _ => continue,
            };
            let task = Task::start(tcx, def_id, "reviewing MIR item");
            let body = if optimized {
                tcx.optimized_mir(def_id)
            } else {
                tcx.mir_for_ctfe(def_id)
            };
            let summary = access::collect(tcx, body);
            if let Some(fields) = &mut fields {
                field::merge(fields, summary.fields);
            }
            if params_enabled && is_function {
                param_accesses.insert(def_id, summary.locals[1..=body.arg_count].to_vec());
            }
            task
        } else {
            None
        };
        if bogus_enabled
            && is_function
            && filter.matches(tcx, def_id)
            && !tcx.def_span(def_id).from_expansion()
        {
            let _task = task.or_else(|| Task::start(tcx, def_id, "checking unreachable paths"));
            bogus_count += bogus::report(tcx, def_id);
        }
    }
    let param_count = if params_enabled {
        if let Some(progress) = &progress {
            progress.set_phase("Checking parameter use");
        }
        param::report(tcx, &param_accesses, filter)
    } else {
        0
    };
    if let Some(progress) = &progress {
        progress.set_phase("Checking declarations and preparing findings");
    }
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
    crate::util::dashboard::summary::record(&[
        ("Redundant fields", field_count),
        ("Unused functions", function_count),
        ("Redundant parameters", param_count),
        ("Unreachable blocks", bogus_count),
        ("Unused structs", unused_structs),
        ("Single-field struct candidates", single_field_structs),
        ("Safe API replacements", unsafe_count),
    ]);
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
