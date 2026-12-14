//! Inductive verification for source-annotated scalar loops.

mod cfg;
mod engine;
mod formals;
pub(super) mod spec;

use super::target::FunctionTarget;
use rustc_hir::def_id::DefId;
use rustc_middle::ty::TyCtxt;

fn bind(tcx: TyCtxt<'_>, def_id: DefId) -> Result<(spec::LoopSpec, cfg::LoopCfg), String> {
    if !tcx.is_mir_available(def_id) {
        return Err("no MIR for annotated function".into());
    }
    let body = tcx.optimized_mir(def_id);
    let specs = spec::collect(tcx, def_id, body)?;
    let [spec] = <[spec::LoopSpec; 1]>::try_from(specs)
        .map_err(|v| format!("expected one annotated loop, found {}", v.len()))?;
    let location = tcx.sess.source_map().span_to_diagnostic_string(spec.span);
    let cfg = cfg::identify(tcx, body, spec.span, spec.guard_span)
        .map_err(|reason| format!("{location}: {reason}"))?;
    Ok((spec, cfg))
}

pub(super) fn describe(tcx: TyCtxt<'_>, def_id: DefId) {
    let name = tcx.def_path_str(def_id);
    match bind(tcx, def_id) {
        Ok((spec, cfg)) => {
            let location = tcx.sess.source_map().span_to_diagnostic_string(spec.span);
            rap_info!(
                "[rapx::verify] loop in {name} at {location}, header {:?}",
                cfg.header
            );
            for (label, predicates) in [
                ("loop_requires", spec.requires),
                ("loop_invariant", spec.invariant),
                ("loop_ensures", spec.ensures),
            ] {
                for p in predicates {
                    rap_info!("    {label}: {:?} {:?} {:?}", p.lhs, p.op, p.rhs);
                }
            }
        }
        Err(reason) => rap_warn!("[rapx::verify] loop in {name}: {reason}"),
    }
}

pub(super) fn verify<'tcx>(
    tcx: TyCtxt<'tcx>,
    target: &FunctionTarget<'tcx>,
    path_limit: usize,
) -> Result<String, String> {
    let (spec, cfg) = bind(tcx, target.def_id)?;
    if !target.invariants.is_empty() {
        return Err("struct exit obligations are unsupported by scalar loop induction".into());
    }
    let location = tcx.sess.source_map().span_to_diagnostic_string(spec.span);
    engine::check(
        tcx,
        target,
        tcx.optimized_mir(target.def_id),
        &cfg,
        &spec,
        path_limit,
    )
    .map_err(|reason| format!("{location} (header {:?}): {reason}", cfg.header))?;
    Ok(format!(
        "{location} (header {:?}): {} entry requirement(s), {} invariant(s), {} exit condition(s); all reachable scalar checkpoints checked",
        cfg.header,
        spec.requires.len(),
        spec.invariant.len(),
        spec.ensures.len()
    ))
}
