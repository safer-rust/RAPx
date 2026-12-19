//! Merge field accesses across MIR bodies and report unread struct fields.

use super::diagnostics::{redundant_reason, report_source_span};
use crate::analysis::dataflow::access::Access;
use crate::compat::FxHashMap;
use crate::def_ids::type_ids;
use crate::target_filter::TargetFilter;
use crate::util::dashboard::Task;
use rustc_hir::def::DefKind;
use rustc_hir::def_id::DefId;
use rustc_middle::ty::{TyCtxt, TyKind};

pub(super) fn collect(tcx: TyCtxt<'_>) -> FxHashMap<DefId, Vec<Access>> {
    let mut fields = FxHashMap::default();
    for local in tcx.iter_local_def_id() {
        if tcx.def_kind(local) != DefKind::Struct {
            continue;
        }
        let did = local.to_def_id();
        let adt = tcx.adt_def(did);
        fields.insert(
            did,
            vec![Access::default(); adt.non_enum_variant().fields.len()],
        );
    }
    fields
}

pub(super) fn merge(
    fields: &mut FxHashMap<DefId, Vec<Access>>,
    incoming: FxHashMap<DefId, Vec<Access>>,
) {
    for (did, accesses) in incoming {
        if let Some(merged) = fields.get_mut(&did) {
            for (target, access) in merged.iter_mut().zip(accesses) {
                target.merge(access);
            }
        }
    }
}

pub(super) fn report(
    tcx: TyCtxt<'_>,
    fields: &FxHashMap<DefId, Vec<Access>>,
    filter: TargetFilter<'_>,
) -> usize {
    let mut found = 0;
    let mut defs: Vec<_> = fields.keys().copied().collect();
    defs.sort_by_key(|did| tcx.def_path_str(*did));
    for did in defs {
        if !filter.matches(tcx, did) {
            continue;
        }
        let adt = tcx.adt_def(did);
        let repr = adt.repr();
        if !repr.rust() || repr.packed() || repr.align.is_some() {
            continue;
        }
        let _task = Task::start(tcx, did, "checking fields");
        // External crates may read fields of reachable types without local MIR evidence.
        let redundant: Vec<_> = adt
            .non_enum_variant()
            .fields
            .iter()
            .zip(&fields[&did])
            .filter(|(field, usage)| {
                !tcx.def_span(field.did).from_expansion()
                    && !usage.read
                    && !tcx.effective_visibilities(()).is_reachable(field.did.expect_local())
                    && !matches!(
                        tcx.type_of(field.did).instantiate_identity().skip_norm_wip().kind(),
                        TyKind::Adt(field_adt, _)
                            if field_adt.is_phantom_data() || type_ids::is_phantom_pinned(field_adt.did())
                    )
            })
            .collect();
        if redundant.is_empty() {
            continue;
        }
        rap_warn!(
            "[deslopify] {} contains redundant fields:",
            tcx.def_path_str(did)
        );
        for (field, usage) in redundant {
            let span = tcx.def_span(field.did);
            let reason = redundant_reason(*usage);
            let title = format!("{} {reason}", field.name);
            report_source_span(tcx, &title, reason, span);
            found += 1;
        }
    }
    found
}
