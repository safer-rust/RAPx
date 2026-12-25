//! Merge field accesses across MIR bodies and report unread struct fields.

use super::diagnostics::{redundant_reason, report_source_span};
use crate::analysis::dataflow::access::Access;
use crate::compat::{FxHashMap, typing_env_post_analysis};
use crate::def_ids::type_ids;
use crate::target_filter::TargetFilter;
use crate::util::dashboard::Task;
use rustc_hir::def::DefKind;
use rustc_hir::def_id::DefId;
use rustc_middle::ty::{Ty, TyCtxt, TyKind, TypeFlags, TypeVisitableExt};
use rustc_span::sym;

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

/// An unread field can still hold a lock or keep a shared owner alive.
/// Only look through containers whose own drop just releases storage.
fn reportable_field_type<'tcx>(tcx: TyCtxt<'tcx>, owner: DefId, mut ty: Ty<'tcx>) -> bool {
    if ty
        .ty_adt_def()
        .is_some_and(|adt| adt.is_phantom_data() || type_ids::is_phantom_pinned(adt.did()))
    {
        return false;
    }
    // Avoid querying drop glue for unresolved consts and placeholders.
    if ty.has_type_flags(TypeFlags::HAS_CT_PARAM)
        || ty.has_non_region_placeholders()
        || ty.has_escaping_bound_vars()
    {
        return false;
    }
    let env = typing_env_post_analysis(tcx, owner);
    while ty.needs_drop(tcx, env) {
        let TyKind::Adt(adt, args) = ty.kind() else {
            return false;
        };
        let did = adt.did();
        if type_ids::is_std_string(did) {
            return true;
        }
        if type_ids::is_std_vec(did) || type_ids::is_std_box(did) {
            // A custom allocator can have observable deallocation effects.
            let Some(allocator) = args.type_at(1).ty_adt_def() else {
                return false;
            };
            if Some(allocator.did()) != tcx.lang_items().global_alloc_ty() {
                return false;
            }
        } else if !tcx.is_diagnostic_item(sym::Option, did) {
            return false;
        }
        ty = args.type_at(0);
    }
    true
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
                    && !tcx
                        .effective_visibilities(())
                        .is_reachable(field.did.expect_local())
                    && reportable_field_type(
                        tcx,
                        did,
                        tcx.type_of(field.did)
                            .instantiate_identity()
                            .skip_norm_wip(),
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
