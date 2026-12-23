//! Rendering of contracts, function signatures, and verification results.
//!
//! Presentation-only helpers: contract expansion to `(call, meaning)` pairs,
//! function paths with generic bounds, and grouped result trees with verdicts.

mod debug_contracts;
mod result;
pub(super) use debug_contracts::print_contracts_debug;

use indexmap::IndexMap;
use rustc_hir::def_id::DefId;
use rustc_middle::ty::{self, ClauseKind, TyCtxt};

use crate::compat::FxHashMap;
use crate::contract::{
    ContractExpr, ContractKind, Property, PropertyArg, PropertyKind,
    render::display_expr_user_friendly,
};

use super::{
    checkpoint::CheckpointLocation,
    report::{CheckResult, PropertyCheckResult, Soundness, UnknownReason, VerificationLimits},
};

type CountEntry = (
    Option<PropertyKind>,
    Option<(String, Vec<String>)>,
    bool,
    bool,
    CheckResult,
    usize,
);

/// Format a function name with its argument names and optional return type.
pub(crate) fn fmt_fn_with_params(path: &str, arg_names: &[String], ret_ty: Option<&str>) -> String {
    let args = arg_names.join(", ");
    match ret_ty {
        Some(ret) => format!("fn {path}({args}) -> {ret}"),
        None if args.is_empty() => format!("fn {path}"),
        None => format!("fn {path}({args})"),
    }
}

/// Append the function's own generic parameter names to its path.
pub(crate) fn fmt_fn_path_with_generics(tcx: TyCtxt<'_>, def_id: DefId) -> String {
    let path = tcx.def_path_str(def_id);
    let generics = tcx.generics_of(def_id);
    let params: Vec<_> = generics
        .own_params
        .iter()
        .map(|p| p.name.to_string())
        .collect();
    if params.is_empty() {
        path
    } else {
        format!("{}::<{}>", path, params.join(", "))
    }
}

/// Render a function path with trait bounds on its generic parameters.
pub(crate) fn fmt_fn_path_with_bounds(tcx: TyCtxt<'_>, def_id: DefId) -> String {
    let path = tcx.def_path_str(def_id);
    let predicates = tcx.clauses_of(def_id);
    let mut param_bounds: FxHashMap<String, Vec<String>> = FxHashMap::default();
    macro_rules! collect_bounds {
        ($iter:expr) => {
            for (predicate, _span) in $iter {
                if let ClauseKind::Trait(trait_ref) = predicate.kind().skip_binder() {
                    let self_ty = trait_ref.self_ty();
                    if let ty::TyKind::Param(param_ty) = self_ty.kind() {
                        let param_name = param_ty.name.to_string();
                        let trait_name = tcx.item_name(trait_ref.def_id()).to_string();
                        if trait_name != "Sized" {
                            param_bounds.entry(param_name).or_default().push(trait_name);
                        }
                    }
                }
            }
        };
    }

    collect_bounds!(predicates.clauses.iter());
    if let Some(parent_def_id) = predicates.parent {
        let parent_preds = tcx.clauses_of(parent_def_id);
        collect_bounds!(parent_preds.clauses.iter());
    }

    if param_bounds.is_empty() {
        return path;
    }

    insert_bounds_into_path(&path, &param_bounds)
}

/// Insert collected trait bounds into the rendered generic parameter list.
fn insert_bounds_into_path(path: &str, param_bounds: &FxHashMap<String, Vec<String>>) -> String {
    let mut result = String::new();
    let mut remaining = path;

    while let Some(pos) = remaining.find("::<") {
        result.push_str(&remaining[..pos + 3]);
        remaining = &remaining[pos + 3..];
        let Some(end) = remaining.find('>') else {
            result.push_str(remaining);
            return result;
        };
        let params_str = &remaining[..end];
        let params: Vec<&str> = params_str.split(',').map(|s| s.trim()).collect();
        let mut new_params = Vec::new();
        let mut has_bounds = false;
        for p in &params {
            if let Some(bounds) = param_bounds.get(*p) {
                new_params.push(format!("{}: {}", p, bounds.join(" + ")));
                has_bounds = true;
            } else {
                new_params.push(p.to_string());
            }
        }
        if has_bounds {
            result.push_str(&new_params.join(", "));
        } else {
            result.push_str(params_str);
        }
        result.push('>');
        remaining = &remaining[end + 1..];
    }
    result.push_str(remaining);
    result
}

/// Prefix a rendered contract according to its role.
fn contract_kind_prefix(kind: ContractKind) -> &'static str {
    match kind {
        ContractKind::Precond => "",
        ContractKind::Hazard => "[hazard] ",
        ContractKind::Option_ => "[option] ",
        ContractKind::Postcond => "[postcond] ",
    }
}

/// Render a property as a contract call and its human-readable meaning.
pub(crate) fn fmt_contract_expanded<'tcx>(
    tcx: TyCtxt<'tcx>,
    property: &Property<'tcx>,
    struct_def_id: Option<DefId>,
    fn_def_id: Option<DefId>,
) -> (String, String) {
    // Compound `def` (e.g. `Ptr2Ref`, `Deref`, user `pred!`): show it
    // as a single `name(args)` entry with its doc-derived meaning, instead of
    // the underlying primitives it expanded into.
    if let Some(origin) = property.origin() {
        let meaning = origin.meaning.as_deref().unwrap_or("");
        return (
            format!(
                "{}{}({})",
                contract_kind_prefix(property.contract_kind()),
                origin.name,
                origin.args.join(", ")
            ),
            meaning.to_string(),
        );
    }
    if let Property::Or(or) = property {
        let disjunct_count = or.disjuncts.len();
        let mut call_parts = Vec::new();
        let mut meaning = format!("any of {disjunct_count} alternative(s):\n");
        for (gi, disjunct) in or.disjuncts.iter().enumerate() {
            let is_last = gi + 1 == disjunct_count;
            let branch = if is_last { "`-" } else { "|-" };
            let (call, m) = fmt_contract_expanded(tcx, disjunct, struct_def_id, fn_def_id);
            call_parts.push(call);
            meaning.push_str(&format!("{branch} {}\n", m));
        }
        return (
            format!("Or({})", call_parts.join(", ")),
            meaning.trim_end().to_string(),
        );
    }
    if let Property::And(and) = property {
        let mut call_parts = Vec::new();
        let mut meanings = Vec::new();
        for conjunct in and.conjuncts.iter() {
            let (call, m) = fmt_contract_expanded(tcx, conjunct, struct_def_id, fn_def_id);
            call_parts.push(call);
            meanings.push(m);
        }
        return (
            format!("And({})", call_parts.join(", ")),
            meanings.join(" && "),
        );
    }
    let kind = property.kind().expect("atom property");
    let args: Vec<String> = property
        .args()
        .iter()
        .map(|a| a.display_for_report(tcx, struct_def_id, fn_def_id))
        .collect();
    let tag = format!("{}{kind:?}", contract_kind_prefix(property.contract_kind()));
    let call = match kind {
        PropertyKind::IndicesInBound | PropertyKind::NonOverlapPrefix => format!(
            "{}{}",
            contract_kind_prefix(property.contract_kind()),
            property.display_for_report(tcx, struct_def_id, fn_def_id)
        ),
        PropertyKind::SplitTransmute => {
            let wrapped: Vec<_> = args.iter().map(|a| format!("[{a}]")).collect();
            format!("{tag}({})", wrapped.join(", "))
        }
        PropertyKind::InBound => match property.args().first().and_then(PropertyArg::expr) {
            Some(ContractExpr::IndexAccess { slice, index }) => {
                let (s, i) = fmt_index_access(slice, index, tcx, struct_def_id, fn_def_id);
                format!("{tag}({s}, {i})")
            }
            _ => format!("{tag}({})", args.join(", ")),
        },
        PropertyKind::Alive if args.len() >= 2 => format!("{tag}({}, '{})", args[0], args[1]),
        PropertyKind::ValidNum => match property.args().first() {
            Some(PropertyArg::Predicates(preds)) => {
                let inner = preds
                    .iter()
                    .map(|p| p.display_user_friendly(tcx, struct_def_id, fn_def_id))
                    .collect::<Vec<_>>()
                    .join(", ");
                format!("{tag}({inner})")
            }
            _ => format!("{tag}({})", args.join(", ")),
        },
        _ => format!("{tag}({})", args.join(", ")),
    };
    let meaning = match kind {
        PropertyKind::InBound => {
            let placeholder = format!("InBound({})", args.join(", "));
            match property.args().first().and_then(PropertyArg::expr) {
                Some(ContractExpr::IndexAccess { slice, index }) => {
                    let (s, i) = fmt_index_access(slice, index, tcx, struct_def_id, fn_def_id);
                    if matches!(property.args().first(), Some(PropertyArg::ForEach(_))) {
                        format!("for each index in {i}, the selected range is within {s}")
                    } else {
                        format!("0 <= {i} < {s}.len()")
                    }
                }
                Some(ContractExpr::Place(place)) => {
                    let ptr = place.display_user_friendly(tcx, struct_def_id, fn_def_id);
                    let ty = property
                        .args()
                        .get(1)
                        .and_then(|a| match a {
                            PropertyArg::Ty(ty) => Some(ty.to_string()),
                            _ => None,
                        })
                        .unwrap_or_else(|| "?".to_string());
                    let cnt = property
                        .args()
                        .get(2)
                        .map(|a| a.display_for_report(tcx, struct_def_id, fn_def_id))
                        .unwrap_or_else(|| "1".to_string());
                    format!("same_alloc([{ptr}, {ptr} + sizeof({ty})*{cnt}])")
                }
                _ => placeholder,
            }
        }
        PropertyKind::Size => {
            let ty = args.first().map(|s| s.as_str()).unwrap_or("T");
            let sz = args.get(1).map(|s| s.as_str()).unwrap_or("1");
            match sz {
                "sized" => format!("{ty} is Sized (non-ZST)"),
                "unsized" => format!("{ty} is !Sized"),
                n => format!("sizeof({ty}) = {n}"),
            }
        }
        PropertyKind::ValidNum => args.join(" && "),
        PropertyKind::Alive => {
            let ptr = args.first().map(|s| s.as_str()).unwrap_or("ptr");
            if let Some(lt) = args.get(1) {
                format!("*{ptr} outlives '{lt}")
            } else {
                format!("*{ptr} outlives return")
            }
        }
        PropertyKind::Allocated => {
            let ptr = args.first().map(|s| s.as_str()).unwrap_or("ptr");
            match args.len() {
                n if n >= 3 => format!(
                    "{ptr} points to a live allocation of size: size_of({}) * {}",
                    args[1], args[2]
                ),
                2 => format!(
                    "{ptr} points to a live allocation of size: size_of({})",
                    args[1]
                ),
                _ => format!("{ptr} points to a live allocation"),
            }
        }
        PropertyKind::NonOverlap => {
            format!("[{}] are pairwise disjoint memory ranges", args.join(", "))
        }
        PropertyKind::Alias => {
            let p1 = args.first().map(|s| s.as_str()).unwrap_or("p1");
            match args.get(1) {
                Some(p2) => format!("{p1} and {p2} alias each other (hazard)"),
                None => format!("{p1} aliases another live place (hazard)"),
            }
        }
        PropertyKind::WriteAccess => format!(
            "{} cannot be written through this pointer",
            args.first().map(String::as_str).unwrap_or("pointer")
        ),
        _ => fmt_meaning_template(crate::contract::spec::kind_meaning(kind), &args),
    };
    (call, meaning)
}

/// Substitute `{0}`, `{1}`, `{2}` placeholders in a meaning template with the
/// rendered positional arguments.  Missing arguments fall back to `"_"`.
fn fmt_meaning_template(template: &str, args: &[String]) -> String {
    let mut out = template.to_string();
    for i in 0..3 {
        let value = args.get(i).map(|s| s.as_str()).unwrap_or("_");
        out = out.replace(&format!("{{{i}}}"), value);
    }
    out
}

/// Render an `ensures` clause as `Q`, or `Q if P` when it is conditional,
/// with the meaning of each part.
pub(crate) fn fmt_ensures_clause<'tcx>(
    tcx: TyCtxt<'tcx>,
    clause: &crate::contract::ensures::EnsuresClause<'tcx>,
    struct_def_id: Option<DefId>,
    fn_def_id: Option<DefId>,
) -> (String, String) {
    let render = |properties: &[Property<'tcx>]| {
        let (calls, meanings): (Vec<_>, Vec<_>) = dedup_compound_props(properties.iter())
            .into_iter()
            .map(|property| fmt_contract_expanded(tcx, property, struct_def_id, fn_def_id))
            .unzip();
        (calls.join(" && "), meanings.join("\n"))
    };
    let (call, meaning) = render(&clause.properties);
    if !clause.has_entry_premise() {
        return (call, meaning);
    }
    let (premise, premise_meaning) = render(&clause.site.premise);
    let meaning = [meaning, format!("if: {premise_meaning}")]
        .into_iter()
        .filter(|part| !part.is_empty())
        .collect::<Vec<_>>()
        .join("\n");
    (format!("{call} if {premise}"), meaning)
}

/// Drop consecutive duplicate compound-`def` entries: a `def` expands to several
/// primitives sharing the same origin name and arguments, which should render as
/// a single `name(args)` line.
pub(crate) fn dedup_compound_props<'a, 'tcx>(
    props: impl Iterator<Item = &'a Property<'tcx>>,
) -> Vec<&'a Property<'tcx>> {
    let mut out = Vec::new();
    let mut prev: Option<(String, Vec<String>)> = None;
    for p in props {
        if let Some(origin) = p.origin() {
            let key = (origin.name.clone(), origin.args.clone());
            if prev.as_ref() == Some(&key) {
                continue;
            }
            prev = Some(key);
        } else {
            prev = None;
        }
        out.push(p);
    }
    out
}

/// Print checkpoint results and return the non-optional failed and unknown counts.
pub(crate) fn emit_results_counts_and_checkpoints<'tcx>(
    all_results: &[PropertyCheckResult<'tcx>],
) -> (usize, usize) {
    let failed = all_results
        .iter()
        .filter(|r| {
            r.property.contract_kind() != ContractKind::Option_ && r.result == CheckResult::Failed
        })
        .count();
    let unknown = all_results
        .iter()
        .filter(|r| {
            r.property.contract_kind() != ContractKind::Option_
                && matches!(r.result, CheckResult::Unknown(_))
        })
        .count();

    let mut groups: IndexMap<(usize, CheckpointLocation, String), Vec<&PropertyCheckResult<'_>>> =
        IndexMap::new();
    for r in all_results {
        groups
            .entry((r.checkpoint_index, r.checkpoint, r.callee_name.clone()))
            .or_default()
            .push(r);
    }

    let exit_sections = [
        ("invariants(", "invariants"),
        ("postconditions(", "postconditions"),
        ("loop contracts(", "loop contracts"),
    ];
    let checkpoint_groups: Vec<_> = groups
        .iter()
        .filter(|((_, _, name), _)| {
            !exit_sections
                .iter()
                .any(|(prefix, _)| name.starts_with(prefix))
        })
        .collect();

    if !checkpoint_groups.is_empty() {
        rap_info!("  --- unsafe checkpoints ---");
        for ((index, checkpoint, callee_name), results) in &checkpoint_groups {
            rap_info!(
                "      unsafe checkpoint: bb{} -> {callee_name} (#{index})",
                checkpoint.block.as_usize(),
            );
            emit_property_rows(results);
        }
    }

    for (prefix, title) in exit_sections {
        let exit_groups: Vec<_> = groups
            .iter()
            .filter(|((_, _, name), _)| name.starts_with(prefix))
            .collect();
        if exit_groups.is_empty() {
            continue;
        }
        rap_info!("  --- {title} ---");
        for ((_, checkpoint, name), results) in exit_groups {
            if prefix == "loop contracts(" {
                if let Some(contract) =
                    name.strip_prefix(&format!("{prefix}{:?}) ", checkpoint.block))
                {
                    rap_info!("      {contract} at {:?}", checkpoint.block);
                    for row in results {
                        rap_info!("        {:<11} | {}", row.path_desc, row.result.label());
                    }
                    continue;
                }
                rap_info!("      {name}");
            } else {
                rap_info!("      checkpoint bb{}:", checkpoint.block.as_usize());
            }
            emit_property_rows(results);
        }
    }

    (failed, unknown)
}

/// One entry per reported target, after merging generic and concrete attempts.
#[derive(Default)]
pub(super) struct VerificationSummary {
    pub(super) sound: usize,
    pub(super) unknown: usize,
    unsound: usize,
    timed_out: usize,
    limited: Vec<String>,
    loops: Vec<String>,
}

impl VerificationSummary {
    pub(super) fn emit(self, tcx: TyCtxt<'_>) {
        let likely = self.limited.len();
        let total = self.sound + likely + self.unsound + self.unknown;
        crate::util::dashboard::summary::record(&[
            ("SOUND verdicts", self.sound),
            ("LIKELY SOUND verdicts", likely),
            ("UNSOUND verdicts", self.unsound),
            ("UNKNOWN verdicts", self.unknown),
            ("Timed-out verdicts", self.timed_out),
        ]);

        let krate = tcx.crate_name(rustc_hir::def_id::LOCAL_CRATE);
        rap_info!("[rapx::verify] Summary for {krate}");
        rap_info!(
            "  Targets: {total}, SOUND: {}, LIKELY SOUND: {likely}, UNSOUND: {}, UNKNOWN: {}",
            self.sound,
            self.unsound,
            self.unknown
        );
        if self.loops.is_empty() {
            rap_info!("  Assumed or unproved loop contracts: none");
        } else {
            rap_warn!("  Assumed or unproved loop contracts:");
            for line in self.loops {
                rap_warn!("    {line}");
            }
        }
        if !self.limited.is_empty() {
            rap_warn!("  LIKELY SOUND targets:");
            for line in self.limited {
                rap_warn!("    {line}");
            }
        }
    }
}

/// Print one function's heading and verification results.
pub(super) fn emit_verify_summary<'tcx>(
    target_path: &str,
    all_results: &[PropertyCheckResult<'tcx>],
    generic_failures: &[PropertyCheckResult<'tcx>],
    limits: VerificationLimits,
    summary: &mut VerificationSummary,
) {
    rap_info!("============================================================");
    rap_info!("[rapx::verify] function: {target_path}");
    rap_info!("============================================================");
    if !generic_failures.is_empty() {
        rap_warn!("  --- failures recorded before the generic attempt timed out ---");
        rap_warn!("  These findings are unconfirmed for concrete instances.");
        emit_results_counts_and_checkpoints(generic_failures);
    }
    emit_results_and_verdict(target_path, all_results, limits, summary);
    rap_info!("");
}

/// Print checkpoint results, the overall verdict, and any unknown diagnostics.
pub(super) fn emit_results_and_verdict<'tcx>(
    target_path: &str,
    all_results: &[PropertyCheckResult<'tcx>],
    limits: VerificationLimits,
    summary: &mut VerificationSummary,
) {
    let (failed, mut unknown) = emit_results_counts_and_checkpoints(all_results);
    let mut loop_results = 0;
    let mut loop_unknown = 0;
    let mut loop_failed = false;
    let mut unproved = IndexMap::new();
    for result in all_results {
        let Some(contract) = result.callee_name.strip_prefix("loop contracts(") else {
            continue;
        };
        loop_results += 1;
        if result.property.contract_kind() == ContractKind::Option_ || result.result.is_proved() {
            continue;
        }
        loop_unknown += usize::from(matches!(result.result, CheckResult::Unknown(_)));
        loop_failed |= result.result == CheckResult::Failed;
        let label = if let CheckResult::Unknown(UnknownReason::UnsupportedEffect(details)) =
            &result.result
            && !details.is_empty()
        {
            format!("Unknown ({})", details.join(", "))
        } else {
            result.result.label()
        };
        *unproved.entry((contract, label)).or_insert(0usize) += 1;
    }
    let loop_proof = if loop_failed {
        "UNSOUND"
    } else if loop_unknown > 0 {
        "UNKNOWN"
    } else if loop_results > 0 {
        "SOUND"
    } else {
        "not reported"
    };
    if loop_results > 0 && loop_results < all_results.len() {
        // An inconclusive proof is separate from the mixed safety verdict.
        // A demonstrated contract violation still fails the function.
        unknown -= loop_unknown;
        if unproved.is_empty() {
            rap_info!("  loop contract proof: {loop_proof}");
        } else {
            rap_warn!("  loop contract proof: {loop_proof}");
        }
    }
    // An unproved contract need not have been used as an assumption.
    if limits.assumed_loop_contract || !unproved.is_empty() {
        let assumed = if limits.assumed_loop_contract {
            "yes"
        } else {
            "no"
        };
        summary.loops.push(format!(
            "{target_path} (proof: {loop_proof}, assumed: {assumed})"
        ));
        for ((contract, reason), count) in unproved {
            let times = if count > 1 {
                format!(" (x{count})")
            } else {
                String::new()
            };
            summary
                .loops
                .push(format!("  ({contract}: {reason}{times}"));
        }
    }
    summary.timed_out += usize::from(limits.timed_out);
    if limits.timed_out && failed == 0 {
        summary.unknown += 1;
        rap_warn!("  result: UNKNOWN (target timeout, {unknown} unproved)");
    } else if failed == 0 && unknown == 0 {
        let mut labels = Vec::new();
        if limits.loop_bounded {
            labels.push("loop bound");
        } else if limits.path_limited {
            labels.push("path limit");
        }
        if limits.mono_limited {
            labels.push("mono limit");
        }
        if limits.array_length_limited {
            labels.push("array length limit");
        }
        if limits.assumed_loop_contract {
            labels.push("assumed loop contract");
        }
        if labels.is_empty() {
            summary.sound += 1;
            rap_info!(green, "  result: SOUND");
        } else {
            let limits = labels.join(", ");
            summary.limited.push(format!("{target_path} ({limits})"));
            rap_warn!("  result: LIKELY SOUND (with {limits})");
        }
    } else if failed > 0 {
        summary.unsound += 1;
        rap_warn!("  result: UNSOUND ({failed} failed, {unknown} unknown)");
        if limits.timed_out {
            rap_warn!("  verification incomplete: target timeout");
        }
    } else {
        summary.unknown += 1;
        rap_warn!("  result: UNKNOWN ({unknown} unproved)");
    }

    let mut unsupported = Vec::new();
    for item in all_results {
        if let CheckResult::Unknown(reason) = &item.result {
            reason.unsupported_details(&mut unsupported);
        }
    }
    unsupported.sort();
    unsupported.dedup();
    if !unsupported.is_empty() {
        rap_info!("  unsupported operations:");
        for detail in unsupported {
            rap_info!("    - {detail}");
        }
    }
    let mut categories = std::collections::BTreeMap::<&str, usize>::new();
    for item in all_results {
        if let CheckResult::Unknown(reason) = &item.result {
            let mut item_categories = Vec::new();
            reason.categories(&mut item_categories);
            item_categories.sort_unstable();
            item_categories.dedup();
            for category in item_categories {
                *categories.entry(category).or_default() += 1;
            }
        }
    }
    if !categories.is_empty() {
        rap_info!("  unknown categories:");
        for (category, count) in categories {
            rap_info!("    - {category}: {count}");
        }
    }
}

/// Print the properties grouped by path, combining repeated report rows.
pub(crate) fn emit_property_rows<'tcx>(results: &[&PropertyCheckResult<'tcx>]) {
    let path_groups: Vec<(&str, Vec<_>)> = {
        let mut map: FxHashMap<&str, Vec<_>> = FxHashMap::default();
        for r in results.iter() {
            map.entry(r.path_desc.as_str()).or_default().push(r);
        }
        let mut entries: Vec<_> = map.into_iter().collect();
        entries.sort_by_key(|(desc, _)| desc.matches(',').count());
        entries
    };
    for (path_desc, props) in &path_groups {
        let verdict = props
            .iter()
            .filter(|r| r.property.contract_kind() != ContractKind::Option_)
            .fold(Soundness::Sound, |acc, r| acc.join(r.result.soundness()));
        rap_info!("        path {path_desc} | {}:", verdict.label());
        let mut counts: Vec<CountEntry> = Vec::new();
        for r in props.iter() {
            let result = r.result.clone();
            let is_hazard = r.property.contract_kind() == ContractKind::Hazard;
            let is_option = r.property.contract_kind() == ContractKind::Option_;
            if let Some(origin) = r.property.origin() {
                // Combine only primitives from the same compound invocation.
                let key = (origin.name.clone(), origin.args.clone());
                if let Some(entry) = counts.iter_mut().find(|(_, o, h, opt, _, _)| {
                    o.as_ref() == Some(&key) && *h == is_hazard && *opt == is_option
                }) {
                    entry.4 = entry.4.clone().and(result);
                } else {
                    counts.push((None, Some(key), is_hazard, is_option, result, 1usize));
                }
            } else {
                if let Some(entry) = counts.iter_mut().find(|(k, o, h, opt, res, _)| {
                    *k == r.property.kind()
                        && o.is_none()
                        && *h == is_hazard
                        && *opt == is_option
                        && *res == result
                }) {
                    entry.5 += 1;
                } else {
                    counts.push((
                        r.property.kind(),
                        None,
                        is_hazard,
                        is_option,
                        result,
                        1usize,
                    ));
                }
            }
        }
        let n = counts.len();
        for (i, (kind, origin, is_hazard, is_option, result, count)) in counts.iter().enumerate() {
            let is_last = i + 1 == n;
            let conn = if n > 1 {
                if is_last { "└── " } else { "├── " }
            } else {
                ""
            };
            let name = if let Some((name, args)) = origin {
                let same_name_with_other_args = counts.iter().any(|(_, other, _, _, _, _)| {
                    other.as_ref().is_some_and(|(other_name, other_args)| {
                        other_name == name && other_args != args
                    })
                });
                if same_name_with_other_args {
                    format!("{}({})", name, args.join(", "))
                } else {
                    name.clone()
                }
            } else {
                match kind {
                    Some(PropertyKind::NonOverlapPrefix) => "NonOverlap".to_string(),
                    Some(k) => format!("{k:?}"),
                    None => "Or".to_string(),
                }
            };
            let tag = if *is_hazard {
                format!("[hazard] {name}")
            } else if *is_option {
                format!("[option] {name}")
            } else {
                name
            };
            let mut line = format!("          {conn}{tag} | {}", result.label());
            if *count > 1 {
                line.push_str(&format!(" (x{count})"));
            }
            if result.is_proved() {
                rap_info!(green, "{line}");
            } else {
                rap_warn!("{line}");
            }
        }
    }
}

/// Render an `IndexAccess { slice, index }` into `(slice_str, index_str)`,
/// stripping leading `&mut `/`&` from the slice display.
fn fmt_index_access<'tcx>(
    slice: &ContractExpr<'tcx>,
    index: &ContractExpr<'tcx>,
    tcx: TyCtxt<'tcx>,
    struct_def_id: Option<DefId>,
    fn_def_id: Option<DefId>,
) -> (String, String) {
    let mut s = display_expr_user_friendly(slice, tcx, struct_def_id, fn_def_id);
    s = s.strip_prefix("&mut ").unwrap_or(&s).to_string();
    s = s.strip_prefix("&").unwrap_or(&s).to_string();
    let i = display_expr_user_friendly(index, tcx, struct_def_id, fn_def_id);
    (s, i)
}
