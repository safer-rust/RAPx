//! Rendering of contracts, function signatures, and verification results.
//!
//! Presentation-only helpers: contract calls,
//! function paths with generic bounds, and grouped result trees with verdicts.

use crate::contract::resolve::ReportNames;
mod result;

use indexmap::IndexMap;
use rustc_hir::def_id::DefId;
use rustc_middle::ty::{self, ClauseKind, TyCtxt};

use crate::compat::FxHashMap;
use crate::contract::{ContractKind, Property, PropertyKind};

use super::{
    FunctionResults,
    report::{
        CheckResult, ExitKind, LoopContract, Obligation, PropertyCheckResult, Soundness,
        UnknownReason,
    },
    verdict::{Assessment, FunctionVerdict, Verdict},
};

type CountEntry = (
    Option<PropertyKind>,
    Option<(String, Vec<String>)>,
    bool,
    bool,
    CheckResult,
    usize,
);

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

// safety-tags 0.11.6 calls this internal obligation WriteAccess.
const WRITABLE: &str = "Writable";

pub(super) fn fmt_checkpoint_property<'tcx>(
    property: &Property<'tcx>,
    names: &ReportNames<'tcx>,
) -> String {
    if property.kind() == Some(PropertyKind::WriteAccess) {
        let args = property.report_args(|e| e.render(names), |a| a.render(names));
        return format!("{WRITABLE}({})", args.join(", "));
    }
    property.display_for_report(names)
}

pub(crate) fn fmt_contract_call<'tcx>(
    tcx: TyCtxt<'tcx>,
    property: &Property<'tcx>,
    struct_def_id: Option<DefId>,
    fn_def_id: Option<DefId>,
) -> String {
    property.contract_call(&ReportNames(tcx, struct_def_id, fn_def_id))
}

/// Render an `ensures` clause as `Q`, or `Q if P` when it is conditional.
pub(crate) fn fmt_ensures_clause<'tcx>(
    tcx: TyCtxt<'tcx>,
    clause: &crate::contract::registry::EnsuresClause<'tcx>,
    struct_def_id: Option<DefId>,
    fn_def_id: Option<DefId>,
) -> String {
    let render = |properties: &[Property<'tcx>]| {
        dedup_compound_props(properties.iter())
            .into_iter()
            .map(|property| fmt_contract_call(tcx, property, struct_def_id, fn_def_id))
            .collect::<Vec<_>>()
            .join(" && ")
    };
    let call = render(&clause.properties);
    if clause.has_entry_premise() {
        format!("{call} if {}", render(&clause.site.premise))
    } else {
        call
    }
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

impl LoopContract {
    fn label(&self, block: rustc_middle::mir::BasicBlock) -> String {
        match self {
            Self::Annotation(kind) => format!("({kind} annotation)"),
            Self::Clause { phase: "", clause } => format!("({block:?}) {clause}"),
            Self::Clause { phase, clause } => format!("({block:?}, {phase}) {clause}"),
        }
    }
}

fn emit_checkpoints(results: &[PropertyCheckResult<'_>]) {
    let mut checkpoints = IndexMap::new();
    let mut invariants = IndexMap::new();
    let mut postconditions = IndexMap::new();
    let mut loops = IndexMap::new();
    for row in results {
        let group = match &row.obligation {
            Obligation::Checkpoint(_) => &mut checkpoints,
            Obligation::Exit(ExitKind::Invariant) => &mut invariants,
            Obligation::Exit(ExitKind::Postcondition) => &mut postconditions,
            Obligation::Loop(_) => &mut loops,
        };
        group
            .entry((
                row.checkpoint_index,
                row.checkpoint,
                row.is_cleanup,
                &row.obligation,
            ))
            .or_insert_with(Vec::new)
            .push(row);
    }
    for (title, groups) in [
        ("unsafe checkpoints", checkpoints),
        ("invariants", invariants),
        ("postconditions", postconditions),
        ("loop contracts", loops),
    ] {
        if groups.is_empty() {
            continue;
        }
        rap_info!("  --- {title} ---");
        for ((index, checkpoint, is_cleanup, obligation), rows) in groups {
            let block = checkpoint.block;
            let unwind = if is_cleanup { " [unwind]" } else { "" };
            match obligation {
                Obligation::Checkpoint(name) => {
                    rap_info!("      unsafe checkpoint: {block:?}{unwind} -> {name} (#{index})")
                }
                Obligation::Exit(_) => rap_info!("      checkpoint {block:?}{unwind}:"),
                Obligation::Loop(LoopContract::Clause { phase: "", clause }) => {
                    rap_info!("      {clause} at {block:?}");
                    for row in rows {
                        rap_info!("        {:<11} | {}", row.path_desc, row.result.label());
                    }
                    continue;
                }
                Obligation::Loop(contract) => {
                    rap_info!("      loop contracts{}", contract.label(block))
                }
            }
            emit_property_rows(&rows);
        }
    }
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
pub(super) fn emit_verify_summary(
    target_path: &str,
    results: &FunctionResults<'_>,
    verdict: FunctionVerdict,
    summary: &mut VerificationSummary,
) {
    rap_info!("============================================================");
    rap_info!("[rapx::verify] function: {target_path}");
    rap_info!("============================================================");
    match verdict {
        FunctionVerdict::MissingContract => {
            summary.unknown += 1;
            rap_warn!("  result: UNKNOWN (missing target safety contract)");
        }
        FunctionVerdict::NoProperties => {
            summary.sound += 1;
            rap_info!("  result: SOUND (no properties to check)");
        }
        FunctionVerdict::Checked(assessment) => {
            if !results.generic_failures.is_empty() {
                rap_warn!("  --- failures recorded before the generic attempt timed out ---");
                rap_warn!("  These findings are unconfirmed for concrete instances.");
                emit_checkpoints(&results.generic_failures);
            }
            emit_results_and_verdict(target_path, &results.results, assessment, summary);
        }
    }
    rap_info!("");
}

pub(super) fn emit_results_and_verdict(
    target_path: &str,
    all_results: &[PropertyCheckResult<'_>],
    assessment: Assessment,
    summary: &mut VerificationSummary,
) {
    emit_checkpoints(all_results);
    let limits = assessment.limits;
    let mut unproved = IndexMap::new();
    for result in all_results {
        let Obligation::Loop(contract) = &result.obligation else {
            continue;
        };
        if result
            .required_soundness()
            .is_none_or(|status| status == Soundness::Sound)
        {
            continue;
        }
        let contract = contract.label(result.checkpoint.block);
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
    let loop_proof = match assessment.loop_proof {
        Some(Soundness::Failed) => "UNSOUND",
        Some(Soundness::Unknown) => "UNKNOWN",
        Some(Soundness::Sound) => "SOUND",
        None => "not reported",
    };
    if assessment.mixed {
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
            summary.loops.push(format!("  {contract}: {reason}{times}"));
        }
    }
    summary.timed_out += usize::from(limits.timed_out);
    match assessment.verdict {
        Verdict::Sound => {
            summary.sound += 1;
            rap_info!(green, "  result: SOUND");
        }
        Verdict::LikelySound => {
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
            let limits = labels.join(", ");
            summary.limited.push(format!("{target_path} ({limits})"));
            rap_warn!("  result: LIKELY SOUND (with {limits})");
        }
        Verdict::Unsound { failed, unknown } => {
            summary.unsound += 1;
            rap_warn!("  result: UNSOUND ({failed} failed, {unknown} unknown)");
            if limits.timed_out {
                rap_warn!("  verification incomplete: target timeout");
            }
        }
        Verdict::Unknown { unproved } => {
            summary.unknown += 1;
            if limits.timed_out {
                rap_warn!("  result: UNKNOWN (target timeout, {unproved} unproved)");
            } else {
                rap_warn!("  result: UNKNOWN ({unproved} unproved)");
            }
        }
    }

    let mut unsupported = Vec::new();
    let mut categories = std::collections::BTreeMap::<&str, usize>::new();
    for item in all_results {
        if let CheckResult::Unknown(reason) = &item.result {
            reason.unsupported_details(&mut unsupported);
            let mut item_categories = Vec::new();
            reason.categories(&mut item_categories);
            item_categories.sort_unstable();
            item_categories.dedup();
            for category in item_categories {
                *categories.entry(category).or_default() += 1;
            }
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
            .filter_map(|r| r.required_soundness())
            .fold(Soundness::Sound, Soundness::join);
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
                    Some(PropertyKind::LoopEntryRangeEq) => "mem equality".to_string(),
                    Some(PropertyKind::WriteAccess) => WRITABLE.to_string(),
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

/// Shared by target inspection and trait verification.
pub(super) fn emit_trait_contract(
    tcx: TyCtxt<'_>,
    target: &super::trait_ensurance::TraitEnsurance<'_>,
    has_methods: bool,
) -> Vec<DefId> {
    if let Some(ty) = target.self_ty_def_id {
        rap_info!("  impl for: {}", tcx.def_path_str(ty));
    } else {
        rap_info!("  impl: {}", tcx.def_path_str(target.impl_def_id));
    }
    let inherited = crate::contract::registry::inherited_snapshots(tcx, target.def_id);
    if !has_methods && inherited.is_empty() {
        rap_info!("  ensures: <none>");
    } else {
        rap_info!("  ensures (implementor must satisfy):");
    }
    inherited
}

pub(super) fn emit_snapshot(tcx: TyCtxt<'_>, method: DefId) {
    rap_info!(
        "    fn {}: return = mem(self)@fn_entry",
        tcx.def_path_str(method)
    );
}

pub(super) fn emit_trait_method<'tcx>(
    tcx: TyCtxt<'tcx>,
    name: impl std::fmt::Display,
    clauses: &[crate::contract::registry::EnsuresClause<'tcx>],
    owner: Option<DefId>,
    method: Option<DefId>,
) {
    rap_info!("    fn {name}:");
    for clause in clauses {
        let call = fmt_ensures_clause(tcx, clause, owner, method);
        rap_info!("      - {call}");
    }
}

impl VerificationSummary {
    pub(super) fn emit_trait_result(&mut self, result: Result<(), &'static str>) {
        match result {
            Ok(()) => {
                self.sound += 1;
                rap_info!("      result: SOUND");
            }
            Err(reason) => {
                self.unknown += 1;
                rap_warn!("      result: UNKNOWN ({reason})");
            }
        }
    }
}
