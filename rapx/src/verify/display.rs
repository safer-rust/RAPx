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
use crate::contract::{BinOp, ContractExpr, ContractKind, Property, PropertyKind};

use super::{
    FunctionResults,
    report::{
        CheckResult, ExitKind, LoopContract, Obligation, PropertyCheckResult, Soundness,
        UnknownReason,
    },
    verdict::{Assessment, FunctionVerdict, Verdict},
};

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

// The internal WriteAccess kind is displayed as Writable.
const WRITABLE: &str = "Writable";

pub(super) fn fmt_checkpoint_property<'tcx>(
    property: &Property<'tcx>,
    names: &ReportNames<'tcx>,
) -> String {
    if property.kind().is_none() {
        return formula(property, names, usize::MAX);
    }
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
    let names = ReportNames(tcx, struct_def_id, fn_def_id);
    if property.kind().is_none() {
        return formula(property, &names, usize::MAX);
    }
    property.contract_call(&names)
}

/// Elide pointer defaults only in the displayed loop clause. An explicit
/// non-unit count keeps its element type so the extent is unambiguous.
pub(super) fn fmt_loop_contract<'tcx>(
    tcx: TyCtxt<'tcx>,
    def_id: DefId,
    property: &Property<'tcx>,
) -> String {
    use crate::contract::{ContractExpr as E, PropertyArg as A, PropertyKind as K};
    use crate::util::mir_utils;
    use rustc_middle::mir::Local;

    if property.origin().is_some() {
        return fmt_contract_call(tcx, property, None, Some(def_id));
    }
    let body = tcx.optimized_mir(def_id);
    let mut display = property.clone();
    safety_tags::ir::map_atoms(&mut display, &mut |atom| {
        // Loop binding expands ValidPtr directly, without compound origins.
        if atom.kind == K::Size
            && atom.origin.is_none()
            && let [A::Ty(ty), A::Expr(E::Const(0))] = atom.args.as_slice()
        {
            atom.origin = Some(safety_tags::ir::ContractOrigin {
                name: "ZST".into(),
                args: vec![ty.to_string()],
            });
        }
        if matches!(atom.kind, K::Allocated | K::InBound)
            && matches!(atom.args.as_slice(), [_, A::Ty(_), A::Expr(E::Const(1))])
        {
            atom.args.pop();
        }
        if matches!(atom.kind, K::Align | K::Typed | K::Allocated | K::InBound)
            && let [A::Expr(E::Place(place)), A::Ty(ty)] = atom.args.as_slice()
            && let Some(base) = place.local_base()
            && let Some(decl) = body.local_decls.get(Local::from_usize(base))
            && let Some(fields) = place.plain_field_path()
            && let Some(ptr) = mir_utils::projected_field_ty(tcx, decl.ty, &fields)
            && mir_utils::pointee_ty(ptr) == Some(*ty)
        {
            atom.args.pop();
        }
    });
    fmt_contract_call(tcx, &display, None, Some(def_id))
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

fn emit_checkpoints<'tcx>(tcx: TyCtxt<'tcx>, results: &[PropertyCheckResult<'tcx>]) {
    let mut checkpoints = IndexMap::new();
    let mut invariants = IndexMap::new();
    let mut postconditions = IndexMap::new();
    let mut loops = IndexMap::new();
    for row in results {
        let group = match &row.obligation {
            Obligation::Checkpoint(..) => &mut checkpoints,
            Obligation::Exit(ExitKind::Invariant) => &mut invariants,
            Obligation::Exit(ExitKind::Postcondition) => &mut postconditions,
            Obligation::Loop(_) => &mut loops,
        };
        // Cursor induction records the phase in path_desc. Group its
        // clauses under the header so they share the checkpoint renderer.
        let key = match &row.obligation {
            Obligation::Loop(LoopContract::Clause { phase: "", .. }) => None,
            obligation => Some(obligation),
        };
        group
            .entry((row.checkpoint_index, row.checkpoint, row.is_cleanup, key))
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
        for ((index, checkpoint, is_cleanup, _), rows) in groups {
            let obligation = &rows[0].obligation;
            let block = checkpoint.block;
            let unwind = if is_cleanup { " [unwind]" } else { "" };
            match obligation {
                Obligation::Checkpoint(name, _) => {
                    rap_info!("      unsafe checkpoint: {block:?}{unwind} -> {name} (#{index})")
                }
                Obligation::Exit(_) => rap_info!("      checkpoint {block:?}{unwind}:"),
                Obligation::Loop(LoopContract::Clause { phase: "", .. }) => {
                    rap_info!("      loop header {block:?}:")
                }
                Obligation::Loop(contract) => {
                    rap_info!("      loop contracts{}", contract.label(block))
                }
            }
            let function = match obligation {
                Obligation::Checkpoint(_, Some(callee)) => *callee,
                _ => checkpoint.caller,
            };
            emit_property_rows(&rows, &ReportNames::for_definition(tcx, function));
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
pub(super) fn emit_verify_summary<'tcx>(
    tcx: TyCtxt<'tcx>,
    target_path: &str,
    results: &FunctionResults<'tcx>,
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
                emit_checkpoints(tcx, &results.generic_failures);
            }
            emit_results_and_verdict(tcx, target_path, &results.results, assessment, summary);
        }
    }
    rap_info!("");
}

pub(super) fn emit_results_and_verdict<'tcx>(
    tcx: TyCtxt<'tcx>,
    target_path: &str,
    all_results: &[PropertyCheckResult<'tcx>],
    assessment: Assessment,
    summary: &mut VerificationSummary,
) {
    emit_checkpoints(tcx, all_results);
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
            } else if limits.assumed_loop_contract {
                rap_warn!("  result: UNKNOWN (unproved loop assumption)");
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

const PROVED_FORMULA_LIMIT: usize = 80;

fn fit_formula(result: &CheckResult, render: impl Fn(usize) -> String) -> String {
    let full = render(usize::MAX);
    if !result.is_proved() || full.chars().count() <= PROVED_FORMULA_LIMIT {
        return full;
    }
    let short = render(PROVED_FORMULA_LIMIT);
    if short.chars().count() <= PROVED_FORMULA_LIMIT {
        short
    } else {
        "...".into()
    }
}

/// Reserve space for the closing parenthesis and any omitted siblings.
/// Render whole terms so commas in types and expressions are never split.
fn formula_group<T>(
    tag: &str,
    parts: &[T],
    limit: usize,
    render: impl Fn(&T, usize) -> String,
) -> String {
    let mut text = format!("{tag}(");
    let mut remaining = limit.saturating_sub(tag.chars().count() + 2);
    for (index, part) in parts.iter().enumerate() {
        if index != 0 {
            text.push_str(", ");
            remaining = remaining.saturating_sub(2);
        }
        let reserve = if index + 1 < parts.len() {
            ", ...".len()
        } else {
            0
        };
        let available = remaining.saturating_sub(reserve);
        let term = render(part, available);
        let len = term.chars().count();
        if len > available {
            text.push_str("...");
            break;
        }
        text.push_str(&term);
        remaining -= len;
    }
    text.push(')');
    text
}

/// Render alternatives with their conjunctions intact, including nested roles.
fn formula<'tcx>(property: &Property<'tcx>, names: &ReportNames<'tcx>, limit: usize) -> String {
    if let Some(origin) = property.origin() {
        return if origin.args.is_empty() {
            origin.name.clone()
        } else {
            formula_group(&origin.name, &origin.args, limit, |arg, _| arg.clone())
        };
    }
    let (tag, parts) = match property {
        Property::Atom(atom) => {
            let args = property.report_args(|e| e.render(names), |arg| names.argument(arg));
            // A nested atom is one whole term. Only shorten its argument
            // list when the atom itself exceeds the full line budget.
            if atom.kind == PropertyKind::WriteAccess {
                return formula_group(WRITABLE, &args, limit, |arg, _| arg.clone());
            }
            if args.is_empty() {
                return format!("{:?}()", atom.kind);
            }
            let call = property.format_call(&args);
            if limit != usize::MAX && call.chars().count() > PROVED_FORMULA_LIMIT {
                return formula_group(&format!("{:?}", atom.kind), &args, limit, |arg, _| {
                    arg.clone()
                });
            }
            return call;
        }
        Property::And(and) => ("", &and.conjuncts),
        Property::Or(or) => ("any", &or.disjuncts),
    };
    let parts = dedup_compound_props(parts.iter());
    // A synthesized group may have only one surviving condition. Source
    // any(...) requires at least two alternatives.
    if let [only] = parts.as_slice()
        && only.contract_kind() == property.contract_kind()
    {
        return formula(only, names, limit);
    }
    formula_group(tag, &parts, limit, |child, available| {
        let (prefix, suffix) = match child.contract_kind() {
            ContractKind::Option_ => ("", ": Option"),
            ContractKind::Hazard => ("[hazard] ", ""),
            _ => ("", ""),
        };
        let call = formula(
            child,
            names,
            available.saturating_sub(prefix.len() + suffix.len()),
        );
        format!("{prefix}{call}{suffix}")
    })
}

/// Print the properties grouped by path, combining repeated report rows.
fn emit_property_rows<'tcx>(results: &[&PropertyCheckResult<'tcx>], names: &ReportNames<'tcx>) {
    let mut paths = IndexMap::new();
    for &row in results {
        paths
            .entry(row.path_desc.as_str())
            .or_insert_with(Vec::new)
            .push(row);
    }
    paths.sort_by_key(|desc, _| desc.matches(',').count());
    let induction = matches!(
        results[0].obligation,
        Obligation::Loop(LoopContract::Clause { phase: "", .. })
    );
    let invariant = matches!(results[0].obligation, Obligation::Exit(ExitKind::Invariant));
    // Only share a tree for identical proved obligations at one checkpoint.
    // Keep each diagnostic with its own path, even if the verdicts agree.
    let mut groups = IndexMap::new();
    for (desc, props) in paths {
        let share = (invariant || induction) && props.iter().all(|p| p.result.is_proved());
        let key = if share {
            Ok(props
                .iter()
                .map(|p| (&p.obligation, &p.property))
                .collect::<Vec<_>>())
        } else {
            Err(desc)
        };
        let (descriptions, _) = groups.entry(key).or_insert_with(|| (Vec::new(), props));
        descriptions.push(desc);
    }
    for (descriptions, props) in groups.into_values() {
        let verdict = props
            .iter()
            .filter_map(|r| r.required_soundness())
            .fold(Soundness::Sound, Soundness::join);
        if induction {
            rap_info!("        {} | {}:", descriptions.join(", "), verdict.label());
        } else {
            for path in descriptions {
                rap_info!("        path {path} | {}:", verdict.label());
            }
        }
        let mut counts: Vec<(&Property<'tcx>, CheckResult, usize)> = Vec::new();
        for row in props {
            let property = &row.property;
            // A compound call expands into several obligations. Combine their
            // verdicts, but count ordinary rows only for identical formulas.
            if let Some(origin) = property.origin() {
                if let Some((_, result, _)) = counts.iter_mut().find(|(other, _, _)| {
                    other.origin() == Some(origin)
                        && other.contract_kind() == property.contract_kind()
                }) {
                    *result = result.clone().and(row.result.clone());
                    continue;
                }
            } else if let Some((_, _, count)) = counts
                .iter_mut()
                .find(|(other, result, _)| *other == property && *result == row.result)
            {
                *count += 1;
                continue;
            }
            counts.push((property, row.result.clone(), 1));
        }
        let n = counts.len();
        for (i, (property, result, count)) in counts.iter().enumerate() {
            let conn = if n == 1 {
                ""
            } else if i + 1 == n {
                "└── "
            } else {
                "├── "
            };
            let ambiguous =
                counts
                    .iter()
                    .any(|(other, _, _)| match (other.origin(), property.origin()) {
                        (Some(a), Some(b)) => a.name == b.name && a.args != b.args,
                        (None, None) => {
                            other.kind() == property.kind() && other.args() != property.args()
                        }
                        _ => false,
                    });
            let detailed = || fit_formula(result, |limit| formula(property, names, limit));
            let name = match (property.origin(), property.kind()) {
                (Some(origin), _)
                    if !ambiguous
                        && origin.name != "any"
                        && (!invariant || verdict == Soundness::Sound) =>
                {
                    origin.name.clone()
                }
                (Some(_), _) | (_, None) => detailed(),
                (_, Some(_)) if ambiguous => detailed(),
                (_, Some(PropertyKind::LoopEntryRangeEq)) => "mem equality".to_string(),
                (_, Some(PropertyKind::WriteAccess)) => WRITABLE.to_string(),
                (_, Some(PropertyKind::NonOverlapPrefix)) => "NonOverlap".to_string(),
                (_, Some(kind)) => format!("{kind:?}"),
            };
            let tag = match property.contract_kind() {
                ContractKind::Hazard => format!("[hazard] {name}"),
                ContractKind::Option_ => format!("[option] {name}"),
                _ => name,
            };
            let mut line = format!("          {conn}{tag} | {}", result.label());
            if matches!(result, CheckResult::Unknown(UnknownReason::Unimplemented))
                && let Some(args) = safety_tags::spec::ValidNumArgs::from_property(property)
                && args.condition.iter().any(|pred| {
                    [&pred.lhs, &pred.rhs].into_iter().any(|expr| {
                        matches!(
                            expr,
                            ContractExpr::Binary {
                                op: BinOp::Rem | BinOp::Div,
                                ..
                            }
                        )
                    })
                })
            {
                line.push_str(" — check that the divisor is provably nonzero");
            }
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

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn only_long_proved_formulas_are_abbreviated() {
        let render = |result: CheckResult, size: usize| {
            let parts = ["字段".to_owned(), "x".repeat(size)];
            fit_formula(&result, |limit| {
                formula_group("any", &parts, limit, |arg, _| arg.clone())
            })
        };
        let exact = render(CheckResult::ProvedByRule, 71);
        assert_eq!(exact.chars().count(), 80);
        assert!(!exact.contains("..."));
        assert_eq!(render(CheckResult::ProvedBySmt, 72), "any(字段, ...)");
        for result in [
            CheckResult::Failed,
            CheckResult::Unknown(UnknownReason::UnsupportedProperty),
        ] {
            assert_eq!(render(result, 72), format!("any(字段, {})", "x".repeat(72)));
        }
    }
}
