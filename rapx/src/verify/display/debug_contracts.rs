//! Expanded contract display for `--debug-contracts`.

#[cfg(not(rapx_ty_kind_ref))]
use crate::compat::TyKindRef as _;
use crate::contract::loop_annotations;
use crate::contract::resolve::ReportNames;
use crate::contract::{PlaceBase, Property, PropertyKind};
use crate::target_filter::TargetFilter;
use itertools::Itertools;
use rustc_hir::def_id::DefId;
use rustc_middle::ty::{ConstKind, Mutability, TyKind};
use rustc_middle::{
    mir::{BasicBlock, Body},
    ty::TyCtxt,
};

use super::{
    dedup_compound_props, fmt_contract_expanded, fmt_ensures_clause, fmt_fn_path_with_generics,
    fmt_fn_with_params,
};
use crate::{
    compat::FxHashMap,
    util::name::short_fn_name,
    verify::{
        target::{FunctionAttempt, FunctionAttemptKind, FunctionTarget, VerifyTargetCollector},
        trait_ensurance::{MarkerTraitKind, TraitEnsurance, TraitEnsuranceKind},
    },
};

pub(in crate::verify) fn print_contracts_debug<'tcx>(
    tcx: TyCtxt<'tcx>,
    filter: TargetFilter<'_>,
    collector: &VerifyTargetCollector<'tcx>,
) {
    let loops = collect_loop_annotations(tcx, filter, collector);
    ContractDebugPrinter { tcx, loops }
        .print(&collector.function_attempts, &collector.trait_targets);
}

struct LoopDisplay {
    shape: String,
    details: Vec<String>,
}

/// Walk back from all back edges to this header. Dominance keeps an inner
/// loop separate from its enclosing loop and excludes unreachable predecessors.
fn loop_shape(body: &Body<'_>, header: BasicBlock) -> String {
    let predecessors = body.basic_blocks.predecessors();
    let dominators = body.basic_blocks.dominators();
    let mut blocks = std::collections::BTreeSet::from([header]);
    let mut pending = vec![header];
    while let Some(block) = pending.pop() {
        for &pred in &predecessors[block] {
            if dominators.is_reachable(pred)
                && dominators.dominates(header, pred)
                && blocks.insert(pred)
            {
                pending.push(pred);
            }
        }
    }
    let nodes = blocks.iter().map(|bb| bb.as_usize()).join(",");
    format!("{} ({nodes})", header.as_usize())
}

/// A loop can carry a source annotation even when its function has no verification target.
fn collect_loop_annotations<'tcx>(
    tcx: TyCtxt<'tcx>,
    filter: TargetFilter<'_>,
    collector: &VerifyTargetCollector<'tcx>,
) -> FxHashMap<DefId, Vec<LoopDisplay>> {
    let mut loops = FxHashMap::default();
    for owner in tcx.hir_crate_items(()).owners() {
        let def_id = owner.to_def_id();
        if !filter.matches(tcx, def_id) {
            continue;
        }
        let extra;
        let collected = match collector.contracts.cached_loops(def_id) {
            Some(cached) => cached,
            None => {
                extra = loop_annotations::collect(tcx, def_id);
                &extra
            }
        };
        for (span, name, error) in &collected.errors {
            let loc = tcx.sess.source_map().span_to_diagnostic_string(*span);
            rap_warn!("invalid loop annotation at {loc}: rapx::loops::{name}: {error}");
        }
        for (&header, clauses) in collected
            .by_header
            .iter()
            .sorted_by_key(|(_, c)| c[0].site.span.lo())
        {
            let body = tcx.optimized_mir(def_id);
            let mut details = Vec::new();
            for annotation in clauses {
                // Preserve the written ranges, @loop_entry snapshots and empty exits.
                let text = tcx
                    .sess
                    .source_map()
                    .span_to_snippet(annotation.site.span)
                    .map(|s| s.split_whitespace().join(" "))
                    .unwrap_or_else(|_| {
                        let name = match annotation.site.name {
                            loop_annotations::LoopAnnotationKind::Exit => "ensures".to_owned(),
                            kind => kind.to_string(),
                        };
                        let args = annotation
                            .properties
                            .iter()
                            .map(|p| p.display_for_report(&ReportNames(tcx, None, Some(def_id))))
                            .join(", ");
                        format!("#[rapx::loops::{name}({args})]")
                    });
                details.push(text);
            }
            loops
                .entry(def_id)
                .or_insert_with(Vec::new)
                .push(LoopDisplay {
                    shape: loop_shape(body, header),
                    details,
                });
        }
    }
    loops
}

struct ContractDebugPrinter<'tcx> {
    tcx: TyCtxt<'tcx>,
    loops: FxHashMap<DefId, Vec<LoopDisplay>>,
}

impl<'tcx> ContractDebugPrinter<'tcx> {
    fn print(mut self, attempts: &[FunctionAttempt<'tcx>], trait_targets: &[TraitEnsurance<'tcx>]) {
        rap_info!("{:=<1$}", "", 76);
        rap_info!("[rapx::debug-contracts] Expanded Contract Assertions");
        rap_info!("{:=<1$}", "", 76);
        rap_info!("");

        let mut struct_groups: FxHashMap<DefId, Vec<&FunctionTarget<'tcx>>> = FxHashMap::default();
        let mut free_targets: Vec<&FunctionTarget<'tcx>> = Vec::new();

        // Callee contracts are collected from the definition. Retain distinct
        // caller contracts when a type or length changes their meaning.
        let mut arrays = crate::compat::FxHashSet::default();
        for attempt in attempts {
            let target = &attempt.target;
            if matches!(
                attempt.kind,
                FunctionAttemptKind::SymbolicArrayLength { .. }
                    | FunctionAttemptKind::ArrayLength { .. }
            ) {
                let caller = self.caller_contracts(target).collect_vec();
                if !arrays.insert((target.def_id, caller)) {
                    continue;
                }
            }
            if let Some(sid) = target.owner_struct_def_id {
                struct_groups.entry(sid).or_default().push(target);
            } else {
                free_targets.push(target);
            }
        }

        let mut struct_ids: Vec<_> = struct_groups.keys().copied().collect();
        struct_ids.sort_by_key(|did| self.tcx.def_path_str(*did));

        for struct_def_id in struct_ids {
            let methods = &struct_groups[&struct_def_id];
            let struct_name = self.tcx.def_path_str(struct_def_id);

            let inv_target = methods.iter().find(|t| !t.invariants.is_empty());
            let have_invariants = inv_target.is_some();

            if have_invariants || methods.iter().any(|t| self.has_printable_contracts(t)) {
                rap_info!("{:=<1$}", "", 76);
                rap_info!("[rapx::debug-contracts] struct: {struct_name}");
                rap_info!("{:=<1$}", "", 76);
            }

            if let Some(tgt) = inv_target {
                rap_info!("  [Invariants]:");
                let invariants = dedup_compound_props(tgt.invariants.iter());
                let inv_count = invariants.len();
                for (ii, property) in invariants.iter().enumerate() {
                    let ibranch = if ii + 1 == inv_count { "`-" } else { "|-" };
                    let (call, meaning) = fmt_contract_expanded(
                        self.tcx,
                        property,
                        tgt.owner_struct_def_id,
                        Some(tgt.def_id),
                    );
                    self.print_contract_lines("  ", ibranch, &call, &meaning);
                }
                rap_info!("");
            }

            let mut printed = false;
            for (mi, target) in methods.iter().enumerate() {
                let is_last_method = mi + 1 == methods.len();
                let branch = if is_last_method { "`-" } else { "|-" };
                let cont = if is_last_method { "  " } else { "| " };
                if self.print_target_contracts(target, branch, cont) {
                    printed = true;
                }
            }
            if printed {
                rap_info!("{:=<1$}", "", 76);
                rap_info!("");
            }
        }

        for target in &free_targets {
            self.print_target_contracts(target, "- ", "  ");
        }

        // Annotated functions can have no verification attempt.
        for (&def_id, loops) in self
            .loops
            .iter()
            .sorted_by_key(|(id, _)| self.tcx.def_path_str(**id))
        {
            self.print_method_header(def_id, "- ", "  ");
            self.print_loops("  ", loops);
            rap_info!("");
        }

        let mut traits = trait_targets.iter().collect::<Vec<_>>();
        traits.sort_by_key(|t| self.tcx.def_path_str(t.def_id));
        for trait_target in traits {
            match &trait_target.kind {
                TraitEnsuranceKind::Unsafe(ensures) => {
                    let trait_path = self.tcx.def_path_str(trait_target.def_id);
                    rap_info!("{:=<1$}", "", 76);
                    rap_info!("[rapx::debug-contracts] unsafe trait: {trait_path}");
                    rap_info!("{:=<1$}", "", 76);
                    if let Some(self_ty) = trait_target.self_ty_def_id {
                        rap_info!("  impl for: {}", self.tcx.def_path_str(self_ty));
                    }
                    if ensures.is_empty() {
                        rap_info!("  ensures: <none>");
                    } else {
                        for (method_name, clauses) in ensures {
                            rap_info!("  fn {method_name}:");
                            for clause in clauses {
                                if let Some(span) = clause.site.span {
                                    rap_info!(
                                        "    declared at {}",
                                        self.tcx.sess.source_map().span_to_diagnostic_string(span)
                                    );
                                }
                                let (call, meaning) = fmt_ensures_clause(
                                    self.tcx,
                                    clause,
                                    trait_target.self_ty_def_id,
                                    Some(trait_target.def_id),
                                );
                                self.print_contract_lines("  ", "|-", &call, &meaning);
                            }
                        }
                    }
                    rap_info!("");
                }
                TraitEnsuranceKind::Marker(kind, obligations) => {
                    let name = match kind {
                        MarkerTraitKind::Send => "Send",
                        MarkerTraitKind::Sync => "Sync",
                    };
                    rap_info!("{:=<1$}", "", 76);
                    rap_info!("[rapx::debug-contracts] marker trait: {name}");
                    rap_info!("{:=<1$}", "", 76);
                    if let Some(self_ty) = trait_target.self_ty_def_id {
                        rap_info!("  impl for: {}", self.tcx.def_path_str(self_ty));
                    }
                    if obligations.is_empty() {
                        rap_info!("  obligations: <none>");
                    } else {
                        for property in obligations {
                            let (call, meaning) = fmt_contract_expanded(
                                self.tcx,
                                property,
                                trait_target.self_ty_def_id,
                                None,
                            );
                            self.print_contract_lines("  ", "|-", &call, &meaning);
                        }
                    }
                    rap_info!("");
                }
            }
        }
    }

    fn is_unsafe_fn(&self, def_id: DefId) -> bool {
        self.tcx.fn_sig(def_id).skip_binder().safety() == rustc_hir::Safety::Unsafe
    }

    fn caller_contracts<'a>(
        &self,
        target: &'a FunctionTarget<'tcx>,
    ) -> impl Iterator<Item = &'a Property<'tcx>> {
        let array = self.reference_array_return(target.def_id).is_some();
        target.caller_requires.iter().filter(move |p| {
            p.kind() != Some(PropertyKind::Unknown)
                && !(array
                    && matches!(
                        p.kind(),
                        Some(PropertyKind::Alive | PropertyKind::NonOverlap)
                    )
                    && p.target_place()
                        .is_some_and(|place| place.base == PlaceBase::Return))
        })
    }

    fn has_caller_contracts(&self, target: &FunctionTarget<'tcx>, is_unsafe_fn: bool) -> bool {
        is_unsafe_fn && self.caller_contracts(target).next().is_some()
    }

    fn reference_array_return(&self, def_id: DefId) -> Option<(rustc_span::Symbol, bool)> {
        let output = self.tcx.fn_sig(def_id).skip_binder().output().skip_binder();
        let TyKind::Array(element, length) = output.kind_ref() else {
            return None;
        };
        let ConstKind::Param(param) = length.kind() else {
            return None;
        };
        let TyKind::Ref(_, _, mutability) = element.kind_ref() else {
            return None;
        };
        Some((param.name, *mutability == Mutability::Mut))
    }

    fn has_printable_contracts(&self, target: &FunctionTarget<'tcx>) -> bool {
        let is_unsafe_fn = self.is_unsafe_fn(target.def_id);
        self.loops.contains_key(&target.def_id)
            || self.has_caller_contracts(target, is_unsafe_fn)
            || self.reference_array_return(target.def_id).is_some()
            || target.callee_requires.values().any(|c| {
                c.properties
                    .iter()
                    .any(|p| p.kind() != Some(PropertyKind::Unknown))
            })
    }

    fn print_contract_lines(&self, prefix: &str, branch: &str, call: &str, meaning: &str) {
        rap_info!("{prefix}{branch} {call}");
        let cont = if branch == "`-" { "  " } else { "| " };
        for line in meaning.lines() {
            rap_info!("{prefix}{cont} {line}");
        }
    }

    fn print_method_header(&self, def_id: DefId, branch: &str, cont: &str) {
        use rustc_hir::def::DefKind;
        if !matches!(self.tcx.def_kind(def_id), DefKind::Fn | DefKind::AssocFn) {
            rap_info!("{branch} {}", self.tcx.def_path_str(def_id));
            return;
        }
        let (arg_names_typed, ret_ty) = self.resolve_arg_names_with_types(def_id);
        let target_path = fmt_fn_path_with_generics(self.tcx, def_id);
        let short_name = short_fn_name(self.tcx, def_id);
        let fn_display = fmt_fn_with_params(&target_path, &arg_names_typed, ret_ty.as_deref());
        let header = format!("--- method: {short_name}");
        let dashes = 72usize.saturating_sub(header.len());
        rap_info!("{branch} {header} {}", "-".repeat(dashes));
        rap_info!("{cont}  {fn_display}");
    }

    fn print_loops(&self, cont: &str, loops: &[LoopDisplay]) {
        rap_info!("{cont}  [Loop Annotations]:");
        for (i, item) in loops.iter().enumerate() {
            let (branch, indent) = if i + 1 == loops.len() {
                ("`-", "  ")
            } else {
                ("|-", "| ")
            };
            rap_info!("{cont}  {branch} Loop {}", item.shape);
            for (j, detail) in item.details.iter().enumerate() {
                let child = if j + 1 == item.details.len() {
                    "`-"
                } else {
                    "|-"
                };
                let meaning = safety_tags::ir::loop_explanation(detail).unwrap_or_default();
                self.print_contract_lines(&format!("{cont}  {indent}"), child, detail, &meaning);
            }
        }
    }

    fn print_target_contracts(
        &mut self,
        target: &FunctionTarget<'tcx>,
        branch: &str,
        cont: &str,
    ) -> bool {
        let is_unsafe_fn = self.is_unsafe_fn(target.def_id);
        let has_caller = self.has_caller_contracts(target, is_unsafe_fn);
        let mut callee_ids: Vec<_> = target.callee_requires.keys().copied().collect();
        callee_ids.retain(|did| {
            target.callee_requires.get(did).is_some_and(|c| {
                c.properties
                    .iter()
                    .any(|p| p.kind() != Some(PropertyKind::Unknown))
            })
        });
        callee_ids.sort_by_key(|did| self.tcx.def_path_str(*did));
        let has_callees = !callee_ids.is_empty();

        let returned = self.reference_array_return(target.def_id);
        let loops = self.loops.remove(&target.def_id);
        if !has_caller && !has_callees && returned.is_none() && loops.is_none() {
            return false;
        }

        self.print_method_header(target.def_id, branch, cont);

        // Caller Contracts (only for unsafe functions)
        if has_caller {
            rap_info!("{cont}  [Caller Contracts]:");
            let caller_props = dedup_compound_props(self.caller_contracts(target));
            for (pi, property) in caller_props.iter().enumerate() {
                let is_last = pi + 1 == caller_props.len();
                let pbranch = if is_last { "`-" } else { "|-" };
                let (call, meaning) = fmt_contract_expanded(
                    self.tcx,
                    property,
                    target.owner_struct_def_id,
                    Some(target.def_id),
                );
                self.print_contract_lines(&format!("{cont}  "), pbranch, &call, &meaning);
            }
        }
        if let Some((length, exclusive)) = returned {
            rap_info!("{cont}  [Return Invariants]:");
            let branch = if exclusive { "|-" } else { "`-" };
            let prefix = format!("{cont}  ");
            let alive = PropertyKind::Alive.render_meaning(&["return[i]".into()]);
            self.print_contract_lines(
                &prefix,
                branch,
                &format!("Alive(return[i]) for i in 0..{length}"),
                &format!("forall i in 0..{length}: {alive}"),
            );
            if exclusive {
                self.print_contract_lines(
                    &prefix,
                    "`-",
                    "NonOverlap(return)",
                    &PropertyKind::NonOverlap.render_meaning(&["return".into()]),
                );
            }
        }

        // Callee Contracts (for each unsafe callee)
        if has_callees {
            rap_info!("{cont}  [Unsafe Callees]:");
            for (ci, &callee_id) in callee_ids.iter().enumerate() {
                let is_last_callee = ci + 1 == callee_ids.len();
                let cbranch = if is_last_callee { "`-" } else { "|-" };
                let ccont = if is_last_callee { "  " } else { "| " };
                let contracts = target.callee_requires.get(&callee_id).unwrap();
                let (callee_typed, callee_ret) = self.resolve_arg_names_with_types(callee_id);
                let callee_path = fmt_fn_path_with_generics(self.tcx, callee_id);
                rap_info!(
                    "{cont}  {cbranch} {}",
                    fmt_fn_with_params(&callee_path, &callee_typed, callee_ret.as_deref())
                );
                let props = dedup_compound_props(
                    contracts
                        .properties
                        .iter()
                        .filter(|p| p.kind() != Some(PropertyKind::Unknown)),
                );
                for (pi, property) in props.iter().enumerate() {
                    let is_last_prop = pi + 1 == props.len();
                    let pbranch = if is_last_prop { "`-" } else { "|-" };
                    let (call, meaning) =
                        fmt_contract_expanded(self.tcx, property, None, Some(callee_id));
                    self.print_contract_lines(
                        &format!("{cont}  {ccont}"),
                        pbranch,
                        &call,
                        &meaning,
                    );
                }
            }
        }

        if let Some(loops) = loops {
            self.print_loops(cont, &loops);
        }
        rap_info!("");
        true
    }

    fn resolve_arg_names_with_types(&self, def_id: DefId) -> (Vec<String>, Option<String>) {
        if !self.tcx.is_mir_available(def_id) {
            return (Vec::new(), None);
        }
        let body = self.tcx.optimized_mir(def_id);
        let args: Vec<String> = body
            .local_decls
            .iter()
            .enumerate()
            .skip(1)
            .take(body.arg_count)
            .map(|(i, decl)| {
                let span = decl.source_info.span;
                let name = self
                    .tcx
                    .sess
                    .source_map()
                    .span_to_snippet(span)
                    .unwrap_or_else(|_| format!("_{i}"));
                let ty = decl.ty.to_string();
                format!("{name}: {ty}")
            })
            .collect();
        let ret_ty = self.tcx.fn_sig(def_id).skip_binder().output().skip_binder();
        let ret_ty = if ret_ty.is_unit() {
            None
        } else {
            Some(ret_ty.to_string())
        };
        (args, ret_ty)
    }
}
