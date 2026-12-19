//! Check unread parameters across ordinary functions, trait implementations and callbacks.

use super::diagnostics::{redundant_reason, report_source_span};
use crate::analysis::dataflow::access::Access;
use crate::compat::{FxHashMap, FxHashSet};
use crate::target_filter::TargetFilter;
use crate::util::dashboard::Task;
use proc_macro2::{Delimiter, TokenStream, TokenTree};
use rustc_attr_ir::{Attribute, AttributeKind};
use rustc_hir::def::DefKind;
use rustc_hir::def_id::DefId;
use rustc_hir::intravisit::{self, Visitor};
use rustc_hir::{Expr, ExprKind, HirId, ItemKind, TraitFn, TraitItemKind, TyKind as HirTyKind};
use rustc_middle::ty::{AssocKind, Ty, TyCtxt, TyKind, TypeckResults};
use rustc_span::Span;

fn report_parameter(tcx: TyCtxt<'_>, index: usize, reason: &str, span: Span) {
    let title = format!("argument #{} {reason}", index + 1);
    report_source_span(tcx, &title, reason, span);
}

/// Whether a parameter that looks unused may be read in another `cfg` build.
fn cfg_sensitive_parameter(tcx: TyCtxt<'_>, def_id: DefId, index: usize) -> bool {
    if crate::compat::get_all_attrs(tcx, def_id)
        .iter()
        .any(|attr| {
            matches!(
                attr,
                Attribute::Parsed(AttributeKind::CfgTrace(..) | AttributeKind::CfgAttrTrace(..))
            )
        })
    {
        return true;
    }
    let Some(body) = tcx.hir_maybe_body_owned_by(def_id.expect_local()) else {
        return false;
    };
    let Some(name) = body
        .params
        .get(index)
        .and_then(|param| param.pat.simple_ident())
    else {
        return false;
    };
    let Ok(source) = tcx.sess.source_map().span_to_snippet(body.value.span) else {
        return true;
    };
    let Ok(tokens) = source.parse::<TokenStream>() else {
        return true;
    };
    fn contains_cfg(tokens: TokenStream) -> bool {
        let mut tokens = tokens.into_iter().peekable();
        while let Some(token) = tokens.next() {
            match token {
                TokenTree::Punct(punct) if punct.as_char() == '#' => {
                    if let Some(TokenTree::Group(group)) = tokens.peek()
                        && group.delimiter() == Delimiter::Bracket
                        && group.stream().into_iter().next().is_some_and(|first| {
                            matches!(first, TokenTree::Ident(name) if name == "cfg" || name == "cfg_attr")
                        })
                    {
                        return true;
                    }
                }
                TokenTree::Ident(name) if name == "cfg" => {
                    if matches!(tokens.peek(), Some(TokenTree::Punct(punct)) if punct.as_char() == '!') {
                        return true;
                    }
                }
                TokenTree::Group(group) if contains_cfg(group.stream()) => return true,
                _ => {}
            }
        }
        false
    }
    fn contains_ident(tokens: TokenStream, name: &str) -> bool {
        tokens.into_iter().any(|token| match token {
            TokenTree::Ident(ident) => ident == name,
            TokenTree::Group(group) => contains_ident(group.stream(), name),
            _ => false,
        })
    }
    contains_cfg(tokens.clone()) && contains_ident(tokens, name.name.as_str())
}

fn report_params(tcx: TyCtxt<'_>, def_id: DefId, args: &[Access]) -> usize {
    let mut found = 0;
    let body = tcx.hir_body_owned_by(def_id.expect_local());
    let has_self = matches!(
        tcx.opt_associated_item(def_id).map(|item| item.kind),
        Some(AssocKind::Fn { has_self: true, .. })
    );
    for (index, usage) in args.iter().enumerate() {
        if usage.read || (index == 0 && has_self) || cfg_sensitive_parameter(tcx, def_id, index) {
            continue;
        }
        if found == 0 {
            rap_warn!(
                "[deslopify] {} contains redundant parameters:",
                tcx.def_path_str(def_id)
            );
        }
        report_parameter(
            tcx,
            index,
            redundant_reason(*usage),
            body.params[index].span,
        );
        found += 1;
    }
    found
}

/// Report unused parameter positions only when every local impl of a private trait ignores them.
fn report_trait_params(
    tcx: TyCtxt<'_>,
    params: &FxHashMap<DefId, Vec<Access>>,
    filter: TargetFilter<'_>,
) -> usize {
    let mut methods: FxHashMap<DefId, (Vec<bool>, bool)> = FxHashMap::default();
    for local in tcx.iter_local_def_id() {
        let impl_id = local.to_def_id();
        if !matches!(tcx.def_kind(impl_id), DefKind::Impl { .. }) {
            continue;
        }
        let ItemKind::Impl(impl_block) = &tcx.hir_expect_item(local).kind else {
            continue;
        };
        if impl_block.of_trait.is_none() {
            continue;
        }
        let trait_id = tcx.impl_trait_id(impl_id);
        if !trait_id.is_local()
            || tcx
                .effective_visibilities(())
                .is_reachable(trait_id.expect_local())
        {
            continue;
        }
        let impl_items = tcx.associated_items(impl_id);
        for item in tcx.associated_items(trait_id).in_definition_order() {
            let AssocKind::Fn { .. } = item.kind else {
                continue;
            };
            let method_id = item.def_id;
            let selected = impl_items
                .in_definition_order()
                .find(|impl_item| impl_item.trait_item_def_id() == Some(method_id))
                .map_or(method_id, |impl_item| impl_item.def_id);
            let arg_count = tcx
                .fn_sig(method_id)
                .skip_binder()
                .inputs()
                .skip_binder()
                .len();
            let (read, complete) = methods
                .entry(method_id)
                .or_insert_with(|| (vec![false; arg_count], true));
            let Some(accesses) = params.get(&selected) else {
                *complete = false;
                continue;
            };
            if accesses.len() != read.len() {
                *complete = false;
                continue;
            }
            for (index, (seen, access)) in read.iter_mut().zip(accesses).enumerate() {
                *seen |= access.read || cfg_sensitive_parameter(tcx, selected, index);
            }
        }
    }

    let mut method_ids: Vec<_> = methods.keys().copied().collect();
    method_ids.sort_by_key(|did| tcx.def_path_str(*did));
    let mut found = 0;
    for method_id in method_ids {
        if !filter.matches(tcx, method_id)
            || tcx.def_span(method_id).from_expansion()
            || (0..methods[&method_id].0.len())
                .all(|index| cfg_sensitive_parameter(tcx, method_id, index))
        {
            continue;
        }
        let (read, complete) = &methods[&method_id];
        if !complete {
            continue;
        }
        let has_self = matches!(
            tcx.opt_associated_item(method_id).map(|item| item.kind),
            Some(AssocKind::Fn { has_self: true, .. })
        );
        let item = tcx.hir_expect_trait_item(method_id.expect_local());
        let TraitItemKind::Fn(sig, trait_fn) = item.kind else {
            continue;
        };
        let parameter_span = |index: usize| match trait_fn {
            TraitFn::Required(_) => sig.decl.inputs.get(index).map(|ty| ty.span),
            TraitFn::Provided(body_id) => tcx
                .hir_body(body_id)
                .params
                .get(index)
                .map(|param| param.span),
        };
        let mut reported = false;
        for (index, used) in read.iter().enumerate() {
            if *used || (index == 0 && has_self) {
                continue;
            }
            if !reported {
                rap_warn!(
                    "[deslopify] {} contains redundant parameters:",
                    tcx.def_path_str(method_id)
                );
                reported = true;
            }
            report_parameter(
                tcx,
                index,
                "is not used",
                parameter_span(index).unwrap_or(item.span),
            );
            found += 1;
        }
    }
    found
}

/// Find functions coerced to a function pointer, including registry entries.
#[derive(Default)]
struct CallbackUses<'tcx> {
    by_signature: FxHashMap<Ty<'tcx>, FxHashSet<DefId>>,
    value_uses: FxHashSet<DefId>,
    untyped_uses: FxHashSet<DefId>,
}

struct CallbackReferences<'tcx> {
    typeck: &'tcx TypeckResults<'tcx>,
    uses: CallbackUses<'tcx>,
    direct_calls: FxHashSet<HirId>,
}

impl<'tcx> Visitor<'tcx> for CallbackReferences<'tcx> {
    fn visit_expr(&mut self, expr: &'tcx Expr<'tcx>) {
        if let ExprKind::Call(callee, _) = &expr.kind {
            self.direct_calls.insert(callee.hir_id);
        }
        if let ExprKind::Path(path) = &expr.kind
            && let Some(did) = self.typeck.qpath_res(path, expr.hir_id).opt_def_id()
            && matches!(self.typeck.expr_ty(expr).kind(), TyKind::FnDef(..))
            && !self.direct_calls.contains(&expr.hir_id)
        {
            self.uses.value_uses.insert(did);
            let signature = self.typeck.expr_ty_adjusted(expr);
            if matches!(signature.kind(), TyKind::FnPtr(..)) {
                self.uses
                    .by_signature
                    .entry(signature)
                    .or_default()
                    .insert(did);
            } else {
                self.uses.untyped_uses.insert(did);
            }
        }
        intravisit::walk_expr(self, expr);
    }
}

fn callback_references<'tcx>(tcx: TyCtxt<'tcx>) -> CallbackUses<'tcx> {
    let mut all = CallbackUses::default();
    for owner in tcx.hir_body_owners() {
        let body = tcx.hir_body_owned_by(owner);
        let mut visitor = CallbackReferences {
            typeck: tcx.typeck_body(body.id()),
            uses: CallbackUses::default(),
            direct_calls: FxHashSet::default(),
        };
        visitor.visit_body(body);
        for (signature, functions) in visitor.uses.by_signature {
            all.by_signature
                .entry(signature)
                .or_default()
                .extend(functions);
        }
        all.value_uses.extend(visitor.uses.value_uses);
        all.untyped_uses.extend(visitor.uses.untyped_uses);
    }
    all
}

fn callback_signature_is_open<'tcx>(tcx: TyCtxt<'tcx>, signature: Ty<'tcx>) -> bool {
    tcx.iter_local_def_id().any(|local| {
        if matches!(tcx.def_kind(local), DefKind::Struct | DefKind::Union) {
            let adt = tcx.adt_def(local);
            if adt.non_enum_variant().fields.iter().any(|field| {
                tcx.effective_visibilities(())
                    .is_reachable(field.did.expect_local())
                    && tcx
                        .type_of(field.did)
                        .instantiate_identity()
                        .skip_norm_wip()
                        == signature
            }) {
                return true;
            }
        }
        if tcx.def_kind(local) == DefKind::Enum
            && tcx.effective_visibilities(()).is_reachable(local)
            && tcx.adt_def(local).variants().iter().any(|variant| {
                variant.fields.iter().any(|field| {
                    tcx.type_of(field.did)
                        .instantiate_identity()
                        .skip_norm_wip()
                        == signature
                })
            })
        {
            return true;
        }
        if !matches!(tcx.def_kind(local), DefKind::Fn | DefKind::AssocFn) {
            return false;
        }
        let sig = tcx.fn_sig(local).skip_binder();
        sig.inputs().skip_binder().iter().any(|ty| *ty == signature)
            || sig.output().skip_binder() == signature
    })
}

/// A private function pointer alias is reportable only when every known callback ignores the position.
fn report_callback_params<'tcx>(
    tcx: TyCtxt<'tcx>,
    params: &FxHashMap<DefId, Vec<Access>>,
    callbacks: &CallbackUses<'tcx>,
    filter: TargetFilter<'_>,
) -> usize {
    let mut found = 0;
    let mut aliases: Vec<_> = tcx
        .iter_local_def_id()
        .filter(|&local| tcx.def_kind(local) == DefKind::TyAlias)
        .collect();
    aliases.sort_by_key(|&local| tcx.def_path_str(local.to_def_id()));
    let mut seen_signatures = FxHashSet::default();
    for local in aliases {
        if tcx.effective_visibilities(()).is_reachable(local) {
            continue;
        }
        let alias = local.to_def_id();
        if !filter.matches(tcx, alias)
            || tcx.def_span(alias).from_expansion()
            || tcx.generics_of(alias).count() != 0
        {
            continue;
        }
        let signature = tcx.type_of(alias).instantiate_identity().skip_norm_wip();
        if !seen_signatures.insert(signature) || callback_signature_is_open(tcx, signature) {
            continue;
        }
        let Some(functions) = callbacks.by_signature.get(&signature) else {
            continue;
        };
        if functions
            .iter()
            .any(|did| !params.contains_key(did) || callbacks.untyped_uses.contains(did))
        {
            continue;
        }
        let count = tcx
            .fn_sig(*functions.iter().next().unwrap())
            .skip_binder()
            .inputs()
            .skip_binder()
            .len();
        if functions.iter().any(|did| params[did].len() != count) {
            continue;
        }
        let mut reported = false;
        let item = tcx.hir_expect_item(local);
        let ItemKind::TyAlias(_, _, ty) = item.kind else {
            continue;
        };
        let HirTyKind::FnPtr(fn_ty) = ty.kind else {
            continue;
        };
        for index in 0..count {
            if functions
                .iter()
                .any(|did| params[did][index].read || cfg_sensitive_parameter(tcx, *did, index))
            {
                continue;
            }
            if !reported {
                rap_warn!(
                    "[deslopify] {} contains redundant callback parameters:",
                    tcx.def_path_str(alias)
                );
                reported = true;
            }
            let span = fn_ty
                .decl
                .inputs
                .get(index)
                .map_or(item.span, |input| input.span);
            report_parameter(tcx, index, "is not used by any callback", span);
            found += 1;
        }
    }
    found
}

pub(super) fn report(
    tcx: TyCtxt<'_>,
    param_accesses: &FxHashMap<DefId, Vec<Access>>,
    filter: TargetFilter<'_>,
) -> usize {
    let mut param_count = 0;
    let callbacks = callback_references(tcx);
    let mut param_ids: Vec<_> = param_accesses.keys().copied().collect();
    param_ids.sort_by_key(|&did| tcx.def_path_str(did));
    for def_id in param_ids {
        let args = &param_accesses[&def_id];
        if !filter.matches(tcx, def_id)
            || tcx.def_span(def_id).from_expansion()
            || tcx
                .effective_visibilities(())
                .is_reachable(def_id.expect_local())
            || args.iter().all(|access| access.read)
            || callbacks.value_uses.contains(&def_id)
        {
            continue;
        }
        if tcx.opt_associated_item(def_id).is_some_and(|item| {
            item.trait_container(tcx).is_some() || item.trait_item_def_id().is_some()
        }) {
            continue;
        }
        let _task = Task::start(tcx, def_id, "checking parameters");
        param_count += report_params(tcx, def_id, args);
    }
    param_count += report_trait_params(tcx, param_accesses, filter);
    param_count += report_callback_params(tcx, param_accesses, &callbacks, filter);
    param_count
}
