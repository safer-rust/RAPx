//! Conservative local checks for code that has no observable use.

mod unsafe_code;

use crate::analysis::dataflow::access::{self, Access};
use crate::analysis::path::graph::{PathEnumerator, PathGraph};
use crate::cli::DeslopifyArgs;
use crate::compat::{FxHashMap, FxHashSet, MirTerminatorExt as _};
use crate::def_ids::type_ids;
use crate::limit::{
    DESLOPIFY_BOGUS_ENUMERATION_SECS, DESLOPIFY_BOGUS_PATH_LIMIT,
    DESLOPIFY_BOGUS_PREFIX_CACHE_LIMIT, DESLOPIFY_BOGUS_Z3_TIMEOUT_MS, TargetTimeBudget,
};
use crate::target_filter::TargetFilter;
use crate::util::dashboard::{Dashboard, Task};
use crate::util::span::{relative_pos_range, span_to_filename, span_to_line_number};
use crate::vm::{
    RelevantItem, VmExecutor,
    constructor_policy::ConstructorMirMode,
    outcome::ExecutionStatus,
    session::{CleanupPolicy, ExecutionPolicy, VmSession},
};
use annotate_snippets::{Level, Renderer, Snippet};
use proc_macro2::{Delimiter, TokenStream, TokenTree};
use rustc_ast::ast::{BinOpKind, LitKind, UnOp};
use rustc_attr_ir::{Attribute, AttributeKind};
use rustc_hir::{
    Expr, ExprKind, HirId, Item, ItemKind, Path as HirPath, TraitFn, TraitItemKind,
    TyKind as HirTyKind,
    def::{CtorOf, DefKind, Res},
    def_id::{DefId, LOCAL_CRATE},
    intravisit::{self, Visitor},
};
use rustc_middle::{
    hir::nested_filter,
    middle::codegen_fn_attrs::CodegenFnAttrFlags,
    mir::{BasicBlock, BinOp, Body, ConstValue, Operand, Rvalue, StatementKind, TerminatorKind},
    ty::{AssocKind, Ty, TyCtxt, TyKind, TypeckResults},
};
use rustc_span::{ExpnKind, MacroKind, Pos, Span, sym};
use std::path::Path;
use z3::{SatResult, Solver};

fn source_location(tcx: TyCtxt<'_>, span: Span) -> String {
    let pos = tcx.sess.source_map().lookup_char_pos(span.lo());
    format!("{}:{}", span_to_filename(span), pos.line)
}

fn redundant_reason(access: Access) -> &'static str {
    if access.written {
        "is written but never read"
    } else {
        "is not used"
    }
}

fn report_source_span(tcx: TyCtxt<'_>, title: &str, reason: &str, span: Span) {
    let source_map = tcx.sess.source_map();
    let line_number = span_to_line_number(span);
    let file = source_map.lookup_source_file(span.lo());
    let Some(source) = file.get_line(line_number - 1) else {
        rap_warn!("{title} ({})", source_location(tcx, span));
        return;
    };
    let start = (span.lo() - file.line_begin_pos(span.lo())).to_usize();
    let end = (start + (span.hi() - span.lo()).to_usize()).min(source.len());
    if start >= end {
        rap_warn!("{title} ({})", source_location(tcx, span));
        return;
    }
    let filename = span_to_filename(span);
    let snippet = Snippet::source(&source)
        .line_start(line_number)
        .origin(&filename)
        .annotation(Level::Warning.span(start..end).label(reason));
    rap_warn!(
        "{}",
        Renderer::styled().render(Level::Warning.title(&title).snippet(snippet))
    );
}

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

fn collect_fields(tcx: TyCtxt<'_>) -> FxHashMap<DefId, Vec<Access>> {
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

fn report_fields(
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

/// Collect struct references in item signatures and bodies, excluding an impl's own declaration.
struct StructReferences<'tcx> {
    tcx: TyCtxt<'tcx>,
    used: FxHashSet<DefId>,
    impl_self: Option<HirId>,
}

impl<'tcx> Visitor<'tcx> for StructReferences<'tcx> {
    type NestedFilter = nested_filter::OnlyBodies;

    fn maybe_tcx(&mut self) -> TyCtxt<'tcx> {
        self.tcx
    }

    fn visit_item(&mut self, item: &'tcx Item<'tcx>) {
        let previous = self.impl_self;
        self.impl_self = match &item.kind {
            ItemKind::Impl(impl_item) => Some(impl_item.self_ty.hir_id),
            _ => None,
        };
        intravisit::walk_item(self, item);
        self.impl_self = previous;
    }

    fn visit_path(&mut self, path: &HirPath<'tcx>, id: HirId) {
        if Some(id) != self.impl_self {
            match path.res {
                Res::Def(DefKind::Struct, did) => {
                    self.used.insert(did);
                }
                Res::Def(DefKind::Ctor(CtorOf::Struct, _), ctor) => {
                    if let Some(did) = self.tcx.opt_parent(ctor) {
                        self.used.insert(did);
                    }
                }
                Res::Def(DefKind::AssocFn | DefKind::AssocConst, did) => {
                    if let Some(impl_id) = self.tcx.inherent_impl_of_assoc(did)
                        && let TyKind::Adt(adt, _) = self
                            .tcx
                            .type_of(impl_id)
                            .instantiate_identity()
                            .skip_norm_wip()
                            .kind()
                    {
                        self.used.insert(adt.did());
                    }
                }
                _ => {}
            }
        }
        intravisit::walk_path(self, path);
    }
}

fn report_structs(tcx: TyCtxt<'_>, filter: TargetFilter<'_>) -> (usize, usize) {
    let mut references = StructReferences {
        tcx,
        used: FxHashSet::default(),
        impl_self: None,
    };
    tcx.hir_visit_all_item_likes_in_crate(&mut references);
    let mut defs: Vec<_> = tcx
        .iter_local_def_id()
        .filter(|&local| tcx.def_kind(local) == DefKind::Struct)
        .map(|local| local.to_def_id())
        .collect();
    defs.sort_by_key(|did| tcx.def_path_str(*did));
    let (mut unused, mut single_field) = (0, 0);
    for did in defs {
        if !filter.matches(tcx, did) || tcx.def_span(did).from_expansion() {
            continue;
        }
        let _task = Task::start(tcx, did, "checking struct");
        let adt = tcx.adt_def(did);
        if !references.used.contains(&did)
            && !tcx
                .effective_visibilities(())
                .is_reachable(did.expect_local())
        {
            let title = format!(
                "[deslopify] {} is an unused struct in this build",
                tcx.def_path_str(did)
            );
            report_source_span(tcx, &title, "unused struct", tcx.def_span(did));
            unused += 1;
            continue;
        }
        let fields = &adt.non_enum_variant().fields;
        let repr = adt.repr();
        if fields.len() != 1 || !repr.rust() || repr.packed() || repr.align.is_some() {
            continue;
        }
        let field = fields.iter().next().unwrap();
        if matches!(tcx.type_of(field.did).instantiate_identity().skip_norm_wip().kind(),
            TyKind::Adt(inner, _) if inner.is_phantom_data() || type_ids::is_phantom_pinned(inner.did()))
        {
            continue;
        }
        let title = format!(
            "[deslopify] {} has one field; review the wrapper",
            tcx.def_path_str(did)
        );
        report_source_span(
            tcx,
            &title,
            "single-field struct candidate",
            tcx.def_span(field.did),
        );
        single_field += 1;
    }
    (unused, single_field)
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

/// Collect function references, including calls through method syntax and function values.
struct FunctionReferences<'tcx> {
    typeck: &'tcx TypeckResults<'tcx>,
    used: FxHashSet<DefId>,
}

impl<'tcx> Visitor<'tcx> for FunctionReferences<'tcx> {
    fn visit_expr(&mut self, expr: &'tcx Expr<'tcx>) {
        let callee = match &expr.kind {
            ExprKind::Path(path) => self.typeck.qpath_res(path, expr.hir_id).opt_def_id(),
            ExprKind::MethodCall(..) => self.typeck.type_dependent_def_id(expr.hir_id),
            _ => None,
        };
        if let Some(callee) = callee {
            self.used.insert(callee);
        }
        intravisit::walk_expr(self, expr);
    }
}

/// Map each HIR body to the functions it references.
fn collect_function_references(tcx: TyCtxt<'_>) -> FxHashMap<DefId, FxHashSet<DefId>> {
    let mut references = FxHashMap::default();
    for owner in tcx.hir_body_owners() {
        let _task = Task::start(tcx, owner.to_def_id(), "collecting function references");
        let body = tcx.hir_body_owned_by(owner);
        let mut visitor = FunctionReferences {
            typeck: tcx.typeck_body(body.id()),
            used: FxHashSet::default(),
        };
        visitor.visit_body(body);
        // A nested closure or inline const runs only when its enclosing body runs.
        let mut root = owner.to_def_id();
        while !matches!(
            tcx.def_kind(root),
            DefKind::Fn
                | DefKind::AssocFn
                | DefKind::Const
                | DefKind::AssocConst
                | DefKind::Static { .. }
        ) {
            let Some(parent) = tcx.opt_parent(root) else {
                break;
            };
            root = parent;
        }
        references
            .entry(root)
            .or_insert_with(FxHashSet::default)
            .extend(visitor.used);
    }
    references
}

/// A function may be used by generated code, trait dispatch, or another crate.
fn externally_used_function(tcx: TyCtxt<'_>, def_id: DefId) -> bool {
    let local = def_id.expect_local();
    let entry = tcx.entry_fn(());
    let codegen = tcx.codegen_fn_attrs(def_id);
    #[cfg(rapx_foreign_item_symbol_alias_option)]
    let has_foreign_alias = codegen.foreign_item_symbol_alias.is_some();
    #[cfg(not(rapx_foreign_item_symbol_alias_option))]
    let has_foreign_alias = !codegen.foreign_item_symbol_aliases.is_empty();
    if entry.is_some_and(|(entry, _)| entry == def_id)
        || (entry.is_none() && tcx.effective_visibilities(()).is_reachable(local))
        || tcx.is_reachable_non_generic(def_id)
        || codegen.symbol_name.is_some()
        || codegen.linkage.is_some()
        || has_foreign_alias
        || codegen
            .flags
            .intersects(CodegenFnAttrFlags::USED_COMPILER | CodegenFnAttrFlags::USED_LINKER)
        || tcx.trait_impl_of_assoc(def_id).is_some()
        || tcx
            .opt_associated_item(def_id)
            .is_some_and(|item| item.trait_container(tcx).is_some())
    {
        return true;
    }
    crate::compat::get_all_attrs(tcx, def_id)
        .iter()
        .any(|attr| {
            crate::compat::attribute_path_matches(attr, &[sym::test])
                || crate::compat::attribute_path_matches(attr, &[sym::bench])
        })
}

fn report_unused_functions(tcx: TyCtxt<'_>, filter: TargetFilter<'_>) -> usize {
    let references = collect_function_references(tcx);
    let mut reachable = FxHashSet::default();
    let mut pending = Vec::new();
    // Non-function bodies and externally callable functions seed the reference graph.
    for (&owner, callees) in &references {
        if !matches!(tcx.def_kind(owner), DefKind::Fn | DefKind::AssocFn) {
            pending.extend(callees.iter().copied());
        }
    }
    for local in tcx.iter_local_def_id() {
        let did = local.to_def_id();
        if matches!(tcx.def_kind(did), DefKind::Fn | DefKind::AssocFn)
            && externally_used_function(tcx, did)
        {
            pending.push(did);
        }
    }
    while let Some(did) = pending.pop() {
        if reachable.insert(did) {
            pending.extend(references.get(&did).into_iter().flatten().copied());
        }
    }
    let out_dir = std::env::var_os("OUT_DIR");
    let mut candidates: Vec<_> = tcx
        .iter_local_def_id()
        .filter(|&local| matches!(tcx.def_kind(local), DefKind::Fn | DefKind::AssocFn))
        .map(|local| local.to_def_id())
        .filter(|&did| {
            tcx.hir_maybe_body_owned_by(did.expect_local()).is_some()
                && !tcx.def_span(did).is_dummy()
                && !tcx.def_span(did).from_expansion()
                && !out_dir.as_ref().is_some_and(|dir| {
                    Path::new(&span_to_filename(tcx.def_span(did))).starts_with(dir)
                })
                && filter.matches(tcx, did)
                && !reachable.contains(&did)
        })
        .collect();
    candidates.sort_by_key(|&did| tcx.def_path_str(did));
    for did in &candidates {
        let span = tcx.def_span(*did);
        let title = format!(
            "[deslopify] {} is an unused function in this build",
            tcx.def_path_str(*did)
        );
        report_source_span(tcx, &title, "unused function", span);
    }
    candidates.len()
}

fn block_items<'tcx>(
    def_id: DefId,
    body: &Body<'tcx>,
    block: usize,
    next: usize,
) -> Vec<RelevantItem<'tcx>> {
    let bb = BasicBlock::from_usize(block);
    let mut items = Vec::with_capacity(body.basic_blocks[bb].statements.len() + 1);
    for stmt_index in 0..body.basic_blocks[bb].statements.len() {
        items.push(RelevantItem::Statement {
            def_id,
            block: bb,
            global_block: None,
            stmt_index,
        });
    }
    items.push(RelevantItem::Terminator {
        def_id,
        block: bb,
        global_block: None,
        switch_succ: Some(BasicBlock::from_usize(next)),
    });
    items
}

/// Replay shared path prefixes once, stopping before the last block.
fn states_before_block<'tcx>(
    tcx: TyCtxt<'tcx>,
    def_id: DefId,
    body: &'tcx Body<'tcx>,
    path: &[usize],
    cache: &mut FxHashMap<Vec<usize>, Vec<VmExecutor<'tcx>>>,
) -> Vec<VmExecutor<'tcx>> {
    let cached_len = (1..=path.len())
        .rev()
        .find(|&len| cache.contains_key(&path[..len]));
    let (mut states, start) = if let Some(len) = cached_len {
        (cache[&path[..len]].clone(), len - 1)
    } else {
        let vm = VmSession::new(
            tcx,
            def_id,
            None,
            ExecutionPolicy {
                constructors: ConstructorMirMode::Expand,
                memory_events: false,
            },
        )
        .initial_state(&[]);
        let initial = vec![vm];
        cache.insert(path[..1].to_vec(), initial.clone());
        (initial, 0)
    };
    for index in start..path.len() - 1 {
        let items = block_items(def_id, body, path[index], path[index + 1]);
        states =
            VmExecutor::execute_items(states, &items, CleanupPolicy::RetainSelected).into_states();
        if cache.len() >= DESLOPIFY_BOGUS_PREFIX_CACHE_LIMIT {
            cache.clear();
        }
        cache.insert(path[..=index + 1].to_vec(), states.clone());
    }
    states
}

/// Prove a CFG edge infeasible under every enumerated prefix reaching its source.
fn edge_is_unreachable<'tcx>(
    tcx: TyCtxt<'tcx>,
    def_id: DefId,
    body: &'tcx Body<'tcx>,
    prefixes: &[Vec<usize>],
    from: usize,
    to: usize,
    cache: &mut FxHashMap<Vec<usize>, Vec<VmExecutor<'tcx>>>,
) -> bool {
    let mut examined = false;
    for path in prefixes {
        for (position, &block) in path.iter().enumerate() {
            if block != from {
                continue;
            }
            // Calls can expand into arbitrarily large VM traces; leave their edges unproved.
            if path[..=position].iter().any(|&bb| {
                matches!(
                    body.basic_blocks[BasicBlock::from_usize(bb)]
                        .rapx_terminator()
                        .kind,
                    TerminatorKind::Call { .. } | TerminatorKind::TailCall { .. }
                )
            }) {
                return false;
            }
            examined = true;
            let states = states_before_block(tcx, def_id, body, &path[..=position], cache);
            if states.is_empty() {
                return false;
            }
            let items = block_items(def_id, body, from, to);
            let outcome = VmExecutor::execute_items(states, &items, CleanupPolicy::RetainSelected);
            let states = outcome.states();
            // A macro-expanded branch may lose its value relation in the VM.
            let span = body.basic_blocks[BasicBlock::from_usize(from)]
                .rapx_terminator()
                .source_info
                .span;
            if states.is_empty() && span.from_expansion() {
                return false;
            }
            for state in states {
                let diagnostics = state.diagnostics();
                if state.execution_status() != ExecutionStatus::Complete
                    || !diagnostics.unsupported_effects().is_empty()
                    || !diagnostics.missing_mir().is_empty()
                {
                    return false;
                }
                let solver = Solver::new();
                state.assert_path_constraints(&solver);
                if crate::vm::solver::check(&solver) != SatResult::Unsat {
                    return false;
                }
            }
        }
    }
    examined
}

#[derive(Clone, Copy)]
enum Definition<'a, 'tcx> {
    Missing,
    Unique(&'a Rvalue<'tcx>),
    Invalid,
}

/// Index unique MIR assignments and reject locals whose address escapes or whose value changes.
fn constant_definitions<'a, 'tcx>(body: &'a Body<'tcx>) -> Option<Vec<Definition<'a, 'tcx>>> {
    let mut definitions = vec![Definition::Missing; body.local_decls.len()];
    for data in body.basic_blocks.iter() {
        for stmt in &data.statements {
            if let StatementKind::Assign(assign) = &stmt.kind {
                let (target, value) = &**assign;
                if let Rvalue::Ref(_, _, source) | Rvalue::RawPtr(_, source) = value {
                    definitions[source.local.as_usize()] = Definition::Invalid;
                }
                let slot = &mut definitions[target.local.as_usize()];
                let previous = std::mem::replace(slot, Definition::Invalid);
                if target.projection.is_empty() && matches!(previous, Definition::Missing) {
                    *slot = Definition::Unique(value);
                }
            }
        }
        match &data.rapx_terminator().kind {
            TerminatorKind::Call { destination, .. } => {
                definitions[destination.local.as_usize()] = Definition::Invalid
            }
            TerminatorKind::InlineAsm { .. } => return None,
            _ => {}
        }
    }
    Some(definitions)
}

/// Evaluate only MIR values whose unique, pure definition holds on every loop iteration.
fn constant_operand<'tcx>(
    tcx: TyCtxt<'tcx>,
    def_id: DefId,
    body: &Body<'tcx>,
    definitions: &[Definition<'_, 'tcx>],
    operand: &Operand<'tcx>,
    seen: &mut FxHashSet<usize>,
) -> Option<u128> {
    match operand {
        Operand::Constant(c) => {
            let env = crate::compat::typing_env_post_analysis(tcx, def_id);
            match c.const_.ty().kind() {
                TyKind::Bool => c.const_.try_eval_bool(tcx, env).map(u128::from),
                TyKind::Int(_) | TyKind::Uint(_) | TyKind::Char => c.const_.try_eval_bits(tcx, env),
                _ => None,
            }
        }
        Operand::Copy(place) | Operand::Move(place) if place.projection.is_empty() => {
            let local = place.local;
            if !matches!(
                body.local_decls[local].ty.kind(),
                TyKind::Bool | TyKind::Int(_) | TyKind::Uint(_) | TyKind::Char
            ) {
                return None;
            }
            if !seen.insert(local.as_usize()) {
                return None;
            }
            let Definition::Unique(value) = definitions.get(local.as_usize())? else {
                return None;
            };
            let result = match value {
                Rvalue::Use(source, ..) => {
                    constant_operand(tcx, def_id, body, definitions, source, seen)
                }
                Rvalue::BinaryOp(op, operands) if matches!(op, BinOp::Eq | BinOp::Ne) => {
                    let lhs = constant_operand(tcx, def_id, body, definitions, &operands.0, seen)?;
                    let rhs = constant_operand(tcx, def_id, body, definitions, &operands.1, seen)?;
                    Some(u128::from(if *op == BinOp::Eq {
                        lhs == rhs
                    } else {
                        lhs != rhs
                    }))
                }
                _ => None,
            };
            seen.remove(&local.as_usize());
            result
        }
        _ => None,
    }
}

fn constant_switch_target<'tcx>(
    tcx: TyCtxt<'tcx>,
    def_id: DefId,
    body: &Body<'tcx>,
    definitions: &[Definition<'_, 'tcx>],
    from: usize,
) -> Option<usize> {
    let TerminatorKind::SwitchInt { discr, targets } = &body.basic_blocks
        [BasicBlock::from_usize(from)]
    .rapx_terminator()
    .kind
    else {
        return None;
    };
    let value = constant_operand(
        tcx,
        def_id,
        body,
        definitions,
        discr,
        &mut FxHashSet::default(),
    )?;
    let target = targets
        .iter()
        .find_map(|(case, target)| (case == value).then_some(target))
        .unwrap_or_else(|| targets.otherwise());
    Some(target.as_usize())
}

fn cfg_bool(expr: &Expr<'_>) -> Option<bool> {
    match expr.kind {
        ExprKind::Lit(lit) => match lit.node {
            LitKind::Bool(value)
                if expr.span.macro_backtrace().any(|expansion| {
                    matches!(expansion.kind, ExpnKind::Macro(MacroKind::Bang, sym::cfg))
                }) =>
            {
                Some(value)
            }
            _ => None,
        },
        ExprKind::Unary(UnOp::Not, inner) => cfg_bool(inner).map(|value| !value),
        ExprKind::Binary(op, left, right) => {
            let lhs = cfg_bool(left);
            let rhs = cfg_bool(right);
            match op.node {
                BinOpKind::And if lhs == Some(false) || rhs == Some(false) => Some(false),
                BinOpKind::And if lhs == Some(true) && rhs == Some(true) => Some(true),
                BinOpKind::Or if lhs == Some(true) || rhs == Some(true) => Some(true),
                BinOpKind::Or if lhs == Some(false) && rhs == Some(false) => Some(false),
                _ => None,
            }
        }
        ExprKind::DropTemps(inner) => cfg_bool(inner),
        _ => None,
    }
}

#[derive(Default)]
struct InactiveCfgArms(Vec<Span>);

impl<'tcx> Visitor<'tcx> for InactiveCfgArms {
    fn visit_expr(&mut self, expr: &'tcx Expr<'tcx>) {
        if let ExprKind::Binary(op, left, right) = expr.kind
            && matches!(
                (op.node, cfg_bool(left)),
                (BinOpKind::And, Some(false)) | (BinOpKind::Or, Some(true))
            )
        {
            self.0.push(right.span);
        }
        if let ExprKind::If(condition, then, otherwise) = expr.kind
            && let Some(value) = cfg_bool(condition)
        {
            if value {
                if let Some(otherwise) = otherwise {
                    self.0.push(otherwise.span);
                }
            } else {
                self.0.push(then.span);
            }
        }
        if let ExprKind::Match(_, arms, _) = expr.kind {
            for arm in arms {
                if arm
                    .guard
                    .is_some_and(|guard| cfg_bool(guard) == Some(false))
                {
                    self.0.push(arm.body.span);
                }
            }
        }
        intravisit::walk_expr(self, expr);
    }
}

fn inactive_cfg_arms(tcx: TyCtxt<'_>, def_id: DefId) -> Vec<Span> {
    let body = tcx.hir_body_owned_by(def_id.expect_local());
    let mut visitor = InactiveCfgArms::default();
    visitor.visit_body(body);
    visitor.0
}

fn report_bogus(tcx: TyCtxt<'_>, def_id: DefId) -> usize {
    // Generic type-dependent values stay symbolic, so only universally impossible edges are reported.
    let body = tcx.optimized_mir(def_id);
    if !body.basic_blocks.iter().any(|data| {
        matches!(
            data.rapx_terminator().kind,
            TerminatorKind::SwitchInt { .. }
        )
    }) {
        return 0;
    }
    let mut graph = PathGraph::new(tcx, def_id);
    graph.conservative_origins = true;
    graph.find_scc();
    // VM proofs from bounded prefixes are excluded in and after loops.
    let mut loop_affected = FxHashSet::default();
    let mut pending = Vec::new();
    for block in &graph.cfg.blocks {
        if !block.scc.is_trivial() {
            pending.push(block.scc.enter);
            pending.extend(block.scc.nodes.iter().copied());
        }
    }
    while let Some(bb) = pending.pop() {
        if loop_affected.insert(bb) {
            pending.extend(graph.cfg.blocks[bb].next.iter().copied());
        }
    }
    let has_vm_candidate = body.basic_blocks.iter_enumerated().any(|(bb, data)| {
        matches!(
            data.rapx_terminator().kind,
            TerminatorKind::SwitchInt { .. }
        ) && !loop_affected.contains(&bb.as_usize())
    });
    let prefixes = if has_vm_candidate {
        let budget = TargetTimeBudget::new(DESLOPIFY_BOGUS_ENUMERATION_SECS);
        let tree = PathEnumerator::new(&graph)
            .with_path_limit(DESLOPIFY_BOGUS_PATH_LIMIT)
            .with_time_budget(Some(budget))
            .stop_on_truncation()
            .enumerate_paths_repeat(0);
        if tree.is_truncated() {
            if budget.expired() {
                rap_warn!(
                    "[deslopify] path enumeration timed out for {}; checking constant branches only",
                    tcx.def_path_str(def_id)
                );
            }
            Vec::new()
        } else {
            tree.to_vecs()
        }
    } else {
        Vec::new()
    };
    let mut reached = FxHashSet::default();
    for path in &prefixes {
        reached.extend(path.iter().copied());
    }

    crate::vm::solver::with_solver_context(Some(DESLOPIFY_BOGUS_Z3_TIMEOUT_MS), || {
        let mut prefix_cache = FxHashMap::default();
        let mut incoming = vec![Vec::new(); graph.cfg.blocks.len()];
        let mut impossible_edges = FxHashSet::default();
        let definitions = constant_definitions(body);
        for (from, block) in graph.cfg.blocks.iter().enumerate() {
            let constant_target = definitions
                .as_ref()
                .and_then(|defs| constant_switch_target(tcx, def_id, body, defs, from));
            for &to in &block.next {
                incoming[to].push(from);
                if !block.is_cleanup
                    && !graph.cfg.blocks[to].is_cleanup
                    && block.next.len() > 1
                    && (constant_target.is_some_and(|target| target != to)
                        || (!loop_affected.contains(&from)
                            && reached.contains(&from)
                            && edge_is_unreachable(
                                tcx,
                                def_id,
                                body,
                                &prefixes,
                                from,
                                to,
                                &mut prefix_cache,
                            )))
                {
                    impossible_edges.insert((from, to));
                }
            }
        }
        // Require an incoming edge before propagating unreachability; optimized MIR
        // may retain isolated blocks that have no corresponding source branch.
        let mut unreachable = FxHashSet::default();
        loop {
            let mut changed = false;
            for bb in 1..incoming.len() {
                if graph.cfg.blocks[bb].is_cleanup || unreachable.contains(&bb) {
                    continue;
                }
                if !incoming[bb].is_empty()
                    && incoming[bb].iter().all(|&from| {
                        unreachable.contains(&from) || impossible_edges.contains(&(from, bb))
                    })
                {
                    unreachable.insert(bb);
                    changed = true;
                }
            }
            if !changed {
                break;
            }
        }
        let mut blocks: Vec<_> = unreachable.into_iter().collect();
        blocks.sort_unstable();
        if blocks.is_empty() {
            return 0;
        }
        let inactive_cfg = inactive_cfg_arms(tcx, def_id);
        if inactive_cfg.is_empty() {
            return report_unreachable_blocks(tcx, def_id, body, &blocks);
        }
        let mut cfg_blocks: FxHashSet<_> = blocks
            .iter()
            .copied()
            .filter(|&bb| {
                block_source_span(tcx, body, bb).is_some_and(|span| {
                    inactive_cfg
                        .iter()
                        .any(|arm| arm.lo() <= span.lo() && span.hi() <= arm.hi())
                })
            })
            .collect();
        // Join blocks inherit the inactive arm when all their predecessors do.
        loop {
            let mut changed = false;
            for &bb in &blocks {
                if cfg_blocks.contains(&bb) {
                    continue;
                }
                let follows_cfg_arm = !incoming[bb].is_empty()
                    && incoming[bb].iter().all(|from| cfg_blocks.contains(from));
                if follows_cfg_arm {
                    cfg_blocks.insert(bb);
                    changed = true;
                }
            }
            if !changed {
                break;
            }
        }
        blocks.retain(|bb| !cfg_blocks.contains(bb));
        report_unreachable_blocks(tcx, def_id, body, &blocks)
    })
}

fn block_source_span(tcx: TyCtxt<'_>, body: &Body<'_>, bb: usize) -> Option<Span> {
    let data = &body.basic_blocks[BasicBlock::from_usize(bb)];
    if data.statements.is_empty()
        && matches!(data.rapx_terminator().kind, TerminatorKind::Unreachable)
    {
        return None;
    }
    let source_map = tcx.sess.source_map();
    let in_body = |span: Span| {
        span.lo() < span.hi() && span.lo() >= body.span.lo() && span.hi() <= body.span.hi()
    };
    let has_source = |span: Span| {
        in_body(span)
            && source_map
                .span_to_snippet(span)
                .is_ok_and(|code| code.chars().any(|c| c.is_alphanumeric()))
    };
    data.statements
        .iter()
        .rev()
        .map(|stmt| stmt.source_info.span)
        .find(|&span| has_source(span))
        .or_else(|| {
            has_source(data.rapx_terminator().source_info.span)
                .then_some(data.rapx_terminator().source_info.span)
        })
}

fn const_bool_expr(tcx: TyCtxt<'_>, expr: &Expr<'_>) -> Option<bool> {
    match expr.kind {
        ExprKind::Path(path) => {
            let did = tcx
                .typeck(expr.hir_id.owner.def_id)
                .qpath_res(&path, expr.hir_id)
                .opt_def_id()?;
            if tcx.def_kind(did) != DefKind::Const {
                return None;
            }
            let ConstValue::Scalar(value) = tcx.const_eval_poly(did).ok()? else {
                return None;
            };
            value.to_bool().discard_err()
        }
        ExprKind::Unary(UnOp::Not, inner) => const_bool_expr(tcx, inner).map(|value| !value),
        ExprKind::DropTemps(inner) => const_bool_expr(tcx, inner),
        _ => None,
    }
}

struct SourceBranches<'tcx> {
    tcx: TyCtxt<'tcx>,
    branches: Vec<(Span, bool)>,
}

impl<'tcx> Visitor<'tcx> for SourceBranches<'tcx> {
    fn visit_expr(&mut self, expr: &'tcx Expr<'tcx>) {
        match expr.kind {
            ExprKind::If(condition, then, otherwise) => {
                let condition = const_bool_expr(self.tcx, condition);
                self.branches.push((then.span, condition == Some(false)));
                if let Some(otherwise) = otherwise {
                    self.branches
                        .push((otherwise.span, condition == Some(true)));
                }
            }
            ExprKind::Match(_, arms, _) => self
                .branches
                .extend(arms.iter().map(|arm| (arm.body.span, false))),
            _ => {}
        }
        intravisit::walk_expr(self, expr);
    }
}

/// Report only MIR blocks that establish an unreachable source branch.
fn report_unreachable_blocks(
    tcx: TyCtxt<'_>,
    def_id: DefId,
    body: &Body<'_>,
    blocks: &[usize],
) -> usize {
    if blocks.is_empty() {
        return 0;
    }
    let source_map = tcx.sess.source_map();
    let Ok(source) = source_map.span_to_snippet(body.span) else {
        return 0;
    };
    let block_spans: Vec<_> = (0..body.basic_blocks.len())
        .map(|bb| block_source_span(tcx, body, bb))
        .collect();
    let unreachable: FxHashSet<_> = blocks.iter().copied().collect();
    let mut visitor = SourceBranches {
        tcx,
        branches: Vec::new(),
    };
    visitor.visit_body(tcx.hir_body_owned_by(def_id.expect_local()));
    visitor.branches.retain(|(branch, constant_dead)| {
        !branch.from_expansion()
            && branch.lo() >= body.span.lo()
            && branch.hi() <= body.span.hi()
            && block_spans.iter().enumerate().any(|(bb, span)| {
                unreachable.contains(&bb)
                    && span.is_some_and(|span| branch.lo() <= span.lo() && span.hi() <= branch.hi())
            })
            && (*constant_dead
                || !block_spans.iter().enumerate().any(|(bb, span)| {
                    !unreachable.contains(&bb)
                        && span.is_some_and(|span| {
                            branch.lo() <= span.lo() && span.hi() <= branch.hi()
                        })
                }))
    });
    visitor
        .branches
        .sort_by_key(|(span, _)| std::cmp::Reverse(span.hi() - span.lo()));
    let mut covered = FxHashSet::default();
    let mut annotations = Vec::new();
    for (branch, _) in visitor.branches {
        let branch_blocks: Vec<_> = blocks
            .iter()
            .copied()
            .filter(|&bb| {
                block_spans[bb]
                    .is_some_and(|span| branch.lo() <= span.lo() && span.hi() <= branch.hi())
            })
            .collect();
        if branch_blocks.iter().all(|bb| covered.contains(bb)) {
            continue;
        }
        covered.extend(branch_blocks);
        annotations.push(branch);
    }
    if annotations.is_empty() {
        return 0;
    }
    let filename = span_to_filename(body.span);
    let title = format!(
        "[deslopify] {} contains unreachable blocks",
        tcx.def_path_str(def_id)
    );
    let mut snippet = Snippet::source(&source)
        .line_start(span_to_line_number(body.span))
        .origin(&filename)
        .fold(true);
    for span in annotations {
        snippet = snippet.annotation(
            Level::Warning
                .span(relative_pos_range(body.span, span))
                .label("unreachable branch in this build"),
        );
    }
    rap_warn!(
        "{}",
        Renderer::styled().render(Level::Warning.title(&title).snippet(snippet))
    );
    covered.len()
}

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
    let mut fields = if fields_enabled {
        collect_fields(tcx)
    } else {
        FxHashMap::default()
    };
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
            if fields_enabled {
                for (did, accesses) in summary.fields {
                    if let Some(merged) = fields.get_mut(&did) {
                        for (target, access) in merged.iter_mut().zip(accesses) {
                            target.merge(access);
                        }
                    }
                }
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
            bogus_count += report_bogus(tcx, def_id);
        }
    }
    let mut param_count = 0;
    if params_enabled {
        if let Some(progress) = &progress {
            progress.set_phase("Checking parameter use");
        }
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
        param_count += report_trait_params(tcx, &param_accesses, filter);
        param_count += report_callback_params(tcx, &param_accesses, &callbacks, filter);
    }
    if let Some(progress) = &progress {
        progress.set_phase("Checking declarations and preparing findings");
    }
    let field_count = if fields_enabled {
        report_fields(tcx, &fields, filter)
    } else {
        0
    };
    let function_count = if functions_enabled {
        report_unused_functions(tcx, filter)
    } else {
        0
    };
    let (unused_structs, single_field_structs) = if args.structure {
        report_structs(tcx, filter)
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
