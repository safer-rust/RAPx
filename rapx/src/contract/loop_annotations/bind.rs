//! Resolve clauses at the MIR loop head without changing path enumeration or VM facts.

use crate::compat::{MirTerminatorExt as _, attribute_to_string};
use crate::contract::{ContractExpr, ContractPlace, NumericPredicate, resolve};
use crate::def_ids::lang_api::{self, LangItem};
use itertools::Itertools;
use quote::ToTokens;
use rustc_hir::{ExprKind, HirId, LoopSource, MatchSource, Node, StmtKind, def_id::DefId};
use rustc_middle::{
    mir::{BasicBlock, Body, Local, SourceScope, TerminatorKind, VarDebugInfoContents},
    ty::{TyCtxt, TyKind},
};
use rustc_span::{DesugaringKind, Span};

#[derive(Clone, Debug)]
pub(crate) struct LoopAnnotation<'tcx> {
    pub span: Span,
    pub name: String,
    pub binding: Result<LoopBinding<'tcx>, String>,
}

#[derive(Clone, Debug)]
pub(crate) struct LoopBinding<'tcx> {
    pub header: BasicBlock,
    pub range: Option<RangeIndex>,
    pub text: String,
    pub predicates: Vec<NumericPredicate<'tcx>>,
}

#[derive(Clone, Debug)]
pub(crate) struct RangeIndex {
    pub name: String,
    pub iterator: Local,
    pub item: Local,
}

impl LoopBinding<'_> {
    /// Specialize only the array-length parameter selected by the target collector.
    /// Other generic parameters retain their original rustc indices.
    pub(crate) fn bind_length(&mut self, index: u32, length: usize) {
        for predicate in &mut self.predicates {
            for operand in [&mut predicate.lhs, &mut predicate.rhs] {
                if matches!(operand, ContractExpr::ConstParam { index: i, .. } if *i == index) {
                    *operand = ContractExpr::Const(length as u128);
                }
            }
        }
    }
}

/// Use the same MIR local numbers for the generic body and its substitutions.
pub(crate) fn collect<'tcx>(tcx: TyCtxt<'tcx>, def_id: DefId) -> Vec<LoopAnnotation<'tcx>> {
    let Some(local) = def_id.as_local() else {
        return Vec::new();
    };
    let owner = tcx.local_def_id_to_hir_id(local).owner;
    let mut annotations = Vec::new();
    for &(local_id, attrs) in tcx.hir_attr_map(owner).map.iter() {
        let id = HirId { owner, local_id };
        let expr = match tcx.hir_node(id) {
            Node::Stmt(stmt) if let StmtKind::Expr(e) | StmtKind::Semi(e) = stmt.kind => e,
            Node::Expr(e) => e,
            _ => continue,
        };
        for raw in attrs {
            if matches!(raw, rustc_attr_ir::Attribute::Parsed(_)) {
                continue;
            }
            let text = attribute_to_string(raw);
            let Some((name, clause)) = super::read_clause(&text) else {
                continue;
            };
            if tcx.hir_enclosing_body_owner(expr.hir_id) != local {
                continue;
            }
            // rustc may attach the same attribute to a statement and its expression.
            if id != expr.hir_id
                && tcx
                    .hir_attrs(expr.hir_id)
                    .iter()
                    .any(|a| attribute_to_string(a) == text)
            {
                continue;
            }
            let binding = clause
                .map_err(|e| e.to_string())
                .and_then(|terms| bind(tcx, def_id, expr, &terms));
            annotations.push(LoopAnnotation {
                span: expr.span,
                name,
                binding,
            });
        }
    }
    annotations
}

fn bind<'tcx>(
    tcx: TyCtxt<'tcx>,
    def_id: DefId,
    expr: &rustc_hir::Expr<'_>,
    terms: &[syn::ExprBinary],
) -> Result<LoopBinding<'tcx>, String> {
    let iterator_span = match expr.kind {
        ExprKind::Loop(_, _, LoopSource::While | LoopSource::Loop, _)
            if !expr.span.from_expansion() =>
        {
            None
        }
        ExprKind::DropTemps(inner)
            if let ExprKind::Match(_, [arm], MatchSource::ForLoopDesugar) = inner.kind
                && matches!(arm.body.kind, ExprKind::Loop(_, _, LoopSource::ForLoop, _)) =>
        {
            Some(arm.pat.span)
        }
        _ => return Err("expected a source while, loop or integer range for expression".into()),
    };
    if !tcx.is_mir_available(def_id) {
        return Err("no MIR available for loop".into());
    }
    let body = tcx.optimized_mir(def_id);
    let (header, scope) = loop_header(body, expr.span).ok_or("no unique MIR loop header")?;
    let range = iterator_span
        .map(|span| {
            range_index(tcx, body, expr.span, span, scope)
                .ok_or("expected a single binding over an integer Range")
        })
        .transpose()?;
    let operand = |term: &syn::Expr| -> Result<ContractExpr<'tcx>, String> {
        let term = super::unparen(term);
        let syn::Expr::Path(path) = term else {
            return super::integer_literal(term).map_err(|e| e.to_string());
        };
        if path.qself.is_some() {
            return Err("expected a name".into());
        }
        let name = path.path.get_ident().ok_or("expected a name")?.to_string();
        if let Some(index) = &range
            && index.name == name
        {
            // The standard Range has fields (start, end). Its item is not live at the head.
            return Ok(ContractExpr::Place(ContractPlace::local(
                index.iterator.as_usize(),
                vec![0],
            )));
        }
        if let Some(local) = visible_local(body, scope, &name)? {
            return Ok(ContractExpr::Place(ContractPlace::local(
                local.as_usize(),
                vec![],
            )));
        }
        if let Some(param @ ContractExpr::ConstParam { index, .. }) =
            resolve::parse_const_param(tcx, def_id, term)
        {
            let ty = tcx
                .type_of(tcx.generics_of(def_id).param_at(index as usize, tcx).def_id)
                .instantiate_identity()
                .skip_norm_wip();
            if ty.is_integral() {
                return Ok(param);
            }
        }
        Err(format!("cannot resolve integer `{name}` at the loop head"))
    };
    let mut predicates = Vec::with_capacity(terms.len());
    for term in terms {
        let op = resolve::comparison_op(&term.op).ok_or("expected comparison")?;
        predicates.push(NumericPredicate::new(
            operand(&term.left)?,
            op,
            operand(&term.right)?,
        ));
    }
    Ok(LoopBinding {
        header,
        range,
        predicates,
        text: terms
            .iter()
            .map(ToTokens::to_token_stream)
            .format(", ")
            .to_string(),
    })
}

/// rustc marks the jump to the loop head with the whole source loop's span.
/// Require a genuine backedge and reject ambiguous matches, including nested loops.
fn loop_header(body: &Body<'_>, span: Span) -> Option<(BasicBlock, SourceScope)> {
    let dominators = body.basic_blocks.dominators();
    body.basic_blocks
        .iter_enumerated()
        .filter_map(|(bb, data)| {
            let term = data.rapx_terminator();
            let TerminatorKind::Goto { target, .. } = term.kind else {
                return None;
            };
            let info = term.source_info;
            (info.span.lo() == span.lo()
                && info.span.hi() == span.hi()
                && dominators.is_reachable(bb)
                && dominators.dominates(target, bb))
            .then_some((target, info.scope))
        })
        .unique()
        .exactly_one()
        .ok()
}

/// Use declaration spans rather than the generated name "iter", which is shared
/// by every desugared for-loop, including nested ones.
fn range_index(
    tcx: TyCtxt<'_>,
    body: &Body<'_>,
    span: Span,
    iterator_span: Span,
    scope: SourceScope,
) -> Option<RangeIndex> {
    let vars = body.var_debug_info.iter().filter_map(|info| {
        let VarDebugInfoContents::Place(place) = info.value else {
            return None;
        };
        place.as_local().map(|local| (info, local))
    });
    let (_, iterator) = vars
        .clone()
        .filter(|(info, _)| {
            info.source_info.scope == scope && info.source_info.span == iterator_span
        })
        .exactly_one()
        .ok()?;
    let TyKind::Adt(adt, args) = body.local_decls[iterator].ty.kind() else {
        return None;
    };
    if !lang_api::matches(tcx, adt.did(), LangItem::Range) || !args.type_at(0).is_integral() {
        return None;
    }
    let (info, item) = vars
        .filter(|(info, _)| {
            let decl = info.source_info.span;
            span.lo() <= decl.lo() && decl.hi() <= iterator_span.lo()
        })
        .exactly_one()
        .ok()?;
    (body.local_decls[item].ty == args.type_at(0)).then(|| RangeIndex {
        name: info.name.to_string(),
        iterator,
        item,
    })
}

fn visible_local(body: &Body<'_>, scope: SourceScope, name: &str) -> Result<Option<Local>, String> {
    // Search outward, so an inner declaration shadows the outer one. Never
    // expose the compiler's synthetic iterator as a user variable.
    for scope in std::iter::successors(Some(scope), |s| body.source_scopes[*s].parent_scope) {
        let vars = body.var_debug_info.iter().filter(|info| {
            info.source_info.scope == scope
                && info.name.as_str() == name
                && !info.source_info.span.is_desugaring(DesugaringKind::ForLoop)
        });
        let Some(info) = vars
            .at_most_one()
            .map_err(|_| format!("ambiguous local `{name}`"))?
        else {
            continue;
        };
        if let VarDebugInfoContents::Place(place) = info.value
            && let Some(local) = place.as_local()
            && body.local_decls[local].ty.is_integral()
        {
            return Ok(Some(local));
        }
        return Err(format!("expected an integer local for `{name}`"));
    }
    Ok(None)
}
