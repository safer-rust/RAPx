//! Resolve clauses at the MIR loop head without changing path enumeration or VM facts.

use super::{LoopAnnotation, LoopAnnotationKind, LoopAnnotations};
use crate::compat::{FxHashMap, MirTerminatorExt as _, attribute_to_string, tool_attribute_span};
use crate::contract::{
    ContractExpr, ContractPlace, NumericPredicate, Property, PropertyArg, PropertyKind, resolve,
};
use crate::def_ids::{
    diagnostic_api,
    lang_api::{self, LangItem},
};
use itertools::Itertools;
use rustc_hir::{
    ExprKind, HirId, LoopSource, MatchSource, Node, Pat, PatKind, StmtKind, def_id::DefId,
};
use rustc_middle::{
    mir::{BasicBlock, Body, Local, SourceScope, TerminatorKind, VarDebugInfoContents},
    ty::{TyCtxt, TyKind},
};
use rustc_span::{DesugaringKind, Span, Symbol};
use syn::Expr;

/// Per-function collector cache. Only the bound properties are cloned into targets.
#[derive(Default)]
pub(crate) struct CollectedLoops<'tcx> {
    pub by_header: LoopAnnotations<'tcx>,
    pub errors: Vec<(Span, LoopAnnotationKind, String)>,
    pub indices: FxHashMap<BasicBlock, LoopIndex>,
}

/// The iterator field that supplies a named index at the loop head.
pub(crate) struct LoopIndex {
    pub name: Symbol,
    pub iterator: Local,
    pub field: usize,
    pub field_name: Symbol,
}

struct LoopHead<'hir> {
    header: BasicBlock,
    scope: SourceScope,
    loop_id: HirId,
    source_span: Span,
    pattern: Option<&'hir Pat<'hir>>,
    loop_span: Option<Span>,
    index: Option<LoopIndex>,
}

/// Resolve one source loop once, regardless of its number of attributes or instances.
pub(crate) fn collect<'tcx>(tcx: TyCtxt<'tcx>, def_id: DefId) -> CollectedLoops<'tcx> {
    let mut result = CollectedLoops::default();
    let Some(local) = def_id.as_local() else {
        return result;
    };
    let owner = tcx.local_def_id_to_hir_id(local).owner;
    let mut loops = FxHashMap::default();
    let mut breaks = FxHashMap::<HirId, Vec<_>>::default();
    for &(local_id, attrs) in tcx.hir_attr_map(owner).map.iter() {
        let id = HirId { owner, local_id };
        let expr = match tcx.hir_node(id) {
            Node::Stmt(stmt) if let StmtKind::Expr(e) | StmtKind::Semi(e) = stmt.kind => e,
            Node::Expr(e) => e,
            _ => continue,
        };
        if tcx.hir_enclosing_body_owner(expr.hir_id) != local {
            continue;
        }
        for raw in attrs {
            let Some(span) = tool_attribute_span(raw) else {
                continue;
            };
            let text = attribute_to_string(raw);
            // rustc can expose the same attribute on the statement and its expression.
            if id != expr.hir_id
                && tcx.hir_attrs(expr.hir_id).iter().any(|other| {
                    tool_attribute_span(other) == Some(span) && attribute_to_string(other) == text
                })
            {
                continue;
            }
            let Some((name, clause)) = super::read_clause(&text) else {
                continue;
            };
            match clause {
                Ok(terms) if name == LoopAnnotationKind::EnsuresExit => {
                    if let ExprKind::Break(destination, value) = expr.kind
                        && let Ok(target) = destination.target_id
                    {
                        breaks.entry(target).or_default().push((
                            span,
                            expr.span,
                            value.map_or(expr.span, |value| value.span),
                            terms,
                        ));
                    } else {
                        result
                            .errors
                            .push((span, name, "expected a break expression".into()));
                    }
                }
                Ok(terms) => loops
                    .entry(expr.hir_id)
                    .or_insert_with(|| (expr, Vec::new()))
                    .1
                    .push((span, name, terms)),
                Err(err) => result.errors.push((span, name, err.to_string())),
            }
        }
    }

    let mut heads = FxHashMap::default();
    for (expr, clauses) in loops.into_values() {
        match resolve_head(tcx, def_id, expr) {
            Ok(head) => {
                heads
                    .entry(head.header)
                    .or_insert_with(Vec::new)
                    .push((head, clauses));
            }
            Err(err) => {
                for (span, name, _) in clauses {
                    result.errors.push((span, name, err.clone()));
                }
            }
        }
    }

    for (header, sources) in heads {
        // Optimizations may collapse source loops. Never conjoin unrelated annotations.
        let (head, mut clauses) = match sources.into_iter().exactly_one() {
            Ok(source) => source,
            Err(conflicts) => {
                for (_, clauses) in conflicts {
                    for (span, name, _) in clauses {
                        result.errors.push((
                            span,
                            name,
                            "ambiguous source loops for MIR header".into(),
                        ));
                    }
                }
                continue;
            }
        };
        let body = tcx.optimized_mir(def_id);
        clauses.sort_by_key(|(span, ..)| span.lo());
        let per_exit = clauses
            .iter()
            .any(|(_, kind, _)| *kind == LoopAnnotationKind::EnsuresExits);
        let loop_span = if per_exit {
            Some(head.source_span)
        } else {
            head.loop_span
        };
        for (span, name, terms) in clauses {
            match bind(tcx, def_id, body, &head, &terms, None) {
                Ok(properties) => {
                    result
                        .by_header
                        .entry(header)
                        .or_default()
                        .push(LoopAnnotation {
                            span,
                            name,
                            loop_span,
                            break_span: None,
                            properties,
                        })
                }
                Err(err) => result.errors.push((span, name, err)),
            }
        }
        if per_exit && let Some(mut exits) = breaks.remove(&head.loop_id) {
            exits.sort_by_key(|(span, ..)| span.lo());
            for (span, break_span, value_span, terms) in exits {
                let name = LoopAnnotationKind::EnsuresExit;
                let scope = body
                    .basic_blocks
                    .iter()
                    .find_map(|block| {
                        block
                            .statements
                            .iter()
                            .map(|stmt| stmt.source_info)
                            .chain([block.rapx_terminator().source_info])
                            .find(|info| break_span.contains(info.span.source_callsite()))
                            .map(|info| info.scope)
                    })
                    .unwrap_or(head.scope);
                match bind(tcx, def_id, body, &head, &terms, Some(scope)) {
                    Ok(properties) => {
                        result
                            .by_header
                            .entry(header)
                            .or_default()
                            .push(LoopAnnotation {
                                span,
                                name,
                                loop_span,
                                break_span: Some(value_span),
                                properties,
                            })
                    }
                    Err(err) => result.errors.push((span, name, err)),
                }
            }
        }
        if let Some(index) = head.index {
            result.indices.insert(header, index);
        }
    }
    for (span, ..) in breaks.into_values().flatten() {
        result.errors.push((
            span,
            LoopAnnotationKind::EnsuresExit,
            "the target loop needs exits()".into(),
        ));
    }
    result.errors.sort_by_key(|(span, ..)| span.lo());
    result
}

fn resolve_head<'hir>(
    tcx: TyCtxt<'_>,
    def_id: DefId,
    expr: &rustc_hir::Expr<'hir>,
) -> Result<LoopHead<'hir>, String> {
    // Extract the source pattern from the desugared `Some(pattern) => body`.
    // A clause about an outer binding, e.g. Init(buf, u32, N), needs no index.
    let for_loop = match expr.kind {
        ExprKind::Loop(_, _, LoopSource::While | LoopSource::Loop, _)
            if !expr.span.from_expansion() =>
        {
            None
        }
        ExprKind::DropTemps(inner)
            if let ExprKind::Match(_, [arm], MatchSource::ForLoopDesugar) = inner.kind
                && let ExprKind::Loop(block, _, LoopSource::ForLoop, _) = arm.body.kind
                && let [stmt] = block.stmts
                && let StmtKind::Expr(next) = stmt.kind
                && let ExprKind::Match(_, [_, some], MatchSource::ForLoopDesugar) = next.kind
                && let PatKind::Struct(_, [field], _) = some.pat.kind =>
        {
            Some((arm.pat.span, field.pat, arm.body.hir_id))
        }
        _ => return Err("expected a source while, loop or for expression".into()),
    };
    if !tcx.is_mir_available(def_id) {
        return Err("no MIR available for loop".into());
    }
    let body = tcx.optimized_mir(def_id);
    let (header, scope) = loop_header(body, expr.span).ok_or("no unique MIR loop header")?;
    let index = for_loop.and_then(|(span, pattern, _)| loop_index(tcx, body, span, scope, pattern));
    Ok(LoopHead {
        header,
        scope,
        loop_id: for_loop.map_or(expr.hir_id, |(_, _, id)| id),
        source_span: expr.span,
        pattern: for_loop.map(|(_, pat, _)| pat),
        loop_span: for_loop.is_none().then_some(expr.span),
        index,
    })
}

fn bind<'tcx>(
    tcx: TyCtxt<'tcx>,
    def_id: DefId,
    body: &Body<'tcx>,
    head: &LoopHead<'_>,
    terms: &[Expr],
    exit_scope: Option<SourceScope>,
) -> Result<Vec<Property<'tcx>>, String> {
    let local = |name: &str| {
        // A body-only item must not silently resolve to a shadowed outer local.
        if exit_scope.is_none()
            && let Some(pat) = head.pattern
        {
            let mut bound = false;
            pat.each_binding(|_, _, _, ident| bound |= ident.name.as_str() == name);
            if bound {
                return Err(format!(
                    "loop item `{name}` is unavailable at the loop head"
                ));
            }
        }
        visible_local(body, exit_scope.unwrap_or(head.scope), name)
    };
    let integer = |term: &Expr| -> Result<ContractExpr<'tcx>, String> {
        let term = super::unparen(term);
        if !matches!(term, Expr::Path(_)) {
            return super::integer_literal(term);
        }
        let name = identifier(term)?;
        if exit_scope.is_none()
            && let Some(index) = &head.index
            && index.name.as_str() == name
        {
            return Ok(ContractExpr::Place(ContractPlace::local(
                index.iterator.as_usize(),
                vec![index.field],
            )));
        }
        if let Some(id) = local(&name)? {
            if !body.local_decls[id].ty.is_integral() {
                return Err(format!("expected an integer local for `{name}`"));
            }
            return Ok(ContractExpr::Place(ContractPlace::local(
                id.as_usize(),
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
    let comparison = |term: &Expr| {
        let Expr::Binary(cmp) = super::unparen(term) else {
            return Err("expected an integer comparison".to_owned());
        };
        let op = resolve::comparison_op(&cmp.op).ok_or("expected a comparison operator")?;
        let predicate = NumericPredicate::new(integer(&cmp.left)?, op, integer(&cmp.right)?);
        Ok(Property::from_numeric_predicates(vec![predicate]))
    };
    terms
        .iter()
        .map(|term| {
            let Expr::Call(call) = super::unparen(term) else {
                return comparison(term);
            };
            match identifier(&call.func)?.as_str() {
                "ValidNum" if call.args.len() == 1 => comparison(&call.args[0]),
                "Init" => {
                    let (target, ty, count) = call
                        .args
                        .iter()
                        .collect_tuple()
                        .ok_or("expected Init(target, type, count)")?;
                    let name = identifier(target)?;
                    let id = local(&name)?
                        .ok_or_else(|| format!("cannot resolve Init target `{name}`"))?;
                    if !matches!(
                        body.local_decls[id].ty.kind(),
                        TyKind::Ref(..) | TyKind::RawPtr(..)
                    ) {
                        return Err(format!("expected a reference or pointer for `{name}`"));
                    }
                    let ty = super::unparen(ty);
                    if identifier(ty).is_err()
                        || resolve::parse_const_param(tcx, def_id, ty).is_some()
                    {
                        return Err("expected an element type in Init".into());
                    }
                    let ty = resolve::parse_type(tcx, def_id, ty, "Init")
                        .ok_or("unknown Init element type")?;
                    let count = integer(count)?;
                    if matches!(count, ContractExpr::Unary { .. }) {
                        return Err("Init count must be nonnegative".into());
                    }
                    let target = ContractExpr::Place(ContractPlace::local(id.as_usize(), vec![]));
                    Ok(Property::new_atom(
                        PropertyKind::Init,
                        vec![
                            PropertyArg::Expr(target),
                            PropertyArg::Ty(ty),
                            PropertyArg::Expr(count),
                        ],
                    ))
                }
                _ => Err("expected an integer comparison or Init(target, type, count)".into()),
            }
        })
        .collect()
}

fn identifier(expr: &Expr) -> Result<String, String> {
    if let Expr::Path(path) = super::unparen(expr)
        && path.qself.is_none()
        && let Some(name) = path.path.get_ident()
    {
        return Ok(name.to_string());
    }
    Err("expected a name".into())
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
fn loop_index<'tcx>(
    tcx: TyCtxt<'tcx>,
    body: &Body<'tcx>,
    iterator_span: Span,
    scope: SourceScope,
    pattern: &Pat<'_>,
) -> Option<LoopIndex> {
    let iterator = body
        .var_debug_info
        .iter()
        .filter(|info| info.source_info.scope == scope && info.source_info.span == iterator_span)
        .filter_map(|info| match info.value {
            VarDebugInfoContents::Place(place) => place.as_local(),
            _ => None,
        })
        .exactly_one()
        .ok()?;
    let TyKind::Adt(adt, args) = body.local_decls[iterator].ty.kind() else {
        return None;
    };
    let (binding, field_name, ty) =
        if lang_api::matches(tcx, adt.did(), LangItem::Range) && args.type_at(0).is_integral() {
            (pattern, "start", args.type_at(0))
        } else if diagnostic_api::is_enumerate(tcx, adt.did())
            && let PatKind::Tuple([first, _], _) = pattern.kind
        {
            (first, "count", tcx.types.usize)
        } else {
            return None;
        };
    let name = binding.simple_ident()?.name;
    let (field, def) = adt
        .non_enum_variant()
        .fields
        .iter()
        .enumerate()
        .find(|(_, f)| f.name.as_str() == field_name)?;
    if crate::util::mir_utils::field_ty(tcx, def, args) != ty {
        return None;
    }
    Some(LoopIndex {
        name,
        iterator,
        field,
        field_name: def.name,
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
        {
            return Ok(Some(local));
        }
        return Err(format!("expected a local for `{name}`"));
    }
    Ok(None)
}
