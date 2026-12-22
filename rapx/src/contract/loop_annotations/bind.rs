//! Resolve clauses at the MIR loop head without changing path enumeration or VM facts.

use super::{LoopAnnotation, LoopAnnotationKind, LoopAnnotations};
#[cfg(not(rapx_ty_kind_ref))]
use crate::compat::TyKindRef as _;
use crate::compat::{FxHashMap, MirTerminatorExt as _, attribute_to_string, tool_attribute_span};
use crate::contract::{
    BinOp, ContractExpr, ContractPlace, ContractProjection, NumericPredicate, Property,
    PropertyArg, PropertyKind, place, resolve,
};
use crate::def_ids::{
    diagnostic_api,
    lang_api::{self, LangItem},
    type_ids,
};
use crate::util::mir_utils;
use itertools::Itertools;
use rustc_hir::{
    ExprKind, HirId, LoopSource, MatchSource, Node, Pat, PatKind, StmtKind, def_id::DefId,
};
use rustc_middle::{
    mir::{BasicBlock, Body, Local, SourceScope, TerminatorKind, VarDebugInfoContents},
    ty::{Mutability, TyCtxt, TyKind},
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
    pattern: Option<&'hir Pat<'hir>>,
    loop_span: Option<Span>,
    source_span: Span,
    loop_id: HirId,
    index: Option<LoopIndex>,
    iterator: Option<Local>,
}

/// Resolve one source loop once, regardless of its number of attributes or instances.
pub(crate) fn collect<'tcx>(tcx: TyCtxt<'tcx>, def_id: DefId) -> CollectedLoops<'tcx> {
    let mut result = CollectedLoops::default();
    let Some(local) = def_id.as_local() else {
        return result;
    };
    let owner = tcx.local_def_id_to_hir_id(local).owner;
    let mut loops = FxHashMap::default();
    let mut breaks = FxHashMap::<_, Vec<_>>::default();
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
                Ok(terms) if name == LoopAnnotationKind::BreakExit => {
                    if let ExprKind::Break(destination, value) = expr.kind
                        && let Ok(target) = destination.target_id
                    {
                        breaks.entry(target).or_default().push((
                            span,
                            expr.span,
                            value.map_or(expr.span, |value| value.span),
                            terms,
                        ));
                        if let Node::Expr(target) = tcx.hir_node(target) {
                            // A for loop's Break targets its desugared inner loop.
                            let source = std::iter::once(target.hir_id)
                                .chain(tcx.hir_parent_iter(target.hir_id).map(|(id, _)| id))
                                .find_map(|id| {
                                    let Node::Expr(expr) = tcx.hir_node(id) else {
                                        return None;
                                    };
                                    resolve_head(tcx, def_id, expr)
                                        .ok()
                                        .filter(|head| head.loop_id == target.hir_id)
                                        .map(|_| expr)
                                });
                            if let Some(source) = source {
                                loops
                                    .entry(source.hir_id)
                                    .or_insert_with(|| (source, Vec::new()));
                            }
                        }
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
        let exits = breaks.remove(&head.loop_id).unwrap_or_default();
        let loop_span = if exits.is_empty() {
            head.loop_span
        } else {
            Some(head.source_span)
        };
        clauses.sort_by_key(|(span, ..)| span.lo());
        for (span, name, terms) in clauses {
            match bind(tcx, def_id, body, &head, head.scope, name, &terms) {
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
        for (span, break_expr, value_span, terms) in exits {
            let name = LoopAnnotationKind::BreakExit;
            let scope = body
                .basic_blocks
                .iter()
                .find_map(|block| {
                    block
                        .statements
                        .iter()
                        .map(|stmt| stmt.source_info)
                        .chain([block.rapx_terminator().source_info])
                        .find(|info| break_expr.contains(info.span.source_callsite()))
                        .map(|info| info.scope)
                })
                .unwrap_or(head.scope);
            match bind(tcx, def_id, body, &head, scope, name, &terms) {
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
        if let Some(index) = head.index {
            result.indices.insert(header, index);
        }
    }
    for (span, ..) in breaks.into_values().flatten() {
        result.errors.push((
            span,
            LoopAnnotationKind::BreakExit,
            "cannot resolve the break's target loop".into(),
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
    let iterator = for_loop.and_then(|(span, _, _)| loop_iterator(body, span, scope));
    let index = for_loop.and_then(|(_, pattern, _)| loop_index(tcx, body, iterator?, pattern));
    Ok(LoopHead {
        header,
        scope,
        pattern: for_loop.map(|(_, pat, _)| pat),
        loop_span: for_loop.is_none().then_some(expr.span),
        source_span: expr.span,
        loop_id: for_loop.map_or(expr.hir_id, |(_, _, id)| id),
        index,
        iterator,
    })
}

fn bind<'tcx>(
    tcx: TyCtxt<'tcx>,
    def_id: DefId,
    body: &Body<'tcx>,
    head: &LoopHead<'_>,
    scope: SourceScope,
    kind: LoopAnnotationKind,
    terms: &[Expr],
) -> Result<Vec<Property<'tcx>>, String> {
    let local = |name: &str| {
        // A body-only item must not silently resolve to a shadowed outer local.
        if kind != LoopAnnotationKind::BreakExit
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
        visible_local(body, scope, name)
    };
    let integer = |term: &Expr| -> Result<ContractExpr<'tcx>, String> {
        let term = super::unparen(term);
        if !matches!(term, Expr::Path(_)) {
            return super::integer_literal(term);
        }
        let name = identifier(term)?;
        if kind != LoopAnnotationKind::BreakExit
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
    let prefix_integer = |term: &Expr| {
        if let Expr::Call(call) = super::unparen(term)
            && identifier(&call.func).is_ok_and(|name| name == "remaining")
            && call.args.is_empty()
        {
            let Some(iterator) = head.iterator.filter(|&iterator| {
                kind != LoopAnnotationKind::BreakExit
                    && matches!(body.local_decls[iterator].ty.kind(), TyKind::Adt(adt, _)
                        if type_ids::is_std_iter_or_itermut(adt.did())
                            || type_ids::is_std_vec_into_iter(adt.did()))
            }) else {
                return Err(
                    "remaining() needs a standard slice or Vec iterator at the loop head".into(),
                );
            };
            let place = ContractPlace::local(iterator.as_usize(), vec![]);
            return Ok(ContractExpr::Len(
                Box::new(ContractExpr::Place(place)),
                None,
            ));
        }
        integer(term)
    };
    let index_array = |array: &Expr| {
        let name = identifier(array)?;
        let id = local(&name)?.ok_or_else(|| format!("cannot resolve index array `{name}`"))?;
        if !matches!(
            body.local_decls[id].ty.peel_refs().kind(),
            TyKind::Array(..)
        ) {
            return Err(format!("expected an index array for `{name}`"));
        }
        Ok(ContractExpr::Place(ContractPlace::local(
            id.as_usize(),
            vec![],
        )))
    };
    let comparison = |term: &Expr| {
        let Expr::Binary(cmp) = super::unparen(term) else {
            return Err("expected an integer comparison".to_owned());
        };
        let op = resolve::comparison_op(&cmp.op).ok_or("expected a comparison operator")?;
        let operand = |expr: &Expr| {
            if matches!(expr, Expr::Field(_)) {
                let (field, ty) = place::parse_local_place(tcx, expr, |name| {
                    let id = local(name).ok().flatten()?;
                    Some((id, body.local_decls[id].ty))
                })
                .ok_or("cannot resolve integer field at the loop head")?;
                if field.projections.contains(&ContractProjection::Deref) {
                    return Err("deref() is supported in NonOverlap loop invariants".into());
                }
                return ty
                    .is_integral()
                    .then_some(ContractExpr::Place(field))
                    .ok_or_else(|| "expected an integer field at the loop head".into());
            }
            if let Expr::MethodCall(call) = expr
                && call.method == "len"
                && call.args.is_empty()
                && call.turbofish.is_none()
                && let Some(id) = local(&identifier(&call.receiver)?)?
                && let ty = body.local_decls[id].ty
                && matches!(ty.kind(), TyKind::Ref(_, ty, Mutability::Not)
                    if matches!(ty.kind(), TyKind::Slice(_)))
            {
                let method = resolve::resolve_inherent_method(tcx, ty, "len")
                    .ok_or("cannot resolve the slice length method at the loop head")?;
                let place = ContractPlace::local(id.as_usize(), vec![]);
                return Ok(ContractExpr::Len(
                    Box::new(ContractExpr::Place(place)),
                    Some(method),
                ));
            }
            prefix_integer(expr)
        };
        let loop_operand = |expr: &Expr| {
            if let Expr::Call(call) = expr
                && kind == LoopAnnotationKind::Invariant
            {
                match identifier(&call.func)?.as_str() {
                    "LoopCount" if call.args.is_empty() => return Ok(ContractExpr::LoopCount),
                    "ValueBeforeLoop" => {
                        let arg = call
                            .args
                            .iter()
                            .exactly_one()
                            .map_err(|_| "expected one operand in ValueBeforeLoop")?;
                        let value = operand(super::unparen(arg))?;
                        if !matches!(&value, ContractExpr::Place(p) if !p.projections.is_empty())
                            && !matches!(value, ContractExpr::Len(_, None))
                        {
                            return Err(
                                "ValueBeforeLoop expects an integer field or remaining()".into()
                            );
                        }
                        return Ok(ContractExpr::ValueBeforeLoop(Box::new(value)));
                    }
                    _ => {}
                }
            }
            operand(expr)
        };
        let lhs = bind_comparison_operand(&cmp.left, &loop_operand)?;
        let rhs = bind_comparison_operand(&cmp.right, &loop_operand)?;
        let predicate = NumericPredicate::new(lhs, op, rhs);
        Ok(Property::from_numeric_predicates(vec![predicate]))
    };
    terms
        .iter()
        .map(|term| {
            let Expr::Call(call) = super::unparen(term) else {
                return comparison(term);
            };
            let tag = identifier(&call.func)?;
            match tag.as_str() {
                "ValidNum" if call.args.len() == 1 => comparison(&call.args[0]),
                "OwnedList" if kind == LoopAnnotationKind::Invariant => {
                    let [cursor, next] = call.args.iter().collect::<Vec<_>>()[..] else {
                        return Err("expected OwnedList(cursor, next_field)".into());
                    };
                    let (cursor, ty) = place::parse_local_place(tcx, cursor, |name| {
                        let id = local(name).ok().flatten()?;
                        Some((id, body.local_decls[id].ty))
                    })
                    .ok_or("cannot resolve OwnedList cursor at the loop head")?;
                    let next = identifier(next)?;
                    if cursor.projections.contains(&ContractProjection::Deref)
                        || place::owned_list_field(tcx, ty, &next).is_none()
                    {
                        return Err("expected an optional raw link and its recursive field".into());
                    }
                    Ok(Property::new_atom(
                        PropertyKind::OwnedList,
                        vec![
                            PropertyArg::Expr(ContractExpr::Place(cursor)),
                            PropertyArg::Ident(next),
                        ],
                    ))
                }
                "Align" | "Allocated" | "Typed" | "Owning" | "Alias" | "NonOverlap"
                    if kind == LoopAnnotationKind::Invariant
                        && (tag != "NonOverlap" || call.args.len() == 4) =>
                {
                    let args: Vec<_> = call.args.iter().collect();
                    let tag_kind = match tag.as_str() {
                        "Align" => PropertyKind::Align,
                        "Allocated" => PropertyKind::Allocated,
                        "Typed" => PropertyKind::Typed,
                        "Owning" => PropertyKind::Owning,
                        "NonOverlap" => PropertyKind::NonOverlap,
                        _ => PropertyKind::Alias,
                    };
                    let (target, other, pointee, count) = match (tag_kind, args.as_slice()) {
                        (PropertyKind::Align | PropertyKind::Typed, [target, ty]) => {
                            (target, None, Some(ty), None)
                        }
                        (PropertyKind::Allocated, [target, ty, count]) => {
                            (target, None, Some(ty), Some(count))
                        }
                        (PropertyKind::Owning | PropertyKind::Alias, [target]) => {
                            (target, None, None, None)
                        }
                        (PropertyKind::NonOverlap, [first, second, ty, count]) => {
                            (first, Some(second), Some(ty), Some(count))
                        }
                        _ => return Err(format!("wrong arguments for loop invariant {tag}")),
                    };
                    let resolve_place = |expr| {
                        place::parse_local_place(tcx, expr, |name| {
                            let id = local(name).ok().flatten()?;
                            Some((id, body.local_decls[id].ty))
                        })
                        .ok_or_else(|| format!("cannot resolve {tag} target at the loop head"))
                    };
                    let (target, ty) = resolve_place(target)?;
                    if tag_kind != PropertyKind::NonOverlap
                        && target.projections.contains(&ContractProjection::Deref)
                    {
                        return Err("deref() is supported in NonOverlap loop invariants".into());
                    }
                    let actual = mir_utils::pointee_ty(ty)
                        .ok_or_else(|| format!("expected a pointer for {tag}"))?;
                    let mut args = vec![PropertyArg::Expr(ContractExpr::Place(target))];
                    if let Some(other) = other {
                        let (other, ty) = resolve_place(other)?;
                        if mir_utils::pointee_ty(ty).is_none() {
                            return Err(format!("expected a second pointer for {tag}"));
                        }
                        args.push(PropertyArg::Expr(ContractExpr::Place(other)));
                    }
                    if let Some(ty) = pointee {
                        let name = identifier(ty)?;
                        let actual_named = actual
                            .ty_adt_def()
                            .and_then(|adt| tcx.opt_item_name(adt.did()))
                            .is_some_and(|item| item.as_str() == name);
                        let ty = if actual_named {
                            actual
                        } else {
                            resolve::parse_type(tcx, def_id, ty, &tag)
                                .ok_or_else(|| format!("cannot resolve {tag} type `{name}`"))?
                        };
                        args.push(PropertyArg::Ty(ty));
                    }
                    if let Some(count) = count {
                        args.push(PropertyArg::Expr(integer(count)?));
                    }
                    Ok(Property::new_atom(tag_kind, args))
                }
                "IndicesInBound" => {
                    let [array, length] = call.args.iter().collect::<Vec<_>>()[..] else {
                        return Err("expected IndicesInBound(indices, len)".into());
                    };
                    let (array, prefix) = super::super::builder::index_array_prefix(array)
                        .ok_or("expected an index array or a half-open prefix")?;
                    let mut args = vec![
                        PropertyArg::Expr(index_array(array)?),
                        PropertyArg::Expr(integer(length)?),
                    ];
                    if let Some(prefix) = prefix {
                        args.push(PropertyArg::Expr(integer(prefix)?));
                    }
                    Ok(Property::new_atom(PropertyKind::IndicesInBound, args))
                }
                "NonOverlap" => {
                    let args = call.args.iter().collect::<Vec<_>>();
                    let [first, tail @ ..] = args.as_slice() else {
                        return Err("expected NonOverlap(indices[..count])".into());
                    };
                    let (array, Some(prefix)) = super::super::builder::index_array_prefix(first)
                        .ok_or("expected an index array prefix in NonOverlap")?
                    else {
                        return Err("expected an index array prefix in NonOverlap".into());
                    };
                    let target = index_array(array)?;
                    let count = bind_comparison_operand(prefix, &prefix_integer)?;
                    let mut args =
                        vec![PropertyArg::Expr(target.clone()), PropertyArg::Expr(count)];
                    match tail {
                        [] => {}
                        [Expr::Index(element)] if index_array(&element.expr)? == target => {
                            args.push(PropertyArg::Expr(integer(&element.index)?));
                        }
                        _ => return Err("expected an element of the same index array".into()),
                    }
                    Ok(Property::new_atom(PropertyKind::NonOverlapPrefix, args))
                }
                "Swapped" if kind == LoopAnnotationKind::Exit => {
                    let (left, right, count) = call
                        .args
                        .iter()
                        .collect_tuple()
                        .ok_or("expected Swapped(left, right, count)")?;
                    let pointer = |expr| {
                        let name = identifier(expr)?;
                        let local = local(&name)?
                            .ok_or_else(|| format!("cannot resolve Swapped pointer `{name}`"))?;
                        if !matches!(
                            body.local_decls[local].ty.kind(),
                            TyKind::RawPtr(_, rustc_middle::ty::Mutability::Mut)
                        ) {
                            return Err(format!("expected a mutable raw pointer for `{name}`"));
                        }
                        Ok(local)
                    };
                    let left = pointer(left)?;
                    let right = pointer(right)?;
                    if left == right || body.local_decls[left].ty != body.local_decls[right].ty {
                        return Err("Swapped needs two pointers of the same type".into());
                    }
                    let place = |local: Local| {
                        PropertyArg::Expr(ContractExpr::Place(ContractPlace::local(
                            local.as_usize(),
                            vec![],
                        )))
                    };
                    Ok(Property::new_atom(
                        PropertyKind::Swapped,
                        vec![
                            place(left),
                            place(right),
                            PropertyArg::Expr(integer(count)?),
                        ],
                    ))
                }
                "Init" => {
                    let (target, ty, count) = call
                        .args
                        .iter()
                        .collect_tuple()
                        .ok_or("expected Init(target, type, count)")?;
                    let name = identifier(target)?;
                    let id = local(&name)?
                        .ok_or_else(|| format!("cannot resolve Init target `{name}`"))?;
                    let array_element = super::local_init_array(body.local_decls[id].ty)
                        .map(|(element, _)| element);
                    if array_element.is_none()
                        && !matches!(
                            body.local_decls[id].ty.kind(),
                            TyKind::Ref(..) | TyKind::RawPtr(..)
                        )
                    {
                        return Err(format!("expected a reference or pointer for `{name}`"));
                    }
                    let ty = super::unparen(ty);
                    let ty = if let Some(element) = array_element {
                        if !matches_array_element(tcx, def_id, ty, element) {
                            return Err("Init element type does not match the local array".into());
                        }
                        element
                    } else {
                        if identifier(ty).is_err()
                            || resolve::parse_const_param(tcx, def_id, ty).is_some()
                        {
                            return Err("expected an element type in Init".into());
                        }
                        resolve::parse_type(tcx, def_id, ty, "Init")
                            .ok_or("unknown Init element type")?
                    };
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

fn bind_comparison_operand<'tcx>(
    expr: &Expr,
    bind_integer: &impl Fn(&Expr) -> Result<ContractExpr<'tcx>, String>,
) -> Result<ContractExpr<'tcx>, String> {
    let expr = super::unparen(expr);
    if let Expr::Binary(binary) = expr
        && let Some(op) = match binary.op {
            syn::BinOp::Add(_) => Some(BinOp::Add),
            syn::BinOp::Sub(_) => Some(BinOp::Sub),
            _ => None,
        }
    {
        return Ok(ContractExpr::Binary {
            op,
            lhs: Box::new(bind_comparison_operand(&binary.left, bind_integer)?),
            rhs: Box::new(bind_comparison_operand(&binary.right, bind_integer)?),
        });
    }
    bind_integer(expr)
}

fn matches_array_element<'tcx>(
    tcx: TyCtxt<'tcx>,
    def_id: DefId,
    expr: &Expr,
    expected: rustc_middle::ty::Ty<'tcx>,
) -> bool {
    let expr = super::unparen(expr);
    match (expr, expected.kind_ref()) {
        (Expr::Reference(reference), TyKind::Ref(_, inner, mutability)) => {
            reference.mutability.is_some() == mutability.is_mut()
                && matches_array_element(tcx, def_id, &reference.expr, *inner)
        }
        (Expr::Path(path), TyKind::Alias(_, alias)) => {
            let rustc_middle::ty::AliasTyKind::Projection { def_id } = alias.kind else {
                return false;
            };
            let Some(item) = tcx.opt_associated_item(def_id) else {
                return false;
            };
            let [parent, member] = path.path.segments.iter().collect::<Vec<_>>()[..] else {
                return false;
            };
            path.qself.is_none()
                && path.path.leading_colon.is_none()
                && parent.arguments.is_empty()
                && member.arguments.is_empty()
                && member.ident == item.name().as_str()
                && matches!(alias.args.type_at(0).kind(), TyKind::Param(param)
                    if parent.ident == param.name.as_str())
        }
        _ => {
            identifier(expr).is_ok()
                && resolve::parse_type(tcx, def_id, expr, "Init") == Some(expected)
        }
    }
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
fn loop_iterator(body: &Body<'_>, iterator_span: Span, scope: SourceScope) -> Option<Local> {
    body.var_debug_info
        .iter()
        .filter(|info| info.source_info.scope == scope && info.source_info.span == iterator_span)
        .filter_map(|info| match info.value {
            VarDebugInfoContents::Place(place) => place.as_local(),
            _ => None,
        })
        .exactly_one()
        .ok()
}

fn loop_index<'tcx>(
    tcx: TyCtxt<'tcx>,
    body: &Body<'tcx>,
    iterator: Local,
    pattern: &Pat<'_>,
) -> Option<LoopIndex> {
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
