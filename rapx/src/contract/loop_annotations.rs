//! Source annotations on Rust `while`, `loop` and `for` expressions.
//!
//! `rapx::loops::invariant` holds at the loop head on first entry and on every
//! backedge. The verifier can derive facts for a normal loop exit.
//! Missing and empty invariants both request induction without supplying facts.
//! Reclaiming a cursor requires proof that later targets survive the release.
//! `rapx::loops::ensures` adds an explicit obligation at every normal exit.
//! `rapx::loops::exit` replaces that obligation at an annotated break.
//! Numeric comparisons allow sums of names, integer literals and integer type limits.
//! At the head, `i` in `for i in lo..hi` denotes `Range.start`; `i` in
//! `for (i, x) in xs.iter().enumerate()` denotes `Enumerate.count`. The body
//! receives a separate local on `Some`. Numeric range invariants can be assumed
//! locally during symbolic replay. Supported loops can assume numeric facts and
//! initialized prefixes at an arbitrary iteration or on a summarized exit.
//! `mem(x, lo..hi) == mem(y, lo..hi)@loop_entry` compares current chunks
//! with memory before the first iteration of this loop. Bounds are evaluated
//! at the current head. For `0..n`, bounds may be zero, the cursor or n.
//! The proof replays whole-chunk transfers between two disjoint ranges.
//! A caller can use the exchange summary only if both directions follow
//! from the proved equalities at exhaustion.
//! Pointer invariants use ordinary MIR replay at the first visit. A checked
//! write footprint or complete backedge replay can establish preservation.
//! Pointer obligations do not supply assumptions about an abstract heap.
//! No clause is a function precondition.

#[cfg(not(rapx_ty_kind_ref))]
use crate::compat::TyKindRef as _;
use crate::compat::{FxHashMap, MirTerminatorExt as _, attribute_to_string, tool_attribute_span};
use crate::contract::{ContractExpr, ContractPlace, ContractProjection, Property, place, resolve};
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
    ty::{Mutability, Ty, TyCtxt, TyKind},
};
use rustc_span::{DesugaringKind, Span, Symbol};
pub(crate) use safety_tags::loops::LoopAnnotationKind;
use safety_tags::{
    loops::{BindLoop, LoopTerm, identifier, integer_literal, read_clause},
    syntax::unparen,
};
use syn::Expr;

/// Local to one MIR body. All clauses at a head share the same binding context.
pub(crate) type LoopAnnotations<'tcx> = FxHashMap<BasicBlock, Vec<LoopAnnotation<'tcx>>>;

/// One source attribute. Its kind determines when its properties apply.
/// These properties never enter the function's caller requirements.
#[derive(Clone, Debug)]
pub(crate) struct LoopSite {
    pub name: LoopAnnotationKind,
    /// Source extent used to identify the loop's normal exits.
    pub loop_span: Option<Span>,
    /// Source span of the break that completes this loop.
    pub break_span: Option<Span>,
}

pub(crate) type LoopAnnotation<'tcx> = super::ContractClause<'tcx, LoopSite>;

pub(crate) fn local_init_array(
    ty: rustc_middle::ty::Ty<'_>,
) -> Option<(rustc_middle::ty::Ty<'_>, rustc_middle::ty::Const<'_>)> {
    let TyKind::Adt(def, args) = ty.kind() else {
        return None;
    };
    if !type_ids::is_maybe_uninit_type(def.did()) {
        return None;
    }
    let TyKind::Array(element, length) = args.type_at(0).kind_ref() else {
        return None;
    };
    Some((*element, *length))
}

/// Per-function collector cache. Only the bound properties are cloned into targets.
#[derive(Default)]
pub(crate) struct CollectedLoops<'tcx> {
    pub by_header: LoopAnnotations<'tcx>,
    pub errors: Vec<(Span, LoopAnnotationKind, String)>,
}

/// Add proof requests only after target selection. A loop by itself does not
/// make a safe function a verification target or introduce a precondition.
pub(crate) fn add_defaults<'tcx>(
    tcx: TyCtxt<'tcx>,
    body: &Body<'tcx>,
    annotations: &mut LoopAnnotations<'tcx>,
) {
    use rustc_hir::intravisit::{self, Visitor};
    let mut missing = crate::analysis::path::loops::natural_headers(body);
    missing.retain(|header| !annotations.contains_key(header));
    if missing.is_empty() {
        return;
    }

    // As for explicit clauses, only use a source extent for a uniquely
    // resolved while/loop. A desugared for loop has no such exit span.
    struct Spans<'a, 'tcx> {
        body: &'a Body<'tcx>,
        spans: FxHashMap<BasicBlock, Span>,
    }
    impl<'tcx> Visitor<'tcx> for Spans<'_, 'tcx> {
        fn visit_expr(&mut self, expr: &'tcx rustc_hir::Expr<'tcx>) {
            if matches!(
                expr.kind,
                ExprKind::Loop(_, _, LoopSource::While | LoopSource::Loop, _)
            ) && !expr.span.from_expansion()
                && let Some((header, _)) = loop_header(self.body, expr.span)
            {
                self.spans.insert(header, expr.span);
            }
            intravisit::walk_expr(self, expr);
        }
    }
    let mut source = Spans {
        body,
        spans: FxHashMap::default(),
    };
    if let Some(local) = body.source.def_id().as_local()
        && let Some(hir) = tcx.hir_maybe_body_owned_by(local)
    {
        source.visit_body(hir);
    }
    for header in missing {
        annotations.insert(
            header,
            vec![LoopAnnotation {
                site: LoopSite {
                    name: LoopAnnotationKind::Invariant,
                    loop_span: source.spans.get(&header).copied(),
                    break_span: None,
                },
                properties: Vec::new(),
            }],
        );
    }
}

/// The iterator field that supplies a named index at the loop head.
struct LoopIndex {
    name: Symbol,
    iterator: Local,
    field: usize,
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
            let Some((name, clause)) = read_clause(&text) else {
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
                            site: LoopSite {
                                name,
                                loop_span,
                                break_span: None,
                            },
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
                            site: LoopSite {
                                name,
                                loop_span,
                                break_span: Some(value_span),
                            },
                            properties,
                        })
                }
                Err(err) => result.errors.push((span, name, err)),
            }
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
    // A clause about an outer binding, e.g. Init::<u32>(buf, N), needs no index.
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
    terms: &[LoopTerm],
) -> Result<Vec<Property<'tcx>>, String> {
    let scope = LoopScope {
        tcx,
        def_id,
        body,
        head,
        scope,
        kind,
    };
    terms
        .iter()
        .map(|term| {
            if kind == LoopAnnotationKind::Invariant
                && let LoopTerm::Predicate(expr) = term
                && let Expr::Call(call) = unparen(expr)
                && let Ok(name) = identifier(&call.func)
                && name != "any"
                && safety_tags::spec::find_spec(&name).is_none()
                && super::attr::find_compound(def_id.krate, &name).is_none()
                && let Some(receiver) = body.args_iter().next()
                && let Some(owner) = body.local_decls[receiver].ty.peel_refs().ty_adt_def()
                && let Some(method) = super::rust_predicate::project_tag(tcx, owner.did(), &name)?
            {
                let arg = call
                    .args
                    .iter()
                    .exactly_one()
                    .map_err(|_| format!("expected one cursor for `{name}`"))?;
                let arg = identifier(arg)?;
                let cursor = scope
                    .local(&arg)?
                    .ok_or_else(|| format!("unknown cursor `{arg}`"))?;
                return super::rust_predicate::bind_cursor(tcx, def_id, method, &name, arg, cursor);
            }
            let mut property: Property<'tcx> = scope.bind_term(kind, term)?;
            if let LoopTerm::Predicate(expr) = term
                && matches!(property, Property::Or(_) | Property::And(_))
                && let Expr::Call(call) = unparen(expr)
                && let Ok(name) = identifier(&call.func)
            {
                resolve::retain_source_call(
                    std::slice::from_mut(&mut property),
                    &name,
                    call.args.iter(),
                );
            }
            Ok(property)
        })
        .collect()
}

struct LoopScope<'a, 'tcx> {
    tcx: TyCtxt<'tcx>,
    def_id: DefId,
    body: &'a Body<'tcx>,
    head: &'a LoopHead<'a>,
    scope: SourceScope,
    kind: LoopAnnotationKind,
}

impl<'tcx> LoopScope<'_, 'tcx> {
    fn local(&self, name: &str) -> Result<Option<Local>, String> {
        let Self {
            body,
            head,
            scope,
            kind,
            ..
        } = *self;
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
    }

    fn integer_field(&self, expr: &Expr) -> Result<ContractExpr<'tcx>, String> {
        let (field, ty) = place::parse_local_place(self.tcx, expr, |name| {
            let id = self.local(name).ok().flatten()?;
            Some((id, self.body.local_decls[id].ty))
        })
        .ok_or("cannot resolve integer field at the loop head")?;
        if field.projections.contains(&ContractProjection::Deref) {
            return Err("mem(x) is supported in NonOverlap loop invariants".into());
        }
        ty.is_integral()
            .then_some(ContractExpr::Place(field))
            .ok_or_else(|| "expected an integer field at the loop head".into())
    }
}

impl<'tcx> BindLoop<Ty<'tcx>, DefId> for LoopScope<'_, 'tcx> {
    fn integer(&self, term: &Expr) -> Result<ContractExpr<'tcx>, String> {
        let Self {
            tcx,
            def_id,
            body,
            head,
            kind,
            ..
        } = *self;
        let term = unparen(term);
        if matches!(term, Expr::Field(_)) {
            return self.integer_field(term);
        }
        if !matches!(term, Expr::Path(_)) {
            return integer_literal(term);
        }
        // Use the same target-width integer limits as function contracts.
        // Keep bare names in the loop's lexical scope, including shadowing.
        if let Expr::Path(path) = term
            && path.qself.is_none()
            && path.path.segments.len() == 2
            && let limit @ (ContractExpr::Const(_) | ContractExpr::Unary { .. }) =
                resolve::bind_numeric(tcx, def_id, term)
        {
            return Ok(limit);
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
        if let Some(id) = self.local(&name)? {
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
    }
    fn prefix_integer(&self, term: &Expr) -> Result<ContractExpr<'tcx>, String> {
        let Self {
            body, head, kind, ..
        } = *self;
        if let Expr::Call(call) = unparen(term)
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
        self.integer(term)
    }
    fn index_array(&self, array: &Expr) -> Result<ContractExpr<'tcx>, String> {
        let body = self.body;
        let name = identifier(array)?;
        let id = self
            .local(&name)?
            .ok_or_else(|| format!("cannot resolve index array `{name}`"))?;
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
    }
    fn operand(&self, expr: &Expr) -> Result<ContractExpr<'tcx>, String> {
        let Self { tcx, body, .. } = *self;
        if matches!(expr, Expr::Field(_)) {
            return self.integer_field(expr);
        }
        if let Expr::MethodCall(call) = expr
            && call.method == "len"
            && call.args.is_empty()
            && call.turbofish.is_none()
            && let Some(id) = self.local(&identifier(&call.receiver)?)?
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
        self.prefix_integer(expr)
    }
    fn memory_pointer(&self, ptr: &Expr) -> Result<(ContractPlace, Ty<'tcx>), String> {
        let body = self.body;
        let name = identifier(ptr)?;
        let ptr = self
            .local(&name)?
            .ok_or_else(|| format!("cannot resolve mem pointer `{name}`"))?;
        if !matches!(
            body.local_decls[ptr].ty.kind(),
            TyKind::RawPtr(_, Mutability::Mut)
        ) {
            return Err(format!("expected a mutable raw pointer for `{name}`"));
        }

        Ok((
            ContractPlace::local(ptr.as_usize(), vec![]),
            body.local_decls[ptr].ty,
        ))
    }
    fn pointer(&self, expr: &Expr, tag: &str) -> Result<(ContractPlace, Ty<'tcx>), String> {
        let Self { tcx, body, .. } = *self;
        let (place, ty) = place::parse_local_place(tcx, expr, |name| {
            let id = self.local(name).ok().flatten()?;
            Some((id, body.local_decls[id].ty))
        })
        .ok_or_else(|| format!("cannot resolve {tag} target at the loop head"))?;
        let actual =
            mir_utils::pointee_ty(ty).ok_or_else(|| format!("expected a pointer for {tag}"))?;
        Ok((place, actual))
    }
    fn pointee(&self, ty: &Expr, actual: Ty<'tcx>, tag: &str) -> Result<Ty<'tcx>, String> {
        let Self { tcx, def_id, .. } = *self;
        if matches!(unparen(ty), Expr::Infer(_)) {
            return Ok(actual);
        }
        let name = identifier(ty)?;
        let actual_named = actual
            .ty_adt_def()
            .and_then(|adt| tcx.opt_item_name(adt.did()))
            .is_some_and(|item| item.as_str() == name);
        let ty = if actual_named {
            actual
        } else {
            resolve::parse_type(tcx, def_id, ty, tag)
                .ok_or_else(|| format!("cannot resolve {tag} type `{name}`"))?
        };

        Ok(ty)
    }
    fn init_target(&self, target: &Expr, ty: &Expr) -> Result<(ContractPlace, Ty<'tcx>), String> {
        let Self {
            tcx, def_id, body, ..
        } = *self;
        let name = identifier(target)?;
        let id = self
            .local(&name)?
            .ok_or_else(|| format!("cannot resolve Init target `{name}`"))?;
        let array_element = local_init_array(body.local_decls[id].ty).map(|(element, _)| element);
        if array_element.is_none()
            && !matches!(
                body.local_decls[id].ty.kind(),
                TyKind::Ref(..) | TyKind::RawPtr(..)
            )
        {
            return Err(format!("expected a reference or pointer for `{name}`"));
        }
        let ty = unparen(ty);
        let ty = if matches!(ty, Expr::Infer(_)) {
            array_element
                .or_else(|| mir_utils::pointee_ty(body.local_decls[id].ty))
                .ok_or("cannot infer Init element type")?
        } else if let Some(element) = array_element {
            if !matches_array_element(tcx, def_id, ty, element) {
                return Err("Init element type does not match the local array".into());
            }
            element
        } else {
            if identifier(ty).is_err() || resolve::parse_const_param(tcx, def_id, ty).is_some() {
                return Err("expected an element type in Init".into());
            }
            resolve::parse_type(tcx, def_id, ty, "Init").ok_or("unknown Init element type")?
        };

        Ok((ContractPlace::local(id.as_usize(), vec![]), ty))
    }
}

fn matches_array_element<'tcx>(
    tcx: TyCtxt<'tcx>,
    def_id: DefId,
    expr: &Expr,
    expected: rustc_middle::ty::Ty<'tcx>,
) -> bool {
    let expr = unparen(expr);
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
