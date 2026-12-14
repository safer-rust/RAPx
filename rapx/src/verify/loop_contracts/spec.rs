//! Loop annotations belong to a source expression. Bind their names before any
//! proof is attempted, while both the HIR scopes and the MIR locals are available.

use crate::contract::{RelOp, resolve::int_type_min_max};
use rustc_hir::{
    self as hir, HirId, Node,
    def_id::DefId,
    intravisit::{self, Visitor},
};
use rustc_middle::{
    mir::{Body, Local, VarDebugInfoContents},
    ty::{Ty, TyCtxt},
};
use rustc_span::Span;
use syn::{Expr, Token, parse::Parser, punctuated::Punctuated};

#[derive(Debug)]
pub(crate) struct LoopSpec {
    pub span: Span,
    /// For a `while`, rustc marks the span from `while` through its condition.
    pub guard_span: Option<Span>,
    pub requires: Vec<Predicate>,
    pub invariant: Vec<Predicate>,
    pub ensures: Vec<Predicate>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct Predicate {
    pub lhs: Term,
    pub op: RelOp,
    pub rhs: Term,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Term {
    Local(Local),
    Const(i128),
}

#[derive(Clone, Copy)]
enum Clause {
    Requires,
    Invariant,
    Ensures,
}

/// Inspect the HIR attribute map rather than walking every expression in every
/// unannotated function. Include nested closures in target discovery; the
/// binding pass checks that the specification belongs to this exact MIR body.
fn annotations(tcx: TyCtxt<'_>, def_id: DefId) -> Vec<(HirId, Clause, syn::Attribute)> {
    let Some(local) = def_id.as_local() else {
        return Vec::new();
    };
    let owner = tcx.local_def_id_to_hir_id(local);
    let mut out = Vec::new();
    for (local_id, attrs) in tcx.hir_attr_map(owner.owner).map.iter() {
        let id = HirId {
            owner: owner.owner,
            local_id: *local_id,
        };
        for attr in *attrs {
            if matches!(attr, rustc_attr_ir::Attribute::Parsed(_)) {
                continue;
            }
            let Ok(parsed) =
                syn::Attribute::parse_outer.parse_str(&crate::compat::attribute_to_string(attr))
            else {
                continue;
            };
            let Some(attribute) = parsed.into_iter().next() else {
                continue;
            };
            let mut segments = attribute.path().segments.iter();
            let (Some(tool), Some(name), None) =
                (segments.next(), segments.next(), segments.next())
            else {
                continue;
            };
            if tool.ident != "rapx" {
                continue;
            }
            let clause = match name.ident.to_string().as_str() {
                "loop_requires" => Clause::Requires,
                "loop_invariant" => Clause::Invariant,
                "loop_ensures" => Clause::Ensures,
                _ => continue,
            };
            if id != owner
                && tcx
                    .hir_parent_iter(id)
                    .all(|(_, n)| n.associated_body().is_none_or(|b| b.0 != local))
            {
                continue;
            }
            // rustc copies an expression's attributes onto its enclosing
            // statement. Count each source clause once, even if two clauses
            // on the expression itself have the same contents.
            if let Node::Stmt(stmt) = tcx.hir_node(id)
                && let hir::StmtKind::Expr(expr) | hir::StmtKind::Semi(expr) = stmt.kind
            {
                if tcx.hir_attrs(expr.hir_id).iter().any(|other| {
                    crate::compat::attribute_to_string(other)
                        == crate::compat::attribute_to_string(attr)
                }) {
                    continue;
                }
                out.push((expr.hir_id, clause, attribute));
            } else {
                out.push((id, clause, attribute));
            }
        }
    }
    out
}

pub(crate) fn has_contract(tcx: TyCtxt<'_>, def_id: DefId) -> bool {
    !annotations(tcx, def_id).is_empty()
}

#[derive(Default)]
struct Bindings<'tcx>(Vec<&'tcx hir::Pat<'tcx>>);

impl<'tcx> Visitor<'tcx> for Bindings<'tcx> {
    fn visit_pat(&mut self, pat: &'tcx hir::Pat<'tcx>) {
        if matches!(pat.kind, hir::PatKind::Binding(..)) {
            self.0.push(pat);
        }
        intravisit::walk_pat(self, pat);
    }
}

pub(crate) fn collect<'tcx>(
    tcx: TyCtxt<'tcx>,
    def_id: DefId,
    body: &Body<'tcx>,
) -> Result<Vec<LoopSpec>, String> {
    let attrs = annotations(tcx, def_id);
    if attrs.is_empty() {
        return Ok(Vec::new());
    }
    let source = tcx
        .hir_maybe_body_owned_by(def_id.expect_local())
        .ok_or("missing HIR body for loop contract")?;
    let mut bindings = Bindings::default();
    bindings.visit_body(source);
    let mut specs = Vec::new();
    let mut previous = None;
    for (id, clause, attr) in attrs {
        let Node::Expr(expr) = tcx.hir_node(id) else {
            return Err("loop contract must annotate a while or loop expression".into());
        };
        if tcx.hir_enclosing_body_owner(expr.hir_id) != def_id.expect_local() {
            return Err(
                "loop contract inside a nested closure or constant body is unsupported".into(),
            );
        }
        let hir::ExprKind::Loop(_, _, kind, keyword) = expr.kind else {
            return Err("loop contract must annotate a while or loop expression".into());
        };
        if kind == hir::LoopSource::ForLoop || expr.span.from_expansion() {
            return Err("unsupported for-loop or macro-expanded loop contract".into());
        }
        if previous != Some(id) {
            specs.push(LoopSpec {
                span: expr.span,
                guard_span: (kind == hir::LoopSource::While).then_some(keyword),
                requires: Vec::new(),
                invariant: Vec::new(),
                ensures: Vec::new(),
            });
            previous = Some(id);
        }
        let spec = specs.last_mut().unwrap();
        let into = match clause {
            Clause::Requires => &mut spec.requires,
            Clause::Invariant => &mut spec.invariant,
            Clause::Ensures => &mut spec.ensures,
        };
        let terms = attr
            .parse_args_with(Punctuated::<Expr, Token![,]>::parse_terminated)
            .map_err(|e| format!("invalid loop contract: {e}"))?;
        if terms.is_empty() {
            return Err("empty loop contract".into());
        }
        for term in terms {
            let predicate =
                comparison(&term, |name| bind(tcx, body, source, &bindings, expr, name))?;
            check_types(tcx, predicate, |local| body.local_decls[local].ty)?;
            into.push(predicate);
        }
    }
    Ok(specs)
}

/// Require unique source and MIR identities. In particular, an optimized-away
/// variable must never be matched by spelling to a binding in another scope.
fn bind<'tcx>(
    tcx: TyCtxt<'tcx>,
    body: &Body<'tcx>,
    source: &hir::Body<'tcx>,
    bindings: &Bindings<'tcx>,
    at: &hir::Expr<'tcx>,
    name: &str,
) -> Result<Local, String> {
    let mut matches = bindings.0.iter().copied().filter(
        |p| matches!(p.kind, hir::PatKind::Binding(_, _, ident, _) if ident.name.as_str() == name),
    );
    let pat = matches
        .next()
        .ok_or_else(|| format!("unknown loop variable `{name}`"))?;
    if matches.next().is_some() || pat.span.from_expansion() {
        return Err(format!(
            "shadowed or macro-generated loop variable `{name}`"
        ));
    }
    let arg = source
        .params
        .iter()
        .position(|p| p.pat.hir_id == pat.hir_id);
    let visible_let = tcx.hir_parent_iter(at.hir_id).any(|(_, node)| {
        let Node::Block(block) = node else {
            return false;
        };
        block.stmts.iter().any(|stmt| {
            let hir::StmtKind::Let(binding) = stmt.kind else {
                return false;
            };
            binding.pat.hir_id == pat.hir_id && stmt.span.hi() <= at.span.lo()
        })
    });
    if arg.is_none() && !visible_let {
        return Err(format!(
            "`{name}` is not an enclosing let binding or parameter at this loop"
        ));
    }
    let same_span =
        |s: Span| s.ctxt() == pat.span.ctxt() && s.lo() == pat.span.lo() && s.hi() == pat.span.hi();
    let mut debug = body
        .var_debug_info
        .iter()
        .filter(|v| v.name.as_str() == name && same_span(v.source_info.span));
    let Some(info) = debug.next() else {
        return Err(format!("no MIR binding for loop variable `{name}`"));
    };
    let VarDebugInfoContents::Place(place) = info.value else {
        return Err(format!("loop variable `{name}` was optimized away"));
    };
    if debug.next().is_some()
        || info.composite.is_some()
        || !place.projection.is_empty()
        || !arg.map_or_else(
            || same_span(body.local_decls[place.local].source_info.span),
            |idx| place.local.index() == idx + 1,
        )
    {
        return Err(format!("no unique whole MIR local for `{name}`"));
    }
    Ok(place.local)
}

fn strip_parens(mut expr: &Expr) -> &Expr {
    while let Expr::Paren(p) = expr {
        expr = &p.expr;
    }
    expr
}

pub(super) fn comparison(
    expr: &Expr,
    bind: impl Fn(&str) -> Result<Local, String>,
) -> Result<Predicate, String> {
    let mut expr = strip_parens(expr);
    if let Expr::Call(call) = expr
        && let Expr::Path(path) = &*call.func
        && path.path.is_ident("ValidNum")
        && call.args.len() == 1
    {
        expr = strip_parens(&call.args[0]);
    }
    let Expr::Binary(binary) = expr else {
        return Err("expected an integer comparison in the loop contract".into());
    };
    let op = match binary.op {
        syn::BinOp::Eq(_) => RelOp::Eq,
        syn::BinOp::Ne(_) => RelOp::Ne,
        syn::BinOp::Lt(_) => RelOp::Lt,
        syn::BinOp::Le(_) => RelOp::Le,
        syn::BinOp::Gt(_) => RelOp::Gt,
        syn::BinOp::Ge(_) => RelOp::Ge,
        _ => return Err("expected ==, !=, <, <=, > or >= in a loop contract".into()),
    };
    let term = |expr: &Expr| -> Result<Term, String> {
        let expr = strip_parens(expr);
        if let Expr::Path(path) = expr
            && path.qself.is_none()
            && let Some(id) = path.path.get_ident()
        {
            return bind(&id.to_string()).map(Term::Local);
        }
        let (neg, operand) = match expr {
            Expr::Unary(u) if matches!(u.op, syn::UnOp::Neg(_)) => (true, strip_parens(&u.expr)),
            _ => (false, expr),
        };
        if let Expr::Lit(lit) = operand
            && let syn::Lit::Int(value) = &lit.lit
            && value.suffix().is_empty()
        {
            let sign = if neg { "-" } else { "" };
            return format!("{sign}{}", value.base10_digits())
                .parse::<i128>()
                .map(Term::Const)
                .map_err(|_| "integer literal outside supported i128 range".into());
        }
        Err("expected a scalar local or an unsuffixed integer literal in a loop contract".into())
    };
    Ok(Predicate {
        lhs: term(&binary.left)?,
        op,
        rhs: term(&binary.right)?,
    })
}

pub(super) fn check_types<'tcx>(
    tcx: TyCtxt<'tcx>,
    p: Predicate,
    ty_of: impl Fn(Local) -> Ty<'tcx>,
) -> Result<(), String> {
    let mut ty = None;
    for term in [p.lhs, p.rhs] {
        if let Term::Local(local) = term {
            let current = ty_of(local);
            if !current.is_integral() || ty.is_some_and(|left| left != current) {
                return Err("loop comparison requires operands of the same integer type".into());
            }
            ty = Some(current);
        }
    }
    let (minimum_magnitude, maximum) = int_type_min_max(tcx, ty.unwrap_or(tcx.types.i32))
        .ok_or("unsupported loop comparison type")?;
    for term in [p.lhs, p.rhs] {
        if let Term::Const(n) = term
            && n.unsigned_abs() > if n < 0 { minimum_magnitude } else { maximum }
        {
            return Err("literal does not fit its loop comparison type".into());
        }
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    fn parse(text: &str) -> Result<Predicate, String> {
        comparison(&syn::parse_str(text).unwrap(), |name| match name {
            "i" => Ok(Local::from_usize(1)),
            _ => Err(format!("unknown `{name}`")),
        })
    }

    #[test]
    fn accepts_scalar_comparisons_and_validnum() {
        let p = parse("ValidNum((i >= -2))").unwrap();
        assert!(matches!(
            (p.lhs, p.op, p.rhs),
            (Term::Local(_), RelOp::Ge, Term::Const(-2))
        ));
        assert_eq!(p, parse("i >= -2").unwrap());
        assert!(parse("i != 0xff").is_ok());
        assert!(parse("i < 100").is_ok());
    }

    #[test]
    fn rejects_unbound_names_and_unsupported_operations() {
        for text in [
            "i < n",
            "Init(i)",
            "i <= len()",
            "i + 1 < 3",
            "i == 1u8",
            "i == 1 && i != 2",
        ] {
            assert!(parse(text).is_err(), "{text}");
        }
    }
}
