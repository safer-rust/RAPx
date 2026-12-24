//! Resolve names, source snippets and compiler types for contract diagnostics.
//! Generic tag explanations live in safety_tags::ir.

use rustc_hir::def::DefKind;
use rustc_hir::def_id::DefId;
use rustc_middle::ty::TyCtxt;
use safety_tags::compound::render_expr_src;
use syn::Expr;

use super::{
    BinOp, ContractExpr, ContractPlace, ContractProjection, NumericPredicate, PlaceBase, Property,
    PropertyArg, UnaryOp,
};

/// Best-effort source snippet for a MIR local's declaration, if its function
/// MIR is available and the local index is in range.
fn local_snippet<'tcx>(
    tcx: TyCtxt<'tcx>,
    fn_def_id: Option<DefId>,
    mir_local: usize,
) -> Option<String> {
    let fn_def_id = fn_def_id?;
    if !tcx.is_mir_available(fn_def_id) {
        // A required trait method has no MIR, but its parameters have names.
        if !matches!(tcx.def_kind(fn_def_id), DefKind::Fn | DefKind::AssocFn) {
            return None;
        }
        let ident = tcx
            .fn_arg_idents(fn_def_id)
            .get(mir_local.checked_sub(1)?)?
            .as_ref()?;
        return Some(ident.name.to_string());
    }
    let body = tcx.optimized_mir(fn_def_id);
    if mir_local >= body.local_decls.len() {
        return None;
    }
    let local = rustc_middle::mir::Local::from_usize(mir_local);
    let span = body.local_decls[local].source_info.span;
    tcx.sess.source_map().span_to_snippet(span).ok()
}

pub(crate) trait RenderPlace {
    fn display_user_friendly<'tcx>(
        &self,
        tcx: TyCtxt<'tcx>,
        struct_def_id: Option<DefId>,
        fn_def_id: Option<DefId>,
    ) -> String;
}
impl RenderPlace for ContractPlace {
    fn display_user_friendly<'tcx>(
        &self,
        tcx: TyCtxt<'tcx>,
        struct_def_id: Option<DefId>,
        fn_def_id: Option<DefId>,
    ) -> String {
        let base = match self.base {
            PlaceBase::Return | PlaceBase::Local(0) => "return".to_string(),
            PlaceBase::Arg(idx) => local_snippet(tcx, fn_def_id, idx + 1)
                .filter(|s| !s.is_empty())
                .unwrap_or_else(|| format!("arg{}", idx)),
            PlaceBase::Local(n) => {
                local_snippet(tcx, fn_def_id, n).unwrap_or_else(|| format!("arg{n}"))
            }
        };
        let base = base.strip_prefix("&mut ").unwrap_or(&base);
        let mut result = base.strip_prefix('&').unwrap_or(base).to_owned();
        for projection in &self.projections {
            match projection {
                ContractProjection::Deref => result = format!("mem({result})"),
                ContractProjection::Field { index } => {
                    let field_name =
                        crate::util::name::resolve_field_name(tcx, index, struct_def_id);
                    if result.is_empty() {
                        result = field_name;
                    } else {
                        result.push_str(&format!(".{}", field_name));
                    }
                }
                ContractProjection::Downcast { variant_name, .. } => {
                    if variant_name == "Some" {
                        result = format!("unwrap_if_some({result})");
                    } else {
                        result.push_str(&format!(".{variant_name}"));
                    }
                }
                ContractProjection::ForEach => {
                    result = format!("iter({result})");
                }
            }
        }
        result
    }
}

pub(crate) trait RenderPredicate<'tcx> {
    fn display_user_friendly(
        &self,
        tcx: TyCtxt<'tcx>,
        struct_def_id: Option<DefId>,
        fn_def_id: Option<DefId>,
    ) -> String;
}
impl<'tcx> RenderPredicate<'tcx> for NumericPredicate<'tcx> {
    fn display_user_friendly(
        &self,
        tcx: TyCtxt<'tcx>,
        struct_def_id: Option<DefId>,
        fn_def_id: Option<DefId>,
    ) -> String {
        self.display_with(|expr| display_expr_user_friendly(expr, tcx, struct_def_id, fn_def_id))
    }
}

pub(crate) fn display_expr_user_friendly<'tcx>(
    expr: &ContractExpr<'tcx>,
    tcx: TyCtxt<'tcx>,
    struct_def_id: Option<DefId>,
    fn_def_id: Option<DefId>,
) -> String {
    match expr {
        ContractExpr::Const(n) => format!("{n}"),
        ContractExpr::ConstParam { name, .. } => name.clone(),
        ContractExpr::Place(p) => p.display_user_friendly(tcx, struct_def_id, fn_def_id),
        ContractExpr::SizeOf(ty) => format!("size_of({ty})"),
        ContractExpr::AlignOf(ty) => format!("align_of({ty})"),
        ContractExpr::Len(e, _) => format!(
            "{}.len()",
            display_expr_user_friendly(e, tcx, struct_def_id, fn_def_id)
        ),
        ContractExpr::IsEmpty(e, _) => format!(
            "{}.is_empty()",
            display_expr_user_friendly(e, tcx, struct_def_id, fn_def_id)
        ),
        ContractExpr::IndexAccess { slice, index } => {
            format!(
                "{}[{}]",
                display_expr_user_friendly(slice, tcx, struct_def_id, fn_def_id),
                display_expr_user_friendly(index, tcx, struct_def_id, fn_def_id),
            )
        }
        ContractExpr::Binary { op, lhs, rhs } => {
            let lhs_str = display_expr_user_friendly(lhs, tcx, struct_def_id, fn_def_id);
            let rhs_str = display_expr_user_friendly(rhs, tcx, struct_def_id, fn_def_id);
            let op_str = match op {
                BinOp::Min => return format!("min({lhs_str}, {rhs_str})"),
                BinOp::Max => return format!("max({lhs_str}, {rhs_str})"),
                BinOp::Add => "+",
                BinOp::Sub => "-",
                BinOp::Mul => "*",
                BinOp::Div => "/",
                BinOp::Rem => "%",
                BinOp::BitAnd => "&",
                BinOp::BitOr => "|",
                BinOp::BitXor => "^",
            };
            format!("{lhs_str} {op_str} {rhs_str}")
        }
        ContractExpr::Unary { op, expr } => {
            let op_str = match op {
                UnaryOp::Not => "!",
                UnaryOp::Neg => "-",
            };
            format!(
                "{}{}",
                op_str,
                display_expr_user_friendly(expr, tcx, struct_def_id, fn_def_id),
            )
        }
        ContractExpr::If {
            cond,
            then_expr,
            else_expr,
        } => {
            format!(
                "if {} {{ {} }} else {{ {} }}",
                cond.display_user_friendly(tcx, struct_def_id, fn_def_id),
                display_expr_user_friendly(then_expr, tcx, struct_def_id, fn_def_id),
                display_expr_user_friendly(else_expr, tcx, struct_def_id, fn_def_id),
            )
        }
        _ => format!("{:?}", expr),
    }
}

pub(crate) trait RenderArg<'tcx> {
    fn display_for_report(
        &self,
        tcx: TyCtxt<'tcx>,
        struct_def_id: Option<DefId>,
        fn_def_id: Option<DefId>,
    ) -> String;
}
impl<'tcx> RenderArg<'tcx> for PropertyArg<'tcx> {
    fn display_for_report(
        &self,
        tcx: TyCtxt<'tcx>,
        struct_def_id: Option<DefId>,
        fn_def_id: Option<DefId>,
    ) -> String {
        match self {
            PropertyArg::Ty(ty) => format!("{}", ty),
            PropertyArg::Expr(expr) => {
                display_expr_user_friendly(expr, tcx, struct_def_id, fn_def_id)
            }
            PropertyArg::ForEach(expr) => format!(
                "iter({})",
                display_expr_user_friendly(expr, tcx, struct_def_id, fn_def_id)
            ),
            PropertyArg::Predicates(preds) => {
                let p: Vec<_> = preds
                    .iter()
                    .map(|pred| pred.display_user_friendly(tcx, struct_def_id, fn_def_id))
                    .collect();
                p.join(" && ")
            }
            PropertyArg::Ident(s) => s.clone(),
            PropertyArg::Bool(name, value) => format!("{name} = {value}"),
            PropertyArg::Region(r) => r.to_string(),
        }
    }
}

pub(crate) trait RenderProperty<'tcx> {
    fn display_for_report(
        &self,
        tcx: TyCtxt<'tcx>,
        struct_def_id: Option<DefId>,
        fn_def_id: Option<DefId>,
    ) -> String;
    fn expanded_atom(
        &self,
        tcx: TyCtxt<'tcx>,
        struct_def_id: Option<DefId>,
        fn_def_id: Option<DefId>,
    ) -> (String, String);
}
impl<'tcx> RenderProperty<'tcx> for Property<'tcx> {
    fn display_for_report(
        &self,
        tcx: TyCtxt<'tcx>,
        struct_def_id: Option<DefId>,
        fn_def_id: Option<DefId>,
    ) -> String {
        // Compound property (e.g. `Ptr2Ref`, `Deref`, user `pred!`): show
        // it as a single `name(args)` entry instead of its underlying primitives.
        if let Some(origin) = self.origin() {
            return format!("{}({})", origin.name, origin.args.join(", "));
        }

        self.format_call(&self.report_args(
            |e| display_expr_user_friendly(e, tcx, struct_def_id, fn_def_id),
            |a| a.display_for_report(tcx, struct_def_id, fn_def_id),
        ))
    }

    fn expanded_atom(
        &self,
        tcx: TyCtxt<'tcx>,
        struct_def_id: Option<DefId>,
        fn_def_id: Option<DefId>,
    ) -> (String, String) {
        self.explain_atom(self.report_args(
            |e| display_expr_user_friendly(e, tcx, struct_def_id, fn_def_id),
            |a| a.display_for_report(tcx, struct_def_id, fn_def_id),
        ))
    }
}

/// Resolve a call-site argument expression to its display form, following the
/// compound parameter's declared role so internal placeholders (e.g. `Arg_0` from a
/// JSON contract) render as the actual parameter name.
pub(super) fn compound_arg(tcx: TyCtxt<'_>, def_id: DefId, param_ty: &str, expr: &Expr) -> String {
    match param_ty {
        "Ptr" => {
            let arg = super::resolve::parse_target_arg(tcx, def_id, expr);
            // For a resolved field place, show the field name (e.g. `ptr` in
            // `self.ptr`) rather than the internal `arg1.0` form.
            if let Some(ContractExpr::Place(place)) = arg.expr()
                && let Some(name) = super::place::field_name_from_place(tcx, def_id, place)
            {
                return name;
            }
            arg.display_for_report(tcx, None, Some(def_id))
        }
        "Ty" => super::resolve::parse_type(tcx, def_id, expr, "compound")
            .map(|ty| ty.to_string())
            .unwrap_or_else(|| render_expr_src(expr)),
        "Expr" => {
            let ce = super::resolve::bind_numeric(tcx, def_id, expr);
            display_expr_user_friendly(&ce, tcx, None, Some(def_id))
        }
        _ => render_expr_src(expr),
    }
}
