//! User-facing rendering of contract data structures.
//!
//! Converts `ContractPlace`, `ContractExpr`, `NumericPredicate`, `PropertyArg`
//! and `Property` into readable strings for reports and debug output.  Kept
//! separate from the data model (`types.rs`) so the model stays
//! presentation-free.

use rustc_hir::def::DefKind;
use rustc_hir::def_id::DefId;
use rustc_middle::ty::TyCtxt;

use super::{
    BinOp, ContractExpr, ContractPlace, ContractProjection, NumericPredicate, PlaceBase, Property,
    PropertyArg, PropertyKind, UnaryOp,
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

impl ContractPlace {
    pub(crate) fn display_user_friendly<'tcx>(
        &self,
        tcx: TyCtxt<'tcx>,
        struct_def_id: Option<DefId>,
        fn_def_id: Option<DefId>,
    ) -> String {
        let has_projections = !self.projections.is_empty();

        let base_str = match self.base {
            PlaceBase::Return => {
                if has_projections {
                    String::new()
                } else {
                    "return".to_string()
                }
            }
            PlaceBase::Arg(idx) => local_snippet(tcx, fn_def_id, idx + 1)
                .filter(|s| !s.is_empty())
                .unwrap_or_else(|| format!("arg{}", idx)),
            PlaceBase::Local(n) => {
                if n == 0 {
                    "return".to_string()
                } else {
                    local_snippet(tcx, fn_def_id, n).unwrap_or_else(|| format!("arg{}", n))
                }
            }
        };

        let base_str = base_str
            .strip_prefix("&mut ")
            .unwrap_or(&base_str)
            .to_string();
        let base_str = base_str.strip_prefix("&").unwrap_or(&base_str).to_string();

        if self.projections.is_empty() {
            return base_str;
        }

        let mut result = base_str;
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

impl<'tcx> NumericPredicate<'tcx> {
    pub(crate) fn display_user_friendly(
        &self,
        tcx: TyCtxt<'tcx>,
        struct_def_id: Option<DefId>,
        fn_def_id: Option<DefId>,
    ) -> String {
        self.display_with(|expr| display_expr_user_friendly(expr, tcx, struct_def_id, fn_def_id))
    }

    pub(crate) fn display_with(&self, operand: impl Fn(&ContractExpr<'tcx>) -> String) -> String {
        format!("{} {} {}", operand(&self.lhs), self.op, operand(&self.rhs))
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

impl<'tcx> PropertyArg<'tcx> {
    pub(crate) fn display_for_report(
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

impl<'tcx> Property<'tcx> {
    pub(crate) fn display_for_report(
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

        self.format_call(&self.report_args(tcx, struct_def_id, fn_def_id))
    }

    pub(crate) fn expanded_atom(
        &self,
        tcx: TyCtxt<'tcx>,
        struct_def_id: Option<DefId>,
        fn_def_id: Option<DefId>,
    ) -> (String, String) {
        let kind = self.kind().expect("atom property");
        let args = self.report_args(tcx, struct_def_id, fn_def_id);
        let call = match (kind, args.as_slice()) {
            (PropertyKind::SubsliceTransmute, [src, dst]) => {
                format!("{kind:?}([{src}], [{dst}])")
            }
            (PropertyKind::Alive, [ptr, lt]) => {
                format!("{kind:?}({ptr}, '{})", lt.trim_start_matches('\''))
            }
            (_, []) => format!("{kind:?}()"),
            _ => self.format_call(&args),
        };
        let meaning = match kind {
            PropertyKind::ValidCString => self
                .cstr_input(|_| Some(()))
                .map(|input| safety_tags::spec::render_template(input.mode().meaning(), &args))
                .unwrap_or_else(|| "(unresolved contract)".to_string()),
            PropertyKind::InBound => match (
                self.args().first().and_then(PropertyArg::expr),
                args.as_slice(),
            ) {
                (Some(ContractExpr::IndexAccess { .. }), [s, i])
                    if matches!(self.args().first(), Some(PropertyArg::ForEach(_))) =>
                {
                    format!("for each index in {i}, the selected range is within {s}")
                }
                (Some(ContractExpr::IndexAccess { .. }), [s, i]) => format!("0 <= {i} < {s}.len()"),
                (Some(ContractExpr::Place(_)), _) => kind.render_meaning(&args),
                _ => call.clone(),
            },
            _ => kind.render_meaning(&args),
        };
        (call, meaning)
    }

    /// Render a numeric conjunction once, retaining each comparison for the explanation.
    fn report_args(
        &self,
        tcx: TyCtxt<'tcx>,
        struct_def_id: Option<DefId>,
        fn_def_id: Option<DefId>,
    ) -> Vec<String> {
        if self.kind() == Some(PropertyKind::InBound)
            && let Some(ContractExpr::IndexAccess { slice, index }) =
                self.args().first().and_then(PropertyArg::expr)
        {
            let s = display_expr_user_friendly(slice, tcx, struct_def_id, fn_def_id);
            let s = s
                .strip_prefix("&mut ")
                .or_else(|| s.strip_prefix('&'))
                .unwrap_or(&s);
            return vec![
                s.to_owned(),
                display_expr_user_friendly(index, tcx, struct_def_id, fn_def_id),
            ];
        }
        if let [PropertyArg::Predicates(preds)] = self.args() {
            return preds
                .iter()
                .map(|pred| pred.display_user_friendly(tcx, struct_def_id, fn_def_id))
                .collect();
        }
        self.args()
            .iter()
            .map(|arg| arg.display_for_report(tcx, struct_def_id, fn_def_id))
            .collect()
    }

    fn format_call(&self, args: &[String]) -> String {
        let Some(kind) = self.kind() else {
            return if matches!(self, Property::And(_)) {
                "And"
            } else {
                "Or"
            }
            .into();
        };
        match (kind, args) {
            (PropertyKind::LoopEntryRangeEq, [dst, src, start, end]) => {
                format!("mem({dst}, {start}..{end}) == mem({src}, {start}..{end})@loop_entry")
            }
            (PropertyKind::NonOverlapPrefix, [array, prefix, other]) => {
                format!("NonOverlap({array}[..{prefix}], {array}[{other}])")
            }
            (PropertyKind::NonOverlapPrefix, [array, prefix]) => {
                format!("NonOverlap({array}[..{prefix}])")
            }
            (PropertyKind::IndicesInBound, [array, length, prefix]) => {
                format!("{kind:?}({array}[..{prefix}], {length})")
            }
            (_, []) => format!("{kind:?}"),
            _ => format!("{kind:?}({})", args.join(", ")),
        }
    }
}
