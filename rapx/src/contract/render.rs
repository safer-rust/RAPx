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
    PropertyArg, PropertyKind, RelOp, UnaryOp,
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
                ContractProjection::Deref => result = format!("Deref({result})"),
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
                        result = format!("UnwrapIfSome({result})");
                    } else {
                        result.push_str(&format!(".{variant_name}"));
                    }
                }
                ContractProjection::ForEach => {
                    result = format!("Iter({result})");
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
        let op_str = match self.op {
            RelOp::Eq => "==",
            RelOp::Ne => "!=",
            RelOp::Lt => "<",
            RelOp::Le => "<=",
            RelOp::Gt => ">",
            RelOp::Ge => ">=",
        };
        format!("{} {op_str} {}", operand(&self.lhs), operand(&self.rhs))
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
        ContractExpr::LoopCount => "LoopCount()".into(),
        ContractExpr::ValueBeforeLoop(e) => format!(
            "ValueBeforeLoop({})",
            display_expr_user_friendly(e, tcx, struct_def_id, fn_def_id)
        ),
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
                "Iter({})",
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
            PropertyArg::Region(r) => format!("'{r}"),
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

        let kind_str = match self.kind() {
            Some(k) => format!("{k:?}"),
            None => {
                if matches!(self, Property::And(_)) {
                    "And".to_string()
                } else {
                    "Or".to_string()
                }
            }
        };

        if self.kind() == Some(PropertyKind::NonOverlapPrefix)
            && let [array, prefix, tail @ ..] = self.args()
        {
            let display =
                |arg: &PropertyArg<'tcx>| arg.display_for_report(tcx, struct_def_id, fn_def_id);
            let (array, prefix) = (display(array), display(prefix));
            return match tail {
                [other] => format!(
                    "NonOverlap({array}[..{prefix}], {array}[{}])",
                    display(other)
                ),
                _ => format!("NonOverlap({array}[..{prefix}])"),
            };
        }

        if self.kind() == Some(PropertyKind::IndicesInBound)
            && let [array, length, prefix] = self.args()
        {
            let display =
                |arg: &PropertyArg<'tcx>| arg.display_for_report(tcx, struct_def_id, fn_def_id);
            return format!(
                "{kind_str}({}[..{}], {})",
                display(array),
                display(prefix),
                display(length)
            );
        }

        if matches!(self.kind(), Some(PropertyKind::InBound))
            && let Some(ContractExpr::IndexAccess { slice, index }) =
                self.args().first().and_then(PropertyArg::expr)
        {
            let slice_str = display_expr_user_friendly(slice, tcx, struct_def_id, fn_def_id);
            let index_str = display_expr_user_friendly(index, tcx, struct_def_id, fn_def_id);
            return format!("{}({}, {})", kind_str, slice_str, index_str);
        }

        if matches!(self.kind(), Some(PropertyKind::ValidNum))
            && let Some(PropertyArg::Predicates(preds)) = self.args().first()
        {
            let inner: Vec<String> = preds
                .iter()
                .map(|pred| pred.display_user_friendly(tcx, struct_def_id, fn_def_id))
                .collect();
            if inner.is_empty() {
                return kind_str.to_string();
            }
            return format!("{}({})", kind_str, inner.join(", "));
        }

        let args: Vec<String> = self
            .args()
            .iter()
            .map(|arg| arg.display_for_report(tcx, struct_def_id, fn_def_id))
            .collect();
        if args.is_empty() {
            kind_str
        } else {
            format!("{}({})", kind_str, args.join(", "))
        }
    }
}
