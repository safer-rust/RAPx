//! Direct safe equivalents for unsafe operations with known types and reference sources.

#[cfg(not(rapx_ty_kind_ref))]
use crate::compat::TyKindRef as _;
use crate::util::dashboard::Task;
use crate::{
    compat::typing_env_post_analysis, def_ids::intrinsic_api, target_filter::TargetFilter,
    util::mir_utils,
};
use rustc_ast::ast::{BorrowKind, LitKind};
use rustc_hir::{
    Expr, ExprKind, HirId, Mutability,
    def::Res,
    def_id::DefId,
    intravisit::{self, Visitor},
};
use rustc_middle::ty::{FloatTy, Ty, TyCtxt, TyKind, TypeckResults, UintTy};

fn float_bits(source: Ty<'_>, target: Ty<'_>) -> bool {
    matches!(
        (source.kind(), target.kind()),
        (TyKind::Float(FloatTy::F32), TyKind::Uint(UintTy::U32))
            | (TyKind::Float(FloatTy::F64), TyKind::Uint(UintTy::U64))
    )
}

fn native_bytes(ty: Ty<'_>) -> bool {
    matches!(
        ty.kind(),
        TyKind::Int(_) | TyKind::Uint(_) | TyKind::Float(FloatTy::F32 | FloatTy::F64)
    )
}

fn byte_array_for<'tcx>(
    tcx: TyCtxt<'tcx>,
    owner: DefId,
    array: Ty<'tcx>,
    scalar: Ty<'tcx>,
) -> bool {
    native_bytes(scalar)
        && matches!(array.kind_ref(), TyKind::Array(element, count)
            if *element == tcx.types.u8
                && count.try_to_target_usize(tcx).zip(mir_utils::layout_of_ty(tcx, owner, scalar))
                    .is_some_and(|(count, layout)| count == layout.size.bytes()))
}

fn replacement<'tcx>(
    tcx: TyCtxt<'tcx>,
    owner: DefId,
    source: Ty<'tcx>,
    target: Ty<'tcx>,
    argument: &str,
) -> Option<String> {
    if source.is_integral()
        && target.is_integral()
        && mir_utils::layout_of_ty(tcx, owner, source)
            .zip(mir_utils::layout_of_ty(tcx, owner, target))
            .is_some_and(|(source, target)| source.size == target.size)
    {
        return Some(format!(
            "(::core::convert::identity::<::core::primitive::{source}>({argument}) as ::core::primitive::{target})"
        ));
    }
    if let (TyKind::RawPtr(from, from_mut), TyKind::RawPtr(to, to_mut)) =
        (source.kind_ref(), target.kind_ref())
        && from_mut == to_mut
        && from.is_sized(tcx, typing_env_post_analysis(tcx, owner))
        && to.is_sized(tcx, typing_env_post_analysis(tcx, owner))
    {
        return Some(format!(
            "::core::convert::identity::<{source}>({argument}).cast::<{to}>()"
        ));
    }
    let (ty, method) = if float_bits(source, target) {
        (source, "to_bits")
    } else if float_bits(target, source) {
        (target, "from_bits")
    } else if byte_array_for(tcx, owner, source, target) {
        (target, "from_ne_bytes")
    } else if byte_array_for(tcx, owner, target, source) {
        (source, "to_ne_bytes")
    } else {
        return None;
    };
    // Qualified calls retain the transmute's type context, including for unsuffixed literals.
    Some(format!("::core::primitive::{ty}::{method}({argument})"))
}

struct UnsafeApis<'tcx> {
    tcx: TyCtxt<'tcx>,
    owner: DefId,
    typeck: &'tcx TypeckResults<'tcx>,
    count: usize,
}

fn zero_value<'tcx>(tcx: TyCtxt<'tcx>, ty: Ty<'tcx>) -> Option<String> {
    Some(match ty.kind_ref() {
        TyKind::Int(_) | TyKind::Uint(_) => format!("0{ty}"),
        TyKind::Float(FloatTy::F32 | FloatTy::F64) => format!("0.0{ty}"),
        TyKind::Bool => "false".into(),
        TyKind::Char => "'\\0'".into(),
        TyKind::Array(element, count) => format!(
            "[{}; {}]",
            zero_value(tcx, *element)?,
            count.try_to_target_usize(tcx)?
        ),
        _ => return None,
    })
}

impl<'tcx> UnsafeApis<'tcx> {
    fn source(&self, expr: &Expr<'tcx>) -> Option<String> {
        (!expr.span.from_expansion())
            .then(|| self.tcx.sess.source_map().span_to_snippet(expr.span).ok())
            .flatten()
    }

    fn local(&self, expr: &Expr<'tcx>) -> Option<HirId> {
        let ExprKind::Path(path) = &expr.kind else {
            return None;
        };
        match self.typeck.qpath_res(path, expr.hir_id) {
            Res::Local(id) => Some(id),
            _ => None,
        }
    }

    fn reference(&self, expr: &Expr<'tcx>, mutable: bool) -> Option<Ty<'tcx>> {
        let TyKind::Ref(_, inner, mutability) = self.typeck.expr_ty(expr).kind_ref() else {
            return None;
        };
        let TyKind::RawPtr(pointee, _) = self.typeck.expr_ty_adjusted(expr).kind_ref() else {
            return None;
        };
        (*inner == *pointee && (!mutable || *mutability == Mutability::Mut)).then_some(*inner)
    }

    fn borrowed_local(&self, expr: &Expr<'tcx>) -> Option<HirId> {
        if let ExprKind::AddrOf(BorrowKind::Ref, Mutability::Mut, place) = expr.kind {
            self.local(place)
        } else {
            self.local(expr)
        }
    }

    fn suggestion(&self, expr: &Expr<'tcx>) -> Option<(&'static str, String)> {
        let ExprKind::Call(callee, args) = expr.kind else {
            return None;
        };
        let TyKind::FnDef(did, _) = self.typeck.expr_ty(callee).kind_ref() else {
            return None;
        };
        if intrinsic_api::intrinsic_name(self.tcx, Some(*did))
            .is_some_and(|name| name.as_str() == "transmute")
        {
            let [argument] = args else {
                return None;
            };
            return replacement(
                self.tcx,
                self.owner,
                self.typeck.expr_ty_adjusted(argument),
                self.typeck.expr_ty(expr),
                &self.source(argument)?,
            )
            .map(|replacement| ("transmute", replacement));
        }
        if self.tcx.lang_items().sized_trait()?.krate != did.krate {
            return None;
        }
        let path = self.tcx.def_path(*did).to_string_no_crate_verbose();
        match (path.trim_start_matches("::"), args) {
            ("mem::zeroed", []) => {
                zero_value(self.tcx, self.typeck.expr_ty(expr)).map(|value| ("zeroed", value))
            }
            ("ptr::replace", [reference, value]) => {
                self.reference(reference, true)?;
                let local = self.borrowed_local(reference)?;
                // Extending the mutable borrow across a call or an access to its source can change borrow checking.
                if !matches!(value.kind, ExprKind::Lit(_))
                    && self.local(value).is_none_or(|id| id == local)
                {
                    return None;
                }
                Some((
                    "ptr::replace",
                    format!(
                        "::core::mem::replace({}, {})",
                        self.source(reference)?,
                        self.source(value)?
                    ),
                ))
            }
            ("ptr::swap", [left, right]) => {
                let ty = self.reference(left, true)?;
                if self.reference(right, true)? != ty
                    || self.borrowed_local(left)? == self.borrowed_local(right)?
                {
                    return None;
                }
                Some((
                    "ptr::swap",
                    format!(
                        "::core::mem::swap({}, {})",
                        self.source(left)?,
                        self.source(right)?
                    ),
                ))
            }
            ("ptr::read" | "ptr::read_unaligned", [reference]) => {
                let ty = self.reference(reference, false)?;
                if !self
                    .tcx
                    .type_is_copy_modulo_regions(typing_env_post_analysis(self.tcx, self.owner), ty)
                {
                    return None;
                }
                let api = if path.ends_with("read_unaligned") {
                    "ptr::read_unaligned"
                } else {
                    "ptr::read"
                };
                Some((api, format!("*({})", self.source(reference)?)))
            }
            ("ptr::write" | "ptr::write_unaligned", [reference, value]) => {
                let ty = self.reference(reference, true)?;
                let local = self.borrowed_local(reference)?;
                if !self
                    .tcx
                    .type_is_copy_modulo_regions(typing_env_post_analysis(self.tcx, self.owner), ty)
                    || (!matches!(value.kind, ExprKind::Lit(_))
                        && self.local(value).is_none_or(|id| id == local))
                {
                    return None;
                }
                let api = if path.ends_with("write_unaligned") {
                    "ptr::write_unaligned"
                } else {
                    "ptr::write"
                };
                Some((
                    api,
                    format!(
                        "{{ *({}) = {}; }}",
                        self.source(reference)?,
                        self.source(value)?
                    ),
                ))
            }
            ("slice::raw::from_raw_parts" | "slice::raw::from_raw_parts_mut", [reference, len]) => {
                if !matches!(len.kind, ExprKind::Lit(lit) if matches!(lit.node, LitKind::Int(value, _) if value.get() == 1))
                {
                    return None;
                }
                let mutable = path.ends_with("_mut");
                self.reference(reference, mutable)?;
                let (api, safe) = if mutable {
                    ("slice::from_raw_parts_mut", "from_mut")
                } else {
                    ("slice::from_raw_parts", "from_ref")
                };
                Some((
                    api,
                    format!("::core::slice::{safe}({})", self.source(reference)?),
                ))
            }
            _ => None,
        }
    }
}

impl<'tcx> Visitor<'tcx> for UnsafeApis<'tcx> {
    fn visit_expr(&mut self, expr: &'tcx Expr<'tcx>) {
        if !expr.span.from_expansion()
            && let Some((api, replacement)) = self.suggestion(expr)
        {
            super::diagnostics::report_source_span(
                self.tcx,
                &format!(
                    "[deslopify] {} can replace {api} with a safe API",
                    self.tcx.def_path_str(self.owner)
                ),
                &format!("replace with `{replacement}`; no additional runtime checks"),
                expr.span,
            );
            self.count += 1;
        }
        intravisit::walk_expr(self, expr);
    }
}

pub(super) fn report(tcx: TyCtxt<'_>, filter: TargetFilter<'_>) -> usize {
    let mut count = 0;
    for owner in tcx.hir_body_owners() {
        if !filter.matches(tcx, owner.to_def_id()) || tcx.def_span(owner).from_expansion() {
            continue;
        }
        let _task = Task::start(tcx, owner.to_def_id(), "checking unsafe APIs");
        let body = tcx.hir_body_owned_by(owner);
        let mut visitor = UnsafeApis {
            tcx,
            owner: owner.to_def_id(),
            typeck: tcx.typeck_body(body.id()),
            count: 0,
        };
        visitor.visit_body(body);
        count += visitor.count;
    }
    count
}
