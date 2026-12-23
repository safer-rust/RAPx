//! Expression / argument resolution: `syn::Expr` → semantic values.
//!
//! Bind safety-tags expressions to rustc places, methods and types.
use safety_tags::expression::{self, BinOp, Term, UnaryOp};

#[cfg(not(rapx_ty_kind_ref))]
use crate::compat::TyKindRef as _;
use crate::util::{
    fn_info::parse_expr_into_number,
    mir_utils,
    name::{access_ident_recursive, get_adt_self_ty, match_ty_with_ident},
};
use quote::ToTokens;
use rustc_hir::{def::DefKind, def_id::DefId};
use rustc_middle::ty::{
    GenericParamDefKind, IntTy, Ty, TyCtxt, TyKind, UintTy, fast_reject::SimplifiedType,
};
use syn::{Expr, Lit};

use super::place;
use super::{ContractExpr, ContractPlace, NumericPredicate, PlaceBase, PropertyArg, RelOp};

pub(crate) fn parse_contract_expr<'tcx>(
    tcx: TyCtxt<'tcx>,
    def_id: DefId,
    expr: &Expr,
    sp: &str,
) -> ContractExpr<'tcx> {
    if let Expr::MethodCall(expr_method) = expr
        && let Some(method) = resolve_method(
            tcx,
            def_id,
            &expr_method.receiver,
            &expr_method.method.to_string(),
        )
        && !tcx
            .opt_associated_item(method)
            .and_then(|item| item.impl_container(tcx))
            .is_some_and(|impl_id| {
                let self_ty = tcx.type_of(impl_id).skip_binder();
                matches!(self_ty.kind(), TyKind::Slice(_))
                    // A raw slice pointer's `len` is its slice length too.
                    || (expr_method.method == "len"
                        && matches!(self_ty.kind(), TyKind::RawPtr(pointee, _)
                            if matches!(pointee.kind(), TyKind::Slice(_))))
            })
    {
        return ContractExpr::MethodCall {
            receiver: Box::new(parse_contract_expr(tcx, def_id, &expr_method.receiver, sp)),
            method,
            args: expr_method
                .args
                .iter()
                .map(|arg| parse_contract_expr(tcx, def_id, arg, sp))
                .collect(),
        };
    }
    if let Expr::MethodCall(expr_method) = expr
        && expr_method.method == "len"
        && expr_method.args.is_empty()
    {
        return parse_len_call(tcx, def_id, &expr_method.receiver, sp);
    }

    // A place (fields, projections) or a const generic.
    if let Some(place) = place::parse_contract_place(tcx, def_id, expr) {
        return ContractExpr::Place(place);
    }
    if let Some(e) = parse_const_param(tcx, def_id, expr) {
        return e;
    }
    if let Some(value) = parse_expr_into_number(expr) {
        return ContractExpr::Const(value as u128);
    }
    // A `const` item (e.g. `CAPACITY` in `ValidNum(len <= CAPACITY)`).
    if let Expr::Path(expr_path) = expr
        && let Some(ident) = expr_path.path.get_ident()
        && let Some(value) = mir_utils::resolve_const_item_value(tcx, &ident.to_string())
    {
        return ContractExpr::Const(value);
    }
    rap_warn!(
        "Numeric expression in {:?} could not be resolved: {:?} (in {})",
        sp,
        expr,
        tcx.def_path_str(def_id)
    );
    ContractExpr::Unknown
}

pub(crate) fn parse_len_call<'tcx>(
    tcx: TyCtxt<'tcx>,
    def_id: DefId,
    receiver: &Expr,
    sp: &str,
) -> ContractExpr<'tcx> {
    let method = resolve_method(tcx, def_id, receiver, "len");
    ContractExpr::Len(
        Box::new(parse_contract_expr(tcx, def_id, receiver, sp)),
        method,
    )
}

/// Resolve an inherent method only when the receiver type selects one definition.
fn resolve_method(tcx: TyCtxt<'_>, def_id: DefId, receiver: &Expr, name: &str) -> Option<DefId> {
    if matches!(receiver, Expr::Path(path) if path.path.is_ident("self")) {
        let impl_id = tcx.opt_associated_item(def_id)?.impl_container(tcx)?;
        if let Some(method) = tcx
            .associated_items(impl_id)
            .in_definition_order()
            .find(|item| item.is_method() && item.name().as_str() == name)
        {
            return Some(method.def_id);
        }
        // A type can split its inherent methods across several impl blocks.
        return resolve_inherent_method(tcx, tcx.type_of(impl_id).skip_binder(), name);
    }
    let receiver_ty = if let Expr::Path(path) = receiver
        && let Some(index) = path
            .path
            .get_ident()
            .and_then(|name| name.to_string().strip_prefix("Arg_")?.parse::<usize>().ok())
        && matches!(tcx.def_kind(def_id), DefKind::Fn | DefKind::AssocFn)
    {
        *tcx.fn_sig(def_id)
            .skip_binder()
            .inputs()
            .skip_binder()
            .get(index)?
    } else {
        place::typed_contract_place(tcx, def_id, receiver)?.1
    };
    resolve_inherent_method(tcx, receiver_ty, name)
}

pub(super) fn resolve_inherent_method<'tcx>(
    tcx: TyCtxt<'tcx>,
    receiver_ty: Ty<'tcx>,
    name: &str,
) -> Option<DefId> {
    let receiver_ty = receiver_ty.peel_refs();
    let impls = match receiver_ty.kind() {
        TyKind::Adt(adt, _) => tcx.inherent_impls(adt.did()),
        TyKind::Slice(_) => tcx.incoherent_impls(SimplifiedType::Slice),
        _ => return None,
    };
    let mut methods = impls
        .iter()
        .filter(|impl_id| {
            let self_ty = tcx.type_of(**impl_id).skip_binder();
            self_ty == receiver_ty
                || matches!((self_ty.kind(), receiver_ty.kind()), (TyKind::Slice(elem), TyKind::Slice(_))
                    if matches!(elem.kind(), TyKind::Param(_)))
        })
        .flat_map(|impl_id| {
            tcx.associated_items(*impl_id)
                .in_definition_order()
                .filter(move |item| item.is_method() && item.name().as_str() == name)
                .map(|item| item.def_id)
        });
    let method = methods.next()?;
    methods.next().is_none().then_some(method)
}

pub(crate) fn resolve_type_name<'tcx>(
    tcx: TyCtxt<'tcx>,
    def_id: DefId,
    name: &str,
) -> Option<Ty<'tcx>> {
    if name == "Self" {
        // `Self` refers to the type owning `def_id`: for an ADT (struct/enum/
        // union) it is the type itself (`tcx.type_of`), for a function it is
        // the receiver (the first input of the signature).
        return match tcx.def_kind(def_id) {
            DefKind::Struct | DefKind::Enum | DefKind::Union => {
                Some(tcx.type_of(def_id).skip_binder())
            }
            _ => {
                let sig = tcx.fn_sig(def_id).skip_binder();
                sig.inputs().skip_binder().first().copied()
            }
        };
    }
    match_ty_with_ident(tcx, def_id, name.to_string())
}

pub(crate) fn int_type_min_max<'tcx>(tcx: TyCtxt<'tcx>, ty: Ty<'tcx>) -> Option<(u128, u128)> {
    let bits: u32 = match ty.kind() {
        rustc_middle::ty::TyKind::Uint(ut) => match ut {
            UintTy::U8 => 8,
            UintTy::U16 => 16,
            UintTy::U32 => 32,
            UintTy::U64 => 64,
            UintTy::U128 => 128,
            UintTy::Usize => tcx.data_layout.pointer_size().bits() as u32,
        },
        rustc_middle::ty::TyKind::Int(it) => match it {
            IntTy::I8 => 8,
            IntTy::I16 => 16,
            IntTy::I32 => 32,
            IntTy::I64 => 64,
            IntTy::I128 => 128,
            IntTy::Isize => tcx.data_layout.pointer_size().bits() as u32,
        },
        _ => return None,
    };
    match ty.kind() {
        rustc_middle::ty::TyKind::Uint(_) => {
            let max = if bits == 128 {
                u128::MAX
            } else {
                (1u128 << bits) - 1
            };
            Some((0, max))
        }
        rustc_middle::ty::TyKind::Int(_) => {
            let max = (1u128 << (bits - 1)) - 1;
            let min = max + 1;
            Some((min, max))
        }
        _ => None,
    }
}

pub(super) fn parse_const_param<'tcx>(
    tcx: TyCtxt<'tcx>,
    def_id: DefId,
    expr: &Expr,
) -> Option<ContractExpr<'tcx>> {
    let Expr::Path(expr_path) = expr else {
        return None;
    };
    let ident = expr_path.path.get_ident()?.to_string();
    let mut generics = Some(tcx.generics_of(def_id));
    while let Some(current) = generics {
        if let Some(param) = current.own_params.iter().find(|param| {
            matches!(param.kind, GenericParamDefKind::Const { .. }) && param.name.as_str() == ident
        }) {
            return Some(ContractExpr::ConstParam {
                index: param.index,
                name: ident,
            });
        }
        generics = current.parent.map(|parent| tcx.generics_of(parent));
    }
    None
}

pub(crate) fn parse_type<'tcx>(
    tcx: TyCtxt<'tcx>,
    def_id: DefId,
    expr: &Expr,
    sp: &str,
) -> Option<Ty<'tcx>> {
    if let Expr::Path(path) = expr
        && path.qself.is_none()
        && path.path.segments.len() == 2
        && path.path.segments[0].ident == "Self"
    {
        // Resolve the named associated type on the declaring trait. The
        // method's return type may be unrelated or already normalized.
        let member = &path.path.segments[1];
        if !member.arguments.is_empty() {
            return None;
        }
        let method = tcx.opt_associated_item(def_id)?;
        let owner = method.trait_item_def_id().unwrap_or(def_id);
        let trait_id = tcx.trait_of_assoc(owner)?;
        let assoc = tcx
            .associated_items(trait_id)
            .in_definition_order()
            .find(|item| item.is_type() && member.ident == item.name().as_str())?;
        if !tcx.generics_of(assoc.def_id).own_params.is_empty() {
            return None;
        }
        if let Some(impl_id) = method.impl_container(tcx) {
            let impl_type = *tcx.impl_item_implementor_ids(impl_id).get(&assoc.def_id)?;
            return Some(tcx.type_of(impl_type).skip_binder());
        }
        let args = rustc_middle::ty::GenericArgs::identity_for_item(tcx, trait_id);
        return Some(Ty::new_projection_from_args(
            tcx,
            rustc_middle::ty::IsRigid::No,
            assoc.def_id,
            args,
        ));
    }
    if let Expr::Verbatim(ts) = expr {
        let syn_ty = syn::parse2::<syn::Type>(ts.clone()).ok();
        // A slice type `[T]` (e.g. `ValidTransmute([u8], str)`): resolve the
        // element type and rebuild it as `TyKind::Slice`.
        if let Some(syn::Type::Slice(slice)) = &syn_ty {
            let Some(elem_name) = outermost_type_ident(&slice.elem) else {
                rap_debug!("Incorrect expression for the type of {:?} Tag!", sp);
                return None;
            };
            let Some(elem) = resolve_ty_ident(tcx, def_id, &elem_name) else {
                rap_debug!("Cannot get type in {:?} Tag!", sp);
                return None;
            };
            return Some(Ty::new_slice(tcx, elem));
        }
        // Preserve the length in the type. An unknown length is not zero.
        if let Some(syn::Type::Array(array)) = &syn_ty {
            let elem = parse_type(
                tcx,
                def_id,
                &Expr::Verbatim(array.elem.to_token_stream()),
                sp,
            )?;
            if let Expr::Lit(lit) = &array.len
                && let Lit::Int(n) = &lit.lit
            {
                return Some(Ty::new_array(tcx, elem, n.base10_parse().ok()?));
            }
            let ContractExpr::ConstParam { index, .. } =
                parse_const_param(tcx, def_id, &array.len)?
            else {
                return None;
            };
            let param = tcx.generics_of(def_id).param_at(index as usize, tcx);
            let len = rustc_middle::ty::Const::new_param(
                tcx,
                rustc_middle::ty::ParamConst::new(index, param.name),
            );
            return Some(Ty::new_array_with_const_len(tcx, elem, len));
        }
        let name = syn_ty.and_then(|ty| outermost_type_ident(&ty));
        let Some(name) = name else {
            rap_debug!("Incorrect expression for the type of {:?} Tag!", sp);
            return None;
        };
        let ty = resolve_ty_ident(tcx, def_id, &name);
        if ty.is_none() {
            rap_debug!("Cannot get type in {:?} Tag!", sp);
        }
        return ty;
    }

    if let Expr::Path(expr_path) = expr
        && expr_path.path.segments.len() > 1
        && let Some(last) = expr_path.path.segments.last()
    {
        return resolve_ty_ident(tcx, def_id, &last.ident.to_string());
    }

    let Some((ty_ident, _)) = access_ident_recursive(expr) else {
        rap_debug!("Incorrect expression for the type of {:?} Tag!", sp);
        return None;
    };
    let ty = resolve_ty_ident(tcx, def_id, &ty_ident);
    if ty.is_none() {
        rap_debug!("Cannot get type in {:?} Tag!", sp);
    }
    ty
}

/// Resolve a type identifier to a `Ty`, handling the `Self` keyword (which
/// [`match_ty_with_ident`] does not understand) by delegating to
/// [`resolve_type_name`].
fn resolve_ty_ident<'tcx>(tcx: TyCtxt<'tcx>, def_id: DefId, name: &str) -> Option<Ty<'tcx>> {
    if name == "Self" {
        resolve_type_name(tcx, def_id, name)
    } else {
        match_ty_with_ident(tcx, def_id, name.to_string()).or_else(|| {
            let self_ty = get_adt_self_ty(tcx, def_id)?;
            let adt = self_ty.ty_adt_def()?;
            (tcx.opt_item_name(adt.did())?.as_str() == name).then_some(self_ty)
        })
    }
}

/// Extract the outermost path segment name from a `syn::Type`, e.g. `Option`
/// from `Option<NonZero<T>>` or `NonZero` from `NonZero<T>`.
fn outermost_type_ident(ty: &syn::Type) -> Option<String> {
    match ty {
        syn::Type::Path(tp) if tp.qself.is_none() => {
            tp.path.segments.last().map(|s| s.ident.to_string())
        }
        _ => None,
    }
}

pub(crate) fn parse_target_arg<'tcx>(
    tcx: TyCtxt<'tcx>,
    def_id: DefId,
    expr: &Expr,
) -> PropertyArg<'tcx> {
    // `return` parses as `syn::Expr::Return { expr: None }` (a bare `return`),
    // which the place parser below does not recognise — handle it directly.
    if matches!(expr, Expr::Return(_)) {
        return PropertyArg::Expr(ContractExpr::Place(ContractPlace {
            base: PlaceBase::Return,
            projections: Vec::new(),
        }));
    }
    // For simple identifiers that aren't local variables (e.g., lifetime param
    // 'a parsed as ident `a`), store as Ident rather than Expr (which would
    // become Unknown).
    if let Expr::Path(expr_path) = expr
        && let Some(ident) = expr_path.path.get_ident()
    {
        let s = ident.to_string();
        if s != "return"
            && !s.starts_with("Arg_")
            && place::parse_expr_into_local_and_ty(tcx, def_id, expr).is_none()
        {
            return PropertyArg::Ident(s);
        }
    }
    place::parse_contract_place(tcx, def_id, expr)
        .map(|p| PropertyArg::Expr(ContractExpr::Place(p)))
        .unwrap_or_else(|| PropertyArg::Expr(parse_contract_expr(tcx, def_id, expr, "target")))
}

pub(crate) fn parse_valid_num<'tcx>(
    tcx: TyCtxt<'tcx>,
    def_id: DefId,
    exprs: &[Expr],
) -> Vec<NumericPredicate<'tcx>> {
    if let [value, range] = exprs
        && let Some(interval) = parse_interval_predicates(tcx, def_id, value, range)
    {
        return interval;
    }
    // Keep the conjunction intact. An unbound comparison invalidates the call.
    exprs
        .iter()
        .map(|expr| parse_numeric_predicate(tcx, def_id, expr))
        .collect::<Option<Vec<_>>>()
        .unwrap_or_default()
}

/// The comparison grammar is common. Only operand lookup depends on the
/// scope (signature parameters versus locals visible at a loop header).
pub(super) fn bind_comparison<'tcx>(
    expr: &Expr,
    bind: impl Fn(&Expr) -> Result<ContractExpr<'tcx>, String>,
) -> Result<NumericPredicate<'tcx>, String> {
    let (lhs, op, rhs) = expression::comparison(expr).ok_or("expected an integer comparison")?;
    Ok(NumericPredicate::new(bind(lhs)?, op, bind(rhs)?))
}

fn parse_numeric_predicate<'tcx>(
    tcx: TyCtxt<'tcx>,
    def_id: DefId,
    expr: &Expr,
) -> Option<NumericPredicate<'tcx>> {
    if let Some(receiver) = expression::not_empty(expr) {
        let inner = try_numeric(tcx, def_id, receiver)?;
        let method = resolve_method(tcx, def_id, receiver, "is_empty");
        return Some(NumericPredicate::new(
            ContractExpr::IsEmpty(Box::new(inner), method),
            RelOp::Eq,
            ContractExpr::Const(0),
        ));
    }
    bind_comparison(expr, |operand| {
        try_numeric(tcx, def_id, operand).ok_or_else(|| "unknown predicate operand".into())
    })
    .ok()
}

pub(crate) fn bind_numeric<'tcx>(
    tcx: TyCtxt<'tcx>,
    def_id: DefId,
    expr: &Expr,
) -> ContractExpr<'tcx> {
    try_numeric(tcx, def_id, expr).unwrap_or(ContractExpr::Unknown)
}

fn try_numeric<'tcx>(tcx: TyCtxt<'tcx>, def_id: DefId, expr: &Expr) -> Option<ContractExpr<'tcx>> {
    use ContractExpr as C;
    let bind = |e: &Expr| try_numeric(tcx, def_id, e).map(Box::new);
    Some(match expression::term(expr)? {
        Term::Const(n) => C::Const(n),
        Term::Place(place) => match parse_contract_expr(tcx, def_id, place, "contract") {
            C::Unknown => return None,
            term => term,
        },
        Term::Unary(op, e) => C::Unary { op, expr: bind(e)? },
        Term::Binary(op, l, r) => C::Binary {
            op,
            lhs: bind(l)?,
            rhs: bind(r)?,
        },
        Term::If(cond, t, f) => C::If {
            cond: Box::new(parse_numeric_predicate(tcx, def_id, cond)?),
            then_expr: bind(t)?,
            else_expr: bind(f)?,
        },
        Term::SizeOf(id) => C::SizeOf(match_ty_with_ident(tcx, def_id, id.to_string())?),
        Term::AlignOf(id) => C::AlignOf(match_ty_with_ident(tcx, def_id, id.to_string())?),
        Term::Len(e) => C::Len(bind(e)?, resolve_method(tcx, def_id, e, "len")),
        Term::StrongRefCount(ptr, field_path) => C::StrongRefCount {
            ptr: bind(ptr)?,
            field_path,
        },
        Term::RcOwnerCount(ptr, id) => {
            let name = id.to_string();
            let ty = get_adt_self_ty(tcx, def_id)
                .filter(|ty| {
                    name == "Self"
                        || ty
                            .ty_adt_def()
                            .is_some_and(|adt| tcx.item_name(adt.did()).as_str() == name)
                })
                .or_else(|| match_ty_with_ident(tcx, def_id, name))?;
            C::RcOwnerCount {
                ptr: bind(ptr)?,
                owner: ty.ty_adt_def()?.did(),
            }
        }
        Term::Limit(id, which) => {
            let ty = resolve_type_name(tcx, def_id, &id.to_string())?;
            if which == "BITS" {
                C::Binary {
                    op: BinOp::Mul,
                    lhs: Box::new(C::SizeOf(ty)),
                    rhs: Box::new(C::Const(8)),
                }
            } else {
                let (min, max) = int_type_min_max(tcx, ty)?;
                if which == "MAX" {
                    C::Const(max)
                } else if matches!(ty.kind(), TyKind::Int(_)) {
                    C::Unary {
                        op: UnaryOp::Neg,
                        expr: Box::new(C::Const(min)),
                    }
                } else {
                    C::Const(min)
                }
            }
        }
    })
}

fn parse_interval_predicates<'tcx>(
    tcx: TyCtxt<'tcx>,
    def_id: DefId,
    value: &Expr,
    range: &Expr,
) -> Option<Vec<NumericPredicate<'tcx>>> {
    let interval = expression::interval(range)?;
    // A generic bound such as Int::MIN may be unresolved at this site.
    // Keep the obligation with an Unknown operand so the caller must still prove it.
    let value = bind_numeric(tcx, def_id, value);
    let mut predicates = Vec::with_capacity(2);
    if let Some((lo, op)) = interval.lower {
        predicates.push(NumericPredicate::new(
            bind_numeric(tcx, def_id, &lo),
            op,
            value.clone(),
        ));
    }
    if let Some((hi, op)) = interval.upper {
        predicates.push(NumericPredicate::new(
            value,
            op,
            bind_numeric(tcx, def_id, &hi),
        ));
    }
    Some(predicates)
}

/// Extract the inner type from `[T]` (the `SubsliceTransmute([T], [U])` notation),
/// then resolve it via `parse_type`.  The `[T]` argument arrives as either
/// `Expr::Array` (JSON path, parsed via `syn::parse_str::<Expr>`) or
/// `Expr::Verbatim` (source annotation path, where `parse_property_arg`'s
/// type-first parse turns `Type::Slice` into `Verbatim`); both are unwrapped to
/// the element type `T`.
pub(crate) fn unwrap_array_expr<'tcx>(
    tcx: TyCtxt<'tcx>,
    def_id: DefId,
    expr: &Expr,
) -> Option<Ty<'tcx>> {
    if let Expr::Array(arr) = expr
        && arr.elems.len() == 1
    {
        return parse_type(tcx, def_id, &arr.elems[0], "SubsliceTransmute");
    }
    let ty = parse_type(tcx, def_id, expr, "SubsliceTransmute")?;
    match ty.kind_ref() {
        TyKind::Slice(elem) => Some(*elem),
        _ => Some(ty),
    }
}
