//! Expression / argument resolution: `syn::Expr` → semantic values.
//!
//! Bind safety-tags expressions to rustc places, methods and types.
use safety_tags::{
    bind::{Numbers, Signature as _},
    expression::{BinOp, UnaryOp},
};

#[cfg(not(rapx_ty_kind_ref))]
use crate::compat::TyKindRef as _;
use crate::util::{
    mir_utils,
    name::{access_ident_recursive, get_adt_self_ty, match_ty_with_ident},
};
use quote::ToTokens;
use rustc_hir::{def::DefKind, def_id::DefId};
use rustc_middle::ty::{
    GenericParamDefKind, IntTy, Region, Ty, TyCtxt, TyKind, UintTy, fast_reject::SimplifiedType,
};
use safety_tags::compound::render_expr_src;
use syn::{Expr, Lit};

use super::{ContractExpr, Property, PropertyArg, PropertyKind, place, spec};
use spec::ArgKind::{self, Expr as Value, Ident, Target, Ty as Type};

fn resolve_operand<'tcx>(tcx: TyCtxt<'tcx>, def_id: DefId, expr: &Expr) -> ContractExpr<'tcx> {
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
            receiver: Box::new(bind_numeric(tcx, def_id, &expr_method.receiver)),
            method,
            args: expr_method
                .args
                .iter()
                .map(|arg| bind_numeric(tcx, def_id, arg))
                .collect(),
        };
    }
    if let Expr::MethodCall(expr_method) = expr
        && expr_method.method == "len"
        && expr_method.args.is_empty()
    {
        let receiver = &expr_method.receiver;
        return ContractExpr::Len(
            Box::new(bind_numeric(tcx, def_id, receiver)),
            resolve_method(tcx, def_id, receiver, "len"),
        );
    }

    // A place (fields, projections) or a const generic.
    if let Some(place) = place::parse_contract_place(tcx, def_id, expr) {
        return ContractExpr::Place(place);
    }
    if let Some(e) = parse_const_param(tcx, def_id, expr) {
        return e;
    }
    // A `const` item (e.g. `CAPACITY` in `ValidNum(len <= CAPACITY)`).
    if let Expr::Path(expr_path) = expr
        && let Some(ident) = expr_path.path.get_ident()
        && let Some(value) = mir_utils::resolve_const_item_value(tcx, &ident.to_string())
    {
        return ContractExpr::Const(value);
    }
    rap_warn!(
        "Contract expression could not be resolved: {:?} (in {})",
        expr,
        tcx.def_path_str(def_id)
    );
    ContractExpr::Unknown
}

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
    let (_, receiver_ty) = place::typed_contract_place(tcx, def_id, receiver)?;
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
    if matches!(expr, Expr::Tuple(tuple) if tuple.elems.is_empty()) {
        return Some(tcx.types.unit);
    }
    if let Some(target) = safety_tags::bind::projection_arg(expr, "pointee") {
        return place::pointee(tcx, def_id, target);
    }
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
        if matches!(&syn_ty, Some(syn::Type::Tuple(tuple)) if tuple.elems.is_empty()) {
            return Some(tcx.types.unit);
        }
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

pub(super) fn parse_target_arg<'tcx>(
    tcx: TyCtxt<'tcx>,
    def_id: DefId,
    expr: &Expr,
) -> PropertyArg<'tcx> {
    if let Some(place) = safety_tags::bind::parse_named_place(expr) {
        return PropertyArg::Expr(ContractExpr::Place(place));
    }
    // Keep unresolved names for contracts whose operands are symbolic identifiers.
    if let Expr::Path(path) = expr
        && let Some(name) = path.path.get_ident()
        && place::parse_expr_into_local_and_ty(tcx, def_id, expr).is_none()
    {
        return PropertyArg::Ident(name.to_string());
    }
    PropertyArg::Expr(bind_numeric(tcx, def_id, expr))
}

pub(super) fn returns_bool(tcx: TyCtxt<'_>, method: DefId) -> bool {
    tcx.fn_sig(method)
        .skip_binder()
        .output()
        .skip_binder()
        .is_bool()
}

struct Signature<'tcx> {
    tcx: TyCtxt<'tcx>,
    def_id: DefId,
}

impl<'tcx> Numbers<Ty<'tcx>, DefId> for Signature<'tcx> {
    fn place(&self, expr: &Expr) -> Option<ContractExpr<'tcx>> {
        match resolve_operand(self.tcx, self.def_id, expr) {
            ContractExpr::Unknown => None,
            term => Some(term),
        }
    }
    fn ty(&self, id: &syn::Ident) -> Option<Ty<'tcx>> {
        match_ty_with_ident(self.tcx, self.def_id, id.to_string())
    }
    fn method(&self, receiver: &Expr, name: &str) -> Option<DefId> {
        resolve_method(self.tcx, self.def_id, receiver, name)
    }
    fn owner(&self, id: &syn::Ident) -> Option<DefId> {
        let Self { tcx, def_id } = *self;
        let name = id.to_string();
        let ty = get_adt_self_ty(tcx, def_id)
            .filter(|ty| {
                name == "Self"
                    || ty
                        .ty_adt_def()
                        .is_some_and(|adt| tcx.item_name(adt.did()).as_str() == name)
            })
            .or_else(|| match_ty_with_ident(tcx, def_id, name))?;

        Some(ty.ty_adt_def()?.did())
    }
    fn limit(&self, id: &syn::Ident, which: &syn::Ident) -> Option<ContractExpr<'tcx>> {
        use ContractExpr as C;
        let Self { tcx, def_id } = *self;
        let ty = resolve_type_name(tcx, def_id, &id.to_string())?;
        Some(if which == "BITS" {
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
        })
    }
}

pub(super) fn bind_numeric<'tcx>(
    tcx: TyCtxt<'tcx>,
    def_id: DefId,
    expr: &Expr,
) -> ContractExpr<'tcx> {
    Signature { tcx, def_id }
        .number(expr)
        .unwrap_or(ContractExpr::Unknown)
}

impl<'tcx> safety_tags::bind::Signature<Ty<'tcx>, DefId, Region<'tcx>> for Signature<'tcx> {
    fn accepts(&self, spec: &spec::PropertySpec, expr: &Expr, role: ArgKind) -> bool {
        let Self { tcx, def_id } = *self;
        let is_type = parse_type(tcx, def_id, expr, spec.tag).is_some();
        match role {
            Type => is_type,
            Value | Target => {
                !is_type || place::parse_expr_into_local_and_ty(tcx, def_id, expr).is_some()
            }
            Ident => access_ident_recursive(expr).is_some(),
            spec::ArgKind::Lifetime | spec::ArgKind::Bool(_) => false,
        }
    }
    fn argument(
        &self,
        spec: &spec::PropertySpec,
        role: ArgKind,
        expr: &Expr,
    ) -> Option<PropertyArg<'tcx>> {
        let Self { tcx, def_id } = *self;
        match role {
            Target => Some(self.target(expr)),
            Type if spec.kind == PropertyKind::SubsliceTransmute => {
                spec::SubsliceTransmute::element_type(
                    expr,
                    |e| parse_type(tcx, def_id, e, spec.tag),
                    |ty| match ty.kind_ref() {
                        TyKind::Slice(elem) => Some(*elem),
                        _ => None,
                    },
                )
                .map(PropertyArg::Ty)
            }
            Type => parse_type(tcx, def_id, expr, spec.tag).map(PropertyArg::Ty),
            Value => Some(PropertyArg::Expr(bind_numeric(tcx, def_id, expr))),
            Ident => Some(PropertyArg::Ident(access_ident_recursive(expr)?.0)),
            spec::ArgKind::Lifetime | spec::ArgKind::Bool(_) => None,
        }
    }

    fn target(&self, expr: &Expr) -> PropertyArg<'tcx> {
        parse_target_arg(self.tcx, self.def_id, expr)
    }
    fn pointee(&self, expr: &Expr) -> Option<Ty<'tcx>> {
        place::pointee(self.tcx, self.def_id, expr)
    }
    fn compound(&self, name: &str, exprs: &[Expr]) -> Option<Vec<Property<'tcx>>> {
        // Keep inferred and explicit types on the native Align path. Only
        // rustc can distinguish a value parameter from a type parameter here.
        if let ("Align", [ptr, alignment]) = (name, exprs)
            && parse_type(self.tcx, self.def_id, alignment, name).is_none()
            && self.number(alignment).is_some()
        {
            let comparison = syn::parse_quote!((#ptr).addr() % (#alignment) == 0);
            let mut properties = self.call("ValidNum", &[comparison]).ok()?;
            for property in &mut properties {
                property.set_origin(name.into(), exprs.iter().map(render_expr_src).collect());
            }
            return Some(properties);
        }
        super::attr::expand_compound(self.tcx, self.def_id, name, exprs)
    }
    fn slice_index(&self, target_expr: &Expr, second_expr: &Expr) -> Option<PropertyArg<'tcx>> {
        let Self { tcx, def_id } = *self;
        if let Some((_, _, ty)) = place::parse_expr_into_local_and_ty(tcx, def_id, target_expr)
            && !matches!(ty.peel_refs().kind(), TyKind::Slice(..) | TyKind::Array(..))
            && !matches!(ty.kind(), TyKind::RawPtr(inner, _)
                        if matches!(inner.kind(), TyKind::Slice(_) | TyKind::Array(..)))
        {
            rap_error!(
                "InBound(slice, index): first argument must be a slice or array, got `{ty}`"
            );
            return None;
        }
        let slice = bind_numeric(tcx, def_id, target_expr);
        let index = bind_numeric(tcx, def_id, second_expr);
        if matches!(slice, ContractExpr::Unknown) || matches!(index, ContractExpr::Unknown) {
            return None;
        }
        let for_each = place::is_array_for_each(tcx, def_id, second_expr);
        let expr = ContractExpr::IndexAccess {
            slice: Box::new(slice),
            index: Box::new(index),
        };
        let arg = if for_each {
            PropertyArg::ForEach(expr)
        } else {
            PropertyArg::Expr(expr)
        };
        Some(arg)
    }
}

pub(super) fn parse_list<'tcx>(
    tcx: TyCtxt<'tcx>,
    def_id: DefId,
    name: &str,
    exprs: &[Expr],
) -> Vec<Property<'tcx>> {
    // Resolve the receiver against the signature before using a discriminant.
    if let [receiver] = exprs
        && matches!(name, "is_some" | "is_none" | "is_ok" | "is_err")
    {
        use crate::def_ids::diagnostic_api::{is_option, is_result};
        let Some((place, ty)) = place::typed_contract_place(tcx, def_id, receiver) else {
            return vec![Property::new_simple(PropertyKind::Unknown)];
        };
        let variant = ty.ty_adt_def().and_then(|adt| match name {
            "is_some" if is_option(tcx, adt.did()) => Some("Some"),
            "is_none" if is_option(tcx, adt.did()) => Some("None"),
            "is_ok" if is_result(tcx, adt.did()) => Some("Ok"),
            "is_err" if is_result(tcx, adt.did()) => Some("Err"),
            _ => None,
        });
        let Some(variant) = variant else {
            return vec![Property::new_simple(PropertyKind::Unknown)];
        };
        return vec![Property::new_atom(
            PropertyKind::Unwrap,
            vec![
                PropertyArg::Expr(ContractExpr::Place(place)),
                PropertyArg::Ident(variant.into()),
            ],
        )];
    }
    Signature { tcx, def_id }
        .call(name, exprs)
        .unwrap_or_else(|err| {
            rap_error!("{err}");
            vec![Property::new_simple(PropertyKind::Unknown)]
        })
}

/// Keep explicit arguments for reports, including omitted pointee types and
/// tuple groups. Role-qualified alternatives use the bound role renderer.
pub(super) fn retain_source_call<'a>(
    properties: &mut [Property<'_>],
    name: &str,
    args: impl Iterator<Item = &'a Expr>,
) {
    // Loop binding builds boolean groups directly. Other compounds attach
    // their name to each expanded property before restoring source arguments.
    if !matches!(properties, [Property::Or(_) | Property::And(_)])
        && !properties
            .iter()
            .all(|p| p.origin().is_some_and(|o| o.name == name))
    {
        return;
    }
    let mut rendered = Vec::new();
    for arg in args {
        if matches!(arg, Expr::Verbatim(_)) {
            return;
        }
        rendered.push(render_expr_src(arg));
    }
    for property in properties {
        property.set_origin(name.to_owned(), rendered.clone());
    }
}

/// Resolve the names used by the shared contract renderer.
pub(crate) struct ReportNames<'tcx>(pub TyCtxt<'tcx>, pub Option<DefId>, pub Option<DefId>);
impl safety_tags::ir::Names<DefId> for ReportNames<'_> {
    fn local(&self, local: usize) -> Option<String> {
        local_snippet(self.0, self.2, local)
    }
    fn field(&self, _: &super::ContractPlace, _: usize, index: usize) -> String {
        crate::util::name::resolve_field_name(self.0, &index, self.1)
    }
    fn definition(&self, id: &DefId) -> String {
        self.0.item_name(*id).to_string()
    }
}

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
    let snippet = tcx.sess.source_map().span_to_snippet(span).ok()?;
    // A binding span can include `mut`. Contracts refer to the bound value.
    if let Some(("mut", name)) = snippet.split_once(char::is_whitespace) {
        return Some(name.trim_start().to_owned());
    }
    Some(snippet)
}

impl<'tcx> ReportNames<'tcx> {
    pub(crate) fn for_definition(tcx: TyCtxt<'tcx>, id: DefId) -> Self {
        if tcx.def_kind(id) == DefKind::Struct {
            return Self(tcx, Some(id), None);
        }
        let owner = crate::util::fn_info::get_adt_def_id_by_adt_method(tcx, id)
            .filter(|owner| tcx.def_kind(*owner) == DefKind::Struct);
        Self(tcx, owner, Some(id))
    }

    /// Bare fields in struct contracts are bound to the receiver or return place.
    pub(crate) fn argument(&self, arg: &PropertyArg<'_>) -> String {
        if let Some(owner) = self.1
            && self.0.def_kind(owner) == DefKind::Struct
            && let PropertyArg::Expr(ContractExpr::Place(place)) = arg
            && matches!(place.local_base(), Some(0 | 1))
            && matches!(
                place.projections.as_slice(),
                [super::ContractProjection::Field { .. }]
            )
            && let Some(name) = place::field_name_from_place(self.0, owner, place)
        {
            return name;
        }
        arg.render(self)
    }
}

/// Resolve a call-site argument expression to its display form, following the
/// compound parameter's declared role so internal placeholders (e.g. `Arg_0` from a
/// JSON contract) render as the actual parameter name.
pub(super) fn compound_arg(tcx: TyCtxt<'_>, def_id: DefId, param_ty: &str, expr: &Expr) -> String {
    match param_ty {
        "Ptr" => {
            let arg = parse_target_arg(tcx, def_id, expr);
            ReportNames::for_definition(tcx, def_id).argument(&arg)
        }
        "Ty" => parse_type(tcx, def_id, expr, "compound")
            .map(|ty| ty.to_string())
            .unwrap_or_else(|| render_expr_src(expr)),
        "Expr" => {
            let ce = bind_numeric(tcx, def_id, expr);
            ce.render(&ReportNames(tcx, None, Some(def_id)))
        }
        _ => render_expr_src(expr),
    }
}
