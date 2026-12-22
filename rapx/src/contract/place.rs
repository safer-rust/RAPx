//! Place resolution: `syn::Expr` → `ContractPlace`.
//!
//! Resolve contract places against rustc types and bind them to MIR locals.

use crate::compat::GenericArgsRef;
#[cfg(not(rapx_ty_kind_ref))]
use crate::compat::TyKindRef as _;
use crate::util::mir_utils;
use rustc_abi::{FieldIdx, VariantIdx};
use rustc_hir::def::DefKind;
use rustc_hir::def_id::DefId;
use rustc_middle::mir::Local;
use rustc_middle::ty::{EarlyBinder, Ty, TyCtxt, TyKind};
use rustc_type_ir::Unnormalized;
use syn::Expr;

use crate::util::fn_info::{FnKind, get_type, wrapped_self_variant};
use crate::util::name::{access_ident_recursive, get_adt_self_ty, parse_signature};

use super::{
    ContractExpr, ContractPlace, ContractProjection, PlaceBase, Property, PropertyArg, PropertyKind,
};

type PlacePath<'tcx> = (usize, Vec<usize>, Ty<'tcx>);

#[derive(Clone)]
pub(crate) enum CallArgBinding {
    Local(Local),
    Literal(u128),
    Unknown,
}

/// The parts of a value of type `ty`, with the step to each one: the elements
/// of a tuple or an array of known length, and the fields of a struct or of
/// each enum variant.
pub(crate) fn value_parts<'tcx>(
    tcx: TyCtxt<'tcx>,
    ty: Ty<'tcx>,
) -> Vec<(ContractProjection, Ty<'tcx>)> {
    match ty.kind_ref() {
        TyKind::Tuple(fields) => fields
            .iter()
            .enumerate()
            .map(|(index, field_ty)| (ContractProjection::Field { index }, field_ty))
            .collect(),
        TyKind::Array(elem_ty, len) => (0..len.try_to_target_usize(tcx).unwrap_or(0) as usize)
            .map(|index| (ContractProjection::Field { index }, *elem_ty))
            .collect(),
        TyKind::Adt(adt, args) if !adt.is_union() => adt
            .variants()
            .iter_enumerated()
            .flat_map(|(variant_index, variant)| {
                variant
                    .fields
                    .iter()
                    .enumerate()
                    .map(move |(index, field)| {
                        let step = if adt.is_enum() {
                            ContractProjection::Downcast {
                                variant_index: variant_index.as_usize(),
                                variant_name: variant.name.to_string(),
                                field_index: index,
                            }
                        } else {
                            ContractProjection::Field { index }
                        };
                        (step, mir_utils::field_ty(tcx, field, args))
                    })
            })
            .collect(),
        _ => Vec::new(),
    }
}

/// The type of the part of a `ty` value that `projections` lead to.
pub(crate) fn projected_ty<'tcx>(
    tcx: TyCtxt<'tcx>,
    ty: Ty<'tcx>,
    projections: &[ContractProjection],
) -> Option<Ty<'tcx>> {
    projections.iter().try_fold(ty, |ty, projection| {
        let (variant, field) = match projection {
            ContractProjection::Field { index } => (0, *index),
            ContractProjection::Deref => return mir_utils::pointee_ty(ty),
            ContractProjection::Downcast {
                variant_index,
                field_index,
                ..
            } => (*variant_index, *field_index),
            ContractProjection::ForEach => return None,
        };
        mir_utils::part_ty(
            tcx,
            ty,
            VariantIdx::from_usize(variant),
            FieldIdx::from_usize(field),
        )
    })
}

/// Extract the bound slice and index locals from an `InBound` property.
pub(crate) fn index_access_locals(property: &Property<'_>) -> Option<(Local, Local)> {
    let Property::Atom(atom) = property else {
        return None;
    };
    if atom.kind != PropertyKind::InBound {
        return None;
    }
    let Some(ContractExpr::IndexAccess { slice, index }) =
        atom.args.first().and_then(PropertyArg::expr)
    else {
        return None;
    };
    let (ContractExpr::Place(slice), ContractExpr::Place(index)) = (slice.as_ref(), index.as_ref())
    else {
        return None;
    };
    (slice.projections.is_empty() && index.projections.is_empty())
        .then(|| (slice.base.to_local(), index.base.to_local()))
}

/// Extract the bound result, base, and index locals from a `SliceOffset` property.
pub(crate) fn slice_offset_locals(property: &Property<'_>) -> Option<(Local, Local, Local)> {
    let Property::Atom(atom) = property else {
        return None;
    };
    if atom.kind != PropertyKind::SliceOffset {
        return None;
    }
    let locals: Option<Vec<Local>> = atom
        .args
        .iter()
        .map(|arg| {
            let Some(ContractExpr::Place(place)) = arg.expr() else {
                return None;
            };
            place.projections.is_empty().then(|| place.base.to_local())
        })
        .collect();
    let locals = locals?;
    let [dest, base, index] = locals.as_slice() else {
        return None;
    };
    Some((*dest, *base, *index))
}

/// Extract a `SliceOffset` whose index is a constant call argument.
pub(crate) fn slice_offset_literal(property: &Property<'_>) -> Option<(Local, Local, u128)> {
    let Property::Atom(atom) = property else {
        return None;
    };
    if atom.kind != PropertyKind::SliceOffset {
        return None;
    }
    let [dest, base, index] = atom.args.as_slice() else {
        return None;
    };
    let local = |arg: &PropertyArg<'_>| {
        let ContractExpr::Place(place) = arg.expr()? else {
            return None;
        };
        place.projections.is_empty().then(|| place.base.to_local())
    };
    let ContractExpr::Const(index) = index.expr()? else {
        return None;
    };
    Some((local(dest)?, local(base)?, *index))
}

/// Bind a callee property to the caller's argument and return locals.
pub(crate) fn bind_call_property<'tcx>(
    property: &mut Property<'tcx>,
    args: &[CallArgBinding],
    destination: Local,
) -> bool {
    fn bind_expr<'tcx>(
        expr: &mut ContractExpr<'tcx>,
        args: &[CallArgBinding],
        destination: Local,
    ) -> bool {
        match expr {
            ContractExpr::Place(place) => {
                let return_arg = CallArgBinding::Local(destination);
                let arg = match place.base {
                    PlaceBase::Return | PlaceBase::Local(0) => Some(&return_arg),
                    PlaceBase::Arg(index) => args.get(index),
                    PlaceBase::Local(index) => args.get(index - 1),
                };
                match arg {
                    Some(CallArgBinding::Local(local)) => {
                        place.base = PlaceBase::Local(local.as_usize());
                        true
                    }
                    Some(CallArgBinding::Literal(value)) if place.projections.is_empty() => {
                        *expr = ContractExpr::Const(*value);
                        true
                    }
                    _ => false,
                }
            }
            ContractExpr::ValueBeforeLoop(inner)
            | ContractExpr::Len(inner, _)
            | ContractExpr::IsEmpty(inner, _)
            | ContractExpr::Unary { expr: inner, .. } => bind_expr(inner, args, destination),
            ContractExpr::StrongRefCount { ptr, .. } | ContractExpr::RcOwnerCount { ptr, .. } => {
                bind_expr(ptr, args, destination)
            }
            ContractExpr::IndexAccess { slice, index }
            | ContractExpr::Binary {
                lhs: slice,
                rhs: index,
                ..
            } => bind_expr(slice, args, destination) & bind_expr(index, args, destination),
            ContractExpr::MethodCall {
                receiver,
                args: method_args,
                ..
            } => {
                let mut bound = bind_expr(receiver, args, destination);
                for arg in method_args {
                    bound &= bind_expr(arg, args, destination);
                }
                bound
            }
            ContractExpr::If {
                cond,
                then_expr,
                else_expr,
            } => {
                bind_expr(&mut cond.lhs, args, destination)
                    & bind_expr(&mut cond.rhs, args, destination)
                    & bind_expr(then_expr, args, destination)
                    & bind_expr(else_expr, args, destination)
            }
            _ => true,
        }
    }
    match property {
        Property::Atom(atom) => {
            let mut bound = true;
            for arg in &mut atom.args {
                match arg {
                    PropertyArg::Expr(expr) | PropertyArg::ForEach(expr) => {
                        bound &= bind_expr(expr, args, destination)
                    }
                    PropertyArg::Predicates(predicates) => {
                        for pred in predicates {
                            bound &= bind_expr(&mut pred.lhs, args, destination);
                            bound &= bind_expr(&mut pred.rhs, args, destination);
                        }
                    }
                    _ => {}
                }
            }
            bound
        }
        Property::And(and) => and.conjuncts.iter_mut().fold(true, |bound, part| {
            bind_call_property(part, args, destination) & bound
        }),
        Property::Or(or) => or.disjuncts.iter_mut().fold(true, |bound, part| {
            bind_call_property(part, args, destination) & bound
        }),
    }
}

/// Instantiate the types in a callee contract with the generic arguments of a
/// call in `caller`, e.g. `Self::Output` in a `SliceIndex<T>` contract becomes
/// `<I as SliceIndex<[T]>>::Output` in a caller generic over `I`.
pub(crate) fn instantiate_call_property<'tcx>(
    tcx: TyCtxt<'tcx>,
    caller: DefId,
    generic_args: GenericArgsRef<'tcx>,
    property: &mut Property<'tcx>,
) {
    match property {
        Property::Atom(atom) => {
            for arg in &mut atom.args {
                if let PropertyArg::Ty(ty) = arg {
                    let instantiated = EarlyBinder::bind(tcx, *ty)
                        .instantiate(tcx, generic_args)
                        .skip_norm_wip();
                    *ty = tcx
                        .try_normalize_erasing_regions(
                            crate::compat::typing_env_post_analysis(tcx, caller),
                            Unnormalized::dummy(instantiated),
                        )
                        .unwrap_or(instantiated);
                }
            }
        }
        Property::And(and) => and
            .conjuncts
            .iter_mut()
            .for_each(|part| instantiate_call_property(tcx, caller, generic_args, part)),
        Property::Or(or) => or
            .disjuncts
            .iter_mut()
            .for_each(|part| instantiate_call_property(tcx, caller, generic_args, part)),
    }
}

/// Rebind a nested struct invariant to a MIR local and its containing fields.
pub(crate) fn rebind_property_place_at<'tcx>(
    property: &mut Property<'tcx>,
    local: Local,
    fields: &[usize],
) {
    map_property_places(property, &mut |place| {
        place.base = PlaceBase::Local(local.as_usize());
        prepend_fields(place, fields);
    });
}

/// Move a property's places one step into a containing value, keeping their
/// base.
pub(crate) fn prefix_property_projection(
    property: &mut Property<'_>,
    projection: &ContractProjection,
) {
    map_property_places(property, &mut |place| {
        place.projections.insert(0, projection.clone());
    });
}

/// Split a property about one place into that place and the same property
/// about the base of the place. `None` if the property is about several places.
pub(crate) fn split_property_place<'tcx>(
    property: &Property<'tcx>,
) -> Option<(ContractPlace, Property<'tcx>)> {
    let mut property = property.clone();
    let mut places = Vec::new();
    map_property_places(&mut property, &mut |place| {
        let base = ContractPlace {
            base: place.base,
            projections: Vec::new(),
        };
        places.push(std::mem::replace(place, base));
    });
    let place = places.pop()?;
    places
        .iter()
        .all(|other| *other == place)
        .then_some((place, property))
}

fn prepend_fields(place: &mut ContractPlace, fields: &[usize]) {
    place.projections.splice(
        0..0,
        fields
            .iter()
            .copied()
            .map(|index| ContractProjection::Field { index }),
    );
}

fn map_property_places<'tcx>(
    property: &mut Property<'tcx>,
    map: &mut impl FnMut(&mut ContractPlace),
) {
    match property {
        Property::Atom(atom) => {
            for arg in &mut atom.args {
                match arg {
                    PropertyArg::Expr(expr) | PropertyArg::ForEach(expr) => {
                        map_expr_places(expr, map)
                    }
                    PropertyArg::Predicates(preds) => {
                        for pred in preds {
                            map_expr_places(&mut pred.lhs, map);
                            map_expr_places(&mut pred.rhs, map);
                        }
                    }
                    _ => {}
                }
            }
        }
        Property::And(and) => {
            for conjunct in &mut and.conjuncts {
                map_property_places(conjunct, map)
            }
        }
        Property::Or(or) => {
            for disjunct in &mut or.disjuncts {
                map_property_places(disjunct, map)
            }
        }
    }
}

fn map_expr_places<'tcx>(expr: &mut ContractExpr<'tcx>, map: &mut impl FnMut(&mut ContractPlace)) {
    match expr {
        ContractExpr::Place(cp) => map(cp),
        ContractExpr::ValueBeforeLoop(inner)
        | ContractExpr::Len(inner, _)
        | ContractExpr::IsEmpty(inner, _)
        | ContractExpr::Unary { expr: inner, .. } => map_expr_places(inner, map),
        ContractExpr::IndexAccess { slice, index } => {
            map_expr_places(slice, map);
            map_expr_places(index, map);
        }
        ContractExpr::Binary { lhs, rhs, .. } => {
            map_expr_places(lhs, map);
            map_expr_places(rhs, map);
        }
        ContractExpr::MethodCall { receiver, args, .. } => {
            map_expr_places(receiver, map);
            for arg in args {
                map_expr_places(arg, map)
            }
        }
        ContractExpr::If {
            cond,
            then_expr,
            else_expr,
        } => {
            map_expr_places(&mut cond.lhs, map);
            map_expr_places(&mut cond.rhs, map);
            map_expr_places(then_expr, map);
            map_expr_places(else_expr, map);
        }
        _ => {}
    }
}

pub(crate) fn parse_contract_place<'tcx>(
    tcx: TyCtxt<'tcx>,
    def_id: DefId,
    expr: &Expr,
) -> Option<ContractPlace> {
    if let Expr::MethodCall(expr_method) = expr
        && (expr_method.method == "iter" || expr_method.method == "each_element")
        && expr_method.args.is_empty()
    {
        let mut place = parse_contract_place(tcx, def_id, &expr_method.receiver)?;
        place.projections.push(ContractProjection::ForEach);
        return Some(place);
    }

    if let Expr::MethodCall(expr_method) = expr
        && expr_method.method == "unwrap_some"
        && expr_method.args.is_empty()
        && let Some((base, fields, recv_ty)) =
            parse_expr_into_local_and_ty(tcx, def_id, &expr_method.receiver)
        && let Some((projection, _)) = option_payload(tcx, recv_ty)
    {
        let mut place = resolved_contract_place(tcx, def_id, base, fields);
        place.projections.push(projection);
        return Some(place);
    }

    if let Some((base, fields, _ty)) = parse_expr_into_local_and_ty(tcx, def_id, expr) {
        return Some(resolved_contract_place(tcx, def_id, base, fields));
    }
    parse_return_field_place(tcx, def_id, expr).or_else(|| parse_named_place(expr))
}

/// Resolve a projected place rooted at a local visible at a loop head.
pub(super) fn parse_local_place<'tcx>(
    tcx: TyCtxt<'tcx>,
    expr: &Expr,
    local: impl FnOnce(&str) -> Option<(Local, Ty<'tcx>)>,
) -> Option<(ContractPlace, Ty<'tcx>)> {
    match expr {
        Expr::Paren(paren) => parse_local_place(tcx, &paren.expr, local),
        Expr::Field(field) => {
            let (mut place, ty) = parse_local_place(tcx, &field.base, local)?;
            let name = match &field.member {
                syn::Member::Named(ident) => ident.to_string(),
                syn::Member::Unnamed(index) => index.index.to_string(),
            };
            let (index, field_ty) = resolve_next_field(tcx, ty, &name)?;
            place.projections.push(ContractProjection::Field { index });
            Some((place, field_ty))
        }
        Expr::MethodCall(call) if call.args.is_empty() && call.turbofish.is_none() => {
            let (mut place, ty) = parse_local_place(tcx, &call.receiver, local)?;
            let (projection, result_ty) = match call.method.to_string().as_str() {
                "unwrap_some" => option_payload(tcx, ty)?,
                "deref" => (ContractProjection::Deref, mir_utils::pointee_ty(ty)?),
                _ => return None,
            };
            place.projections.push(projection);
            Some((place, result_ty))
        }
        _ => {
            let (name, fields) = access_ident_recursive(expr)?;
            let (local, ty) = local(&name)?;
            let (fields, ty) = walk_fields(tcx, ty, Vec::new(), &fields)?;
            Some((ContractPlace::local(local.as_usize(), fields), ty))
        }
    }
}

pub(crate) fn option_payload<'tcx>(
    tcx: TyCtxt<'tcx>,
    ty: Ty<'tcx>,
) -> Option<(ContractProjection, Ty<'tcx>)> {
    let TyKind::Adt(adt, args) = ty.peel_refs().kind() else {
        return None;
    };
    if !tcx.is_diagnostic_item(rustc_span::sym::Option, adt.did()) {
        return None;
    }
    let (variant_index, variant) = adt
        .variants()
        .iter_enumerated()
        .find(|(_, variant)| variant.name == rustc_span::sym::Some && variant.fields.len() == 1)?;
    let field = &variant.fields[FieldIdx::from_usize(0)];
    Some((
        ContractProjection::Downcast {
            variant_index: variant_index.as_usize(),
            variant_name: variant.name.to_string(),
            field_index: 0,
        },
        mir_utils::field_ty(tcx, field, args),
    ))
}

/// Resolve the recursive field of an optional raw link to a struct.
pub(crate) fn owned_list_field<'tcx>(
    tcx: TyCtxt<'tcx>,
    option_ty: Ty<'tcx>,
    name: &str,
) -> Option<usize> {
    let (_, pointer) = option_payload(tcx, option_ty)?;
    if !pointer.is_raw_ptr()
        && !pointer
            .ty_adt_def()
            .is_some_and(|adt| crate::def_ids::type_ids::is_std_nonnull(adt.did()))
    {
        return None;
    }
    let node = mir_utils::pointee_ty(pointer)?;
    if !node.ty_adt_def().is_some_and(|adt| adt.is_struct()) {
        return None;
    }
    let (field, field_ty) = resolve_next_field(tcx, node, name)?;
    (field_ty == option_ty).then_some(field)
}

/// Attach a wrapped constructor's `Self` variant to a resolved field path.
fn resolved_contract_place(
    tcx: TyCtxt<'_>,
    def_id: DefId,
    base: usize,
    fields: Vec<usize>,
) -> ContractPlace {
    if base != 0 {
        return ContractPlace::local(base, fields);
    }
    let Some((variant_index, variant_name)) = wrapped_self_variant(tcx, def_id) else {
        return ContractPlace::local(base, fields);
    };
    let mut place = ContractPlace::local(base, Vec::new());
    place.projections.push(ContractProjection::Downcast {
        variant_index,
        variant_name: variant_name.to_string(),
        field_index: 0,
    });
    place.projections.extend(
        fields
            .into_iter()
            .skip(1)
            .map(|index| ContractProjection::Field { index }),
    );
    place
}

/// Resolve a place rooted at the function's return value with field projections
/// (`return.0`, `return.pointer`). `parse_named_place` only handles a *bare*
/// `return` (no projections); this walks the field chain against the return type.
fn parse_return_field_place<'tcx>(
    tcx: TyCtxt<'tcx>,
    def_id: DefId,
    expr: &Expr,
) -> Option<ContractPlace> {
    let mut field_names: Vec<String> = Vec::new();
    let mut cur = expr;
    loop {
        match cur {
            Expr::Return(expr_return) if expr_return.expr.is_none() => break,
            Expr::Field(expr_field) => {
                field_names.push(match &expr_field.member {
                    syn::Member::Named(ident) => ident.to_string(),
                    syn::Member::Unnamed(index) => index.index.to_string(),
                });
                cur = &expr_field.base;
            }
            _ => return None,
        }
    }
    if field_names.is_empty() {
        return None;
    }
    field_names.reverse();
    let ret_ty = tcx.fn_sig(def_id).skip_binder().output().skip_binder();
    let (field_indices, _) = walk_fields(tcx, ret_ty, Vec::new(), &field_names)?;
    Some(ContractPlace::local(0, field_indices))
}

fn parse_named_place(expr: &Expr) -> Option<ContractPlace> {
    // A bare `return` parses as `syn::Expr::Return { expr: None }` (a keyword,
    // not an `Expr::Path`), so `parse_named_place`'s `Expr::Path` arm below
    // never sees it.  Resolve it to the return-value place here so it works
    // inside nested numeric expressions (e.g. the slice invariant's
    // `Allocated($self, $elem, $self.len())` for the return type, whose `$self`
    // is substituted with the `return` placeholder).
    if let Expr::Return(expr_return) = expr
        && expr_return.expr.is_none()
    {
        return Some(ContractPlace {
            base: PlaceBase::Return,
            projections: Vec::new(),
        });
    }
    if let Expr::Path(expr_path) = expr
        && let Some(ident) = expr_path.path.get_ident()
    {
        let s = ident.to_string();
        if let Some(num_str) = s.strip_prefix("Arg_")
            && let Ok(idx) = num_str.parse::<usize>()
        {
            return Some(ContractPlace::arg(idx));
        }
    }
    None
}

pub(crate) fn parse_expr_into_local_and_ty<'tcx>(
    tcx: TyCtxt<'tcx>,
    def_id: DefId,
    expr: &Expr,
) -> Option<PlacePath<'tcx>> {
    if let Some((base_ident, fields)) = access_ident_recursive(expr) {
        return resolve_place_from_ident(tcx, def_id, &base_ident, &fields);
    }
    None
}

/// Resolve a place given its base identifier and field-name list directly,
/// without going through a `syn` expression.  Used by the pest converter.
pub(crate) fn resolve_place_from_ident<'tcx>(
    tcx: TyCtxt<'tcx>,
    def_id: DefId,
    base_ident: &str,
    fields: &[String],
) -> Option<PlacePath<'tcx>> {
    let (param_names, param_tys) = parse_signature(tcx, def_id);
    // Trait contracts use declaration names even when the impl renames them.
    let trait_index = tcx
        .opt_associated_item(def_id)
        .and_then(|item| item.trait_item_def_id())
        .and_then(|trait_item| {
            let (trait_names, _) = parse_signature(tcx, trait_item);
            trait_names.iter().position(|name| name == base_ident)
        });
    let param_index = trait_index.or_else(|| {
        param_names
            .first()
            .filter(|name| *name != "0")
            .and_then(|_| param_names.iter().position(|name| name == base_ident))
    });
    if let Some(param_index) = param_index
        && let Some(&ty) = param_tys.get(param_index)
    {
        return resolve_projection_from_base_ident(tcx, fields.to_vec(), param_index + 1, ty);
    }

    if let Some(struct_ty) = get_adt_self_ty(tcx, def_id) {
        return resolve_projection_from_struct_ident(
            tcx,
            def_id,
            base_ident.to_string(),
            fields.to_vec(),
            struct_ty,
        );
    }
    None
}

/// Walk field names, retaining their indices and the final type.
fn walk_fields<'tcx>(
    tcx: TyCtxt<'tcx>,
    mut current_ty: Ty<'tcx>,
    mut field_indices: Vec<usize>,
    fields: &[String],
) -> Option<(Vec<usize>, Ty<'tcx>)> {
    for field_name in fields {
        let (field_idx, field_ty) = resolve_next_field(tcx, current_ty, field_name)?;
        current_ty = field_ty;
        field_indices.push(field_idx);
    }
    Some((field_indices, current_ty))
}

fn resolve_projection_from_base_ident<'tcx>(
    tcx: TyCtxt<'tcx>,
    fields: Vec<String>,
    base_local: usize,
    base_ty: Ty<'tcx>,
) -> Option<PlacePath<'tcx>> {
    let (field_indices, current_ty) = walk_fields(tcx, base_ty, Vec::new(), &fields)?;
    Some((base_local, field_indices, current_ty))
}

fn resolve_projection_from_struct_ident<'tcx>(
    tcx: TyCtxt<'tcx>,
    def_id: DefId,
    base_ident: String,
    fields: Vec<String>,
    struct_ty: Ty<'tcx>,
) -> Option<PlacePath<'tcx>> {
    let (field_idx, field_ty) = resolve_next_field(tcx, struct_ty, &base_ident)?;
    let (mut field_indices, current_ty) = walk_fields(tcx, field_ty, vec![field_idx], &fields)?;

    let base_local = if get_type(tcx, def_id) == FnKind::Constructor {
        0
    } else {
        1
    };

    // The wrapped `Self` payload is field 0 of its selected enum variant.
    if base_local == 0 && wrapped_self_variant(tcx, def_id).is_some() {
        field_indices.insert(0, 0);
    }

    Some((base_local, field_indices, current_ty))
}

fn resolve_next_field<'tcx>(
    tcx: TyCtxt<'tcx>,
    base_ty: Ty<'tcx>,
    field_name: &str,
) -> Option<(usize, Ty<'tcx>)> {
    let peeled_ty = base_ty.peel_refs();
    if let TyKind::Tuple(fields) = peeled_ty.kind_ref() {
        let index = field_name.parse::<usize>().ok()?;
        return fields.iter().nth(index).map(|ty| (index, ty));
    }
    if let TyKind::Adt(adt_def, arg_list) = *peeled_ty.kind_ref() {
        if !adt_def.is_struct() && !adt_def.is_union() {
            return None;
        }
        let variant = adt_def.non_enum_variant();
        if let Ok(field_idx) = field_name.parse::<usize>()
            && field_idx < variant.fields.len()
        {
            let field_ty = mir_utils::field_ty(
                tcx,
                &variant.fields[FieldIdx::from_usize(field_idx)],
                arg_list,
            );
            return Some((field_idx, field_ty));
        }
        if let Some((idx, _)) = variant
            .fields
            .iter()
            .enumerate()
            .find(|(_, f)| f.ident(tcx).name.to_string() == field_name)
        {
            let field_ty =
                mir_utils::field_ty(tcx, &variant.fields[FieldIdx::from_usize(idx)], arg_list);
            return Some((idx, field_ty));
        }
    }
    None
}

/// Strip a `ForEach` projection from a property argument.
pub(crate) fn strip_for_each<'tcx>(arg: &mut PropertyArg<'tcx>) -> bool {
    if let PropertyArg::Expr(ContractExpr::Place(place)) = arg
        && place
            .projections
            .iter()
            .any(|p| matches!(p, ContractProjection::ForEach))
    {
        place
            .projections
            .retain(|p| !matches!(p, ContractProjection::ForEach));
        return true;
    }
    false
}

/// Check if the given expression refers to a function parameter whose type is
/// an array whose elements should be checked individually.
pub(crate) fn is_array_for_each<'tcx>(tcx: TyCtxt<'tcx>, def_id: DefId, expr: &Expr) -> bool {
    let Some(place) = parse_contract_place(tcx, def_id, expr) else {
        return false;
    };
    let param_idx = match place.base {
        PlaceBase::Arg(n) => n,
        PlaceBase::Local(n) => match n.checked_sub(1) {
            Some(n) => n,
            None => return false,
        },
        _ => return false,
    };
    let fn_sig = tcx.fn_sig(def_id).instantiate_identity().skip_binder();
    fn_sig
        .inputs()
        .get(param_idx)
        .is_some_and(|ty| matches!(ty.kind(), TyKind::Array(..)))
}

/// The field name selected by the first `Field` projection of `place` on
/// `adt_def_id` (e.g. `ptr` in `self.ptr`), if any.
pub(crate) fn field_name_from_place<'tcx>(
    tcx: TyCtxt<'tcx>,
    adt_def_id: DefId,
    place: &ContractPlace,
) -> Option<String> {
    // `adt_def_id` may be a function/impl def-id (e.g. from a `requires`
    // annotation on a method); only resolve fields on real ADTs.
    if !matches!(
        tcx.def_kind(adt_def_id),
        DefKind::Struct | DefKind::Enum | DefKind::Union
    ) {
        return None;
    }
    let idx = place.projections.iter().find_map(|p| match p {
        ContractProjection::Field { index } => Some(*index),
        _ => None,
    })?;
    let adt = tcx.adt_def(adt_def_id);
    let field = adt
        .non_enum_variant()
        .fields
        .get(FieldIdx::from_usize(idx))?;
    Some(field.name.to_string())
}

/// The field name targeted by an `Allocated`/`Owning`-style property argument,
/// whether it was parsed as a bare identifier or as a resolved place.
pub(crate) fn field_name_from_arg<'tcx>(
    tcx: TyCtxt<'tcx>,
    adt_def_id: DefId,
    arg: &PropertyArg<'tcx>,
) -> Option<String> {
    match arg {
        PropertyArg::Ident(s) => Some(s.clone()),
        PropertyArg::Expr(ContractExpr::Place(place))
        | PropertyArg::ForEach(ContractExpr::Place(place)) => {
            field_name_from_place(tcx, adt_def_id, place)
        }
        _ => None,
    }
}
