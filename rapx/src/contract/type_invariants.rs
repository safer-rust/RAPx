//! Standard-library type-invariant generation.
//!
//! Type invariants are synthesized obligations that a value of a given type
//! must satisfy. Unlike user-written `#[rapx::invariant]` struct invariants,
//! these are generated automatically from the bundled `std-type-invariants.json`
//! database, keyed by a normalized type path (e.g. `core::num::NonZero`) or by
//! the built-in `[T]` slice key and `&T` reference key.
//!
//! The results join declared invariants on a verification target. Their entry
//! facts are synthesized by the VM's `init_parameters` and re-proved at return
//! by `FunctionVerifier::verify_invariants`.

#[cfg(not(rapx_ty_kind_ref))]
use crate::compat::TyKindRef as _;
use crate::def_ids::{lang_api, type_ids};
use crate::util::{fn_info, mir_utils, name::public_def_path};
use rustc_abi::FieldIdx;
use rustc_hir::{def::DefKind, def_id::DefId};
use rustc_middle::mir::{Body, Local};
use rustc_middle::ty::{Mutability, Ty, TyCtxt, TyKind};
use safety_tags::{bind::Numbers, invariants};
use syn::{Expr, Member};

use crate::contract::{
    ContractExpr, ContractPlace, ContractProjection, PlaceBase, Property, PropertyArg,
    PropertyKind,
    annotation::{get_struct_invariants_from_annotation, has_rapx_struct_invariant},
    json::{JsonProperty, get_std_type_invariants},
    place,
};

/// Instantiate built-in type invariants for a function's inputs and return type.
/// The body of a target instance gives the instance's types, such as a known
/// array length.
pub(crate) fn build_type_invariants_for_fn_params<'tcx>(
    tcx: TyCtxt<'tcx>,
    def_id: DefId,
    body: Option<&Body<'tcx>>,
) -> Vec<Property<'tcx>> {
    let fn_sig = tcx.instantiate_bound_regions_with_erased(tcx.fn_sig(def_id).skip_binder());
    let local_ty = |local: usize, ty: Ty<'tcx>| {
        body.map_or(ty, |body| body.local_decls[Local::from_usize(local)].ty)
    };
    let mut results = Vec::new();
    for (index, &param_ty) in fn_sig.inputs().iter().enumerate() {
        results.extend(get_type_invariants_from_json(
            tcx,
            local_ty(index + 1, param_ty),
            PlaceBase::Local(index + 1),
        ));
    }
    let output = local_ty(0, fn_sig.output());
    results.extend(get_type_invariants_from_json(
        tcx,
        output,
        PlaceBase::Return,
    ));
    // The caller holds all returned references at once, so no other one may
    // overlap a returned `&mut`.
    let references = held_references(tcx, output, PlaceBase::Return);
    let has_exclusive_pair = references.iter().enumerate().any(|(i, left)| {
        references[i + 1..]
            .iter()
            .any(|right| must_not_overlap(left, right))
    });
    if has_exclusive_pair {
        results.push(Property::new_atom(
            PropertyKind::NonOverlap,
            vec![PropertyArg::Expr(ContractExpr::Place(
                ContractPlace::local(0, Vec::new()),
            ))],
        ));
    }
    results
}

/// A symbolic array cannot enumerate the element and aliasing checks of a return value.
pub(crate) fn has_unmodeled_return_array_invariants<'tcx>(tcx: TyCtxt<'tcx>, ty: Ty<'tcx>) -> bool {
    has_unmodeled_array_invariants(tcx, ty, false)
}

fn has_unmodeled_array_invariants<'tcx>(
    tcx: TyCtxt<'tcx>,
    ty: Ty<'tcx>,
    references_only: bool,
) -> bool {
    let root = PlaceBase::Return;
    if let TyKind::Array(element, len) = ty.kind_ref() {
        let len = len.try_to_target_usize(tcx);
        return len != Some(0)
            && (has_unmodeled_array_invariants(tcx, *element, references_only)
                || (len.is_none()
                    && (!collect_type_invariants(tcx, *element, root, references_only)
                        .is_empty()
                        || !held_references(tcx, *element, root).is_empty())));
    }
    invariant_parts(tcx, ty, root, references_only).is_some_and(|parts| {
        let references_only = references_only || ty.is_adt();
        parts
            .into_iter()
            .any(|(_, field)| has_unmodeled_array_invariants(tcx, field, references_only))
    })
}

/// A reference that a value holds, with its place in the value.
pub(crate) type HeldReference<'tcx> = (ContractPlace, Ty<'tcx>);

/// The references in a value of type `ty` at `base`, in the same parts that
/// have type invariants when the value is returned.
pub(crate) fn held_references<'tcx>(
    tcx: TyCtxt<'tcx>,
    ty: Ty<'tcx>,
    base: PlaceBase,
) -> Vec<HeldReference<'tcx>> {
    if ty.is_ref() {
        let projections = Vec::new();
        return vec![(ContractPlace { base, projections }, ty)];
    }
    let mut references = Vec::new();
    for (step, part_ty) in invariant_parts(tcx, ty, PlaceBase::Return, true).unwrap_or_default() {
        for (mut place, ty) in held_references(tcx, part_ty, base) {
            place.projections.insert(0, step.clone());
            references.push((place, ty));
        }
    }
    references
}

/// Whether two references in one value must not overlap: one is a `&mut`, and
/// they are not in different variants of the same enum.
pub(crate) fn must_not_overlap(left: &HeldReference<'_>, right: &HeldReference<'_>) -> bool {
    invariants::must_not_overlap(
        &left.0,
        left.1.is_mutable_ptr(),
        &right.0,
        right.1.is_mutable_ptr(),
    )
}

pub(crate) fn has_json_type_invariants<'tcx>(tcx: TyCtxt<'tcx>, ty: Ty<'tcx>) -> bool {
    let db = get_std_type_invariants();
    let (key, _) = type_path_key(tcx, ty);
    db.contains_key(&key)
}

/// Whether a constructor directly returns its owning ADT with a declared invariant.
pub(crate) fn constructor_result_has_invariant(tcx: TyCtxt<'_>, callee: DefId) -> bool {
    let Some(owner) = fn_info::get_adt_def_id_by_adt_method(tcx, callee) else {
        return false;
    };
    if tcx.def_kind(owner) != DefKind::Struct {
        return false;
    }
    let output = tcx.fn_sig(callee).skip_binder().output().skip_binder();
    Some(owner) == output.ty_adt_def().map(|adt| adt.did())
        && (has_rapx_struct_invariant(tcx, owner) || has_json_type_invariants(tcx, output))
}

/// Whether the container's pointer field has an `Allocated` or `Owning` invariant.
pub(crate) fn has_owner_ptr_invariant<'tcx>(
    tcx: TyCtxt<'tcx>,
    ty: Ty<'tcx>,
    path: &[usize],
    kind: PropertyKind,
) -> bool {
    let TyKind::Adt(adt, _) = ty.kind_ref() else {
        return false;
    };
    let invariants = get_struct_invariants_from_annotation(tcx, adt.did());
    let annotated = invariants.iter().any(|property| {
        property.kind() == Some(kind)
            && (kind != PropertyKind::Allocated
                || property.args().get(2).is_none_or(
                    |arg| matches!(arg.expr(), Some(ContractExpr::Const(count)) if *count > 0),
                ))
            && property.target_place().is_some_and(|place| {
                place
                    .projections
                    .iter()
                    .map(|projection| match projection {
                        ContractProjection::Field { index } => Some(*index),
                        _ => None,
                    })
                    .collect::<Option<Vec<_>>>()
                    .as_deref()
                    == Some(path)
            })
    });
    if annotated {
        return true;
    }
    let key = public_def_path(tcx, adt.did());
    let Some(entries) = get_std_type_invariants().get(&key) else {
        return false;
    };
    entries.iter().any(|entry| {
        invariants::owner_field(entry, kind)
            .and_then(|arg| {
                let mut field_ty = ty;
                arg.split('.')
                    .map(|name| {
                        let TyKind::Adt(adt, substs) = field_ty.kind_ref() else {
                            return None;
                        };
                        if adt.is_enum() {
                            return None;
                        }
                        let field = adt.non_enum_variant().fields.iter().enumerate().find(
                            |(index, field)| {
                                name.parse::<usize>().ok() == Some(*index)
                                    || field.name.as_str() == name
                            },
                        )?;
                        field_ty = mir_utils::field_ty(tcx, field.1, substs);
                        Some(field.0)
                    })
                    .collect::<Option<Vec<_>>>()
            })
            .as_deref()
            == Some(path)
    })
}

/// Instantiate JSON type invariants for a value, without a function signature.
pub(crate) fn get_type_invariants_from_json<'tcx>(
    tcx: TyCtxt<'tcx>,
    ty: Ty<'tcx>,
    root: PlaceBase,
) -> Vec<Property<'tcx>> {
    collect_type_invariants(tcx, ty, root, false)
}

/// The invariants of a type and its parts. `references_only` leaves out those
/// of other types than references.
fn collect_type_invariants<'tcx>(
    tcx: TyCtxt<'tcx>,
    ty: Ty<'tcx>,
    root: PlaceBase,
    references_only: bool,
) -> Vec<Property<'tcx>> {
    if ty.is_unit() || ty.is_primitive() {
        return Vec::new();
    }
    if let Some(parts) = invariant_parts(tcx, ty, root, references_only) {
        // Only references are checked inside a struct or an enum. The VM does
        // not know the invariants of other types there, such as the `Vec` in
        // an `Option<Vec<T>>` that a call returned.
        let references_only = references_only || ty.is_adt();
        let mut results = Vec::new();
        for (step, part_ty) in parts {
            for mut property in collect_type_invariants(tcx, part_ty, root, references_only) {
                place::prefix_property_projection(&mut property, &step);
                results.push(property);
            }
        }
        return results;
    }
    if references_only && !ty.is_ref() {
        return Vec::new();
    }
    let (type_path, elem_ty) = type_path_key(tcx, ty);
    let mut results = Vec::new();
    let zst_vec = ty
        .peel_refs()
        .ty_adt_def()
        .is_some_and(|adt| type_ids::is_std_vec(adt.did()))
        && elem_ty
            .and_then(|elem| {
                ty.peel_refs()
                    .ty_adt_def()
                    .and_then(|adt| mir_utils::layout_of_ty(tcx, adt.did(), elem))
            })
            .is_some_and(|layout| layout.size.bytes() == 0);
    for (entry, use_element) in invariants::templates(
        &type_path,
        root == PlaceBase::Return && ty.is_ref(),
        zst_vec,
    ) {
        results.extend(instantiate(
            tcx,
            ty,
            if use_element { elem_ty } else { None },
            root,
            entry,
        ));
    }
    results
}

/// The parts whose invariants a type without an entry of its own has, or `None`
/// for another type. A parameter is only split if it is a tuple: the VM keeps
/// no element values for an array of references.
fn invariant_parts<'tcx>(
    tcx: TyCtxt<'tcx>,
    ty: Ty<'tcx>,
    root: PlaceBase,
    references_only: bool,
) -> Option<Vec<(ContractProjection, Ty<'tcx>)>> {
    let is_split = match ty.kind_ref() {
        TyKind::Tuple(_) => true,
        // Do not walk an array such as `[u8; 4096]`, whose elements have none.
        TyKind::Array(elem_ty, _) => {
            root == PlaceBase::Return
                && !collect_type_invariants(tcx, *elem_ty, root, references_only).is_empty()
        }
        TyKind::Adt(adt, _) => {
            root == PlaceBase::Return
                && !has_json_type_invariants(tcx, ty)
                && !lang_api::is_maybe_dangling_wrapper(tcx, adt.did())
        }
        _ => false,
    };
    is_split.then(|| place::value_parts(tcx, ty))
}

fn transparent_nonnull_path<'tcx>(
    tcx: TyCtxt<'tcx>,
    ty: Ty<'tcx>,
    depth: usize,
) -> Option<Vec<usize>> {
    let TyKind::Adt(adt, args) = ty.kind_ref() else {
        return None;
    };
    if type_ids::is_std_nonnull(adt.did()) {
        return Some(Vec::new());
    }
    if depth == 0 || !adt.is_struct() || !adt.repr().transparent() {
        return None;
    }
    let mut path = None;
    for (index, field) in adt.non_enum_variant().fields.iter().enumerate() {
        let field_ty = mir_utils::field_ty(tcx, field, args);
        let Some(mut suffix) = transparent_nonnull_path(tcx, field_ty, depth - 1) else {
            continue;
        };
        if path.is_some() {
            return None;
        }
        suffix.insert(0, index);
        path = Some(suffix);
    }
    path
}

fn instantiate<'tcx>(
    tcx: TyCtxt<'tcx>,
    ty: Ty<'tcx>,
    elem_ty: Option<Ty<'tcx>>,
    root: PlaceBase,
    entry: &JsonProperty,
) -> Vec<Property<'tcx>> {
    entry
        .bind(|leaf| {
            invariants::instantiate(
                leaf,
                &InvariantScope {
                    tcx,
                    ty,
                    elem_ty,
                    root,
                },
                |path| {
                    let field_ty = mir_utils::projected_field_ty(tcx, ty, path)?;
                    transparent_nonnull_path(tcx, field_ty, 5)
                },
            )
            .map(|property| vec![property])
            .ok_or_else(|| format!("unresolved invariant {}", leaf.tag))
        })
        .unwrap_or_else(|error| {
            rap_debug!("{error} for {ty}");
            Vec::new()
        })
}

fn invariant_ty<'tcx>(
    tcx: TyCtxt<'tcx>,
    elem_ty: Option<Ty<'tcx>>,
    id: &syn::Ident,
) -> Option<Ty<'tcx>> {
    match id.to_string().as_str() {
        "__elem" => elem_ty,
        "u8" => Some(tcx.types.u8),
        _ => None,
    }
}

fn parse_place<'tcx>(
    tcx: TyCtxt<'tcx>,
    ty: Ty<'tcx>,
    root: PlaceBase,
    expr: &Expr,
) -> Option<(ContractPlace, Ty<'tcx>)> {
    match expr {
        Expr::Path(path) if path.path.is_ident("self") => Some((
            ContractPlace {
                base: root,
                projections: Vec::new(),
            },
            ty,
        )),
        Expr::Field(field) => {
            let (mut place, parent_ty) = parse_place(tcx, ty, root, &field.base)?;
            let TyKind::Adt(adt, args) = parent_ty.peel_refs().kind() else {
                return None;
            };
            if !adt.is_struct() && !adt.is_union() {
                return None;
            }
            let fields = &adt.non_enum_variant().fields;
            let index = match &field.member {
                Member::Unnamed(index) => index.index as usize,
                Member::Named(name) => fields
                    .iter()
                    .position(|field| field.ident(tcx).name.as_str() == name.to_string())?,
            };
            let field = fields.get(FieldIdx::from_usize(index))?;
            place.projections.push(ContractProjection::Field { index });
            Some((place, mir_utils::field_ty(tcx, field, args)))
        }
        Expr::Paren(paren) => parse_place(tcx, ty, root, &paren.expr),
        _ => None,
    }
}

struct InvariantScope<'tcx> {
    tcx: TyCtxt<'tcx>,
    ty: Ty<'tcx>,
    elem_ty: Option<Ty<'tcx>>,
    root: PlaceBase,
}
impl<'tcx> Numbers<Ty<'tcx>, DefId> for InvariantScope<'tcx> {
    fn place(&self, expr: &Expr) -> Option<ContractExpr<'tcx>> {
        if let Expr::MethodCall(call) = expr
            && call.method == "len"
            && call.args.is_empty()
        {
            return Some(ContractExpr::Len(
                Box::new(self.number(&call.receiver)?),
                None,
            ));
        }
        let (place, _) = parse_place(self.tcx, self.ty, self.root, expr)?;
        Some(ContractExpr::Place(place))
    }
    fn ty(&self, id: &syn::Ident) -> Option<Ty<'tcx>> {
        invariant_ty(self.tcx, self.elem_ty, id)
    }
    fn limit(&self, id: &syn::Ident, which: &syn::Ident) -> Option<ContractExpr<'tcx>> {
        (id == "isize" && which == "MAX").then(|| {
            ContractExpr::Const((1u128 << (self.tcx.data_layout.pointer_size().bits() - 1)) - 1)
        })
    }
}

/// Generate a normalised type path key for lookups in the type-invariants DB,
/// together with the element type for the built-in slice entry.
///
/// ADTs and mutable references to ADTs map to the ADT's def path (e.g.
/// `core::num::NonZero`); shared `CStr` references use the `core::ffi::CStr` key.
/// Slice references use `[T]` and carry their element type. Other types use
/// their `Debug` representation.
fn type_path_key<'tcx>(tcx: TyCtxt<'tcx>, ty: Ty<'tcx>) -> (String, Option<Ty<'tcx>>) {
    match ty.kind_ref() {
        TyKind::Adt(adt_def, substs) => {
            let key = public_def_path(tcx, adt_def.did());
            // Skip lifetime arguments, as in `Iter<'a, T>`.
            let elem_ty = substs.iter().find_map(|arg| arg.as_type());
            (key, elem_ty)
        }
        TyKind::Ref(_, inner, mutability) => match inner.kind_ref() {
            TyKind::Slice(elem) => ("[T]".to_string(), Some(*elem)),
            TyKind::Adt(..) if *mutability == Mutability::Mut => type_path_key(tcx, *inner),
            TyKind::Adt(adt, _) if type_ids::is_std_cstr(adt.did()) => {
                ("core::ffi::CStr".to_string(), None)
            }
            _ => (format!("{ty:?}"), None),
        },
        _ => (format!("{ty:?}"), None),
    }
}
