//! Contract annotations on functions and structs.

use crate::compat::GenericArgsRef;
#[cfg(not(rapx_ty_kind_ref))]
use crate::compat::TyKindRef as _;
use crate::contract::{
    Property, PropertyArg, PropertyKind,
    attr::{
        CollectedProperties, collect_properties_with_diagnostics, is_rapx_named_attr,
        parse_rapx_attr,
    },
    is_static_lifetime_ident,
};
use crate::util::fn_info::{get_adt_def_id_by_adt_method, self_adt_args};
use crate::util::mir_utils::has_rapx_attr;
use rustc_hir::{ItemKind, def::DefKind, def_id::DefId};
use rustc_middle::ty::{
    self, EarlyParamRegion, GenericParamDefKind, Region, RegionKind, Ty, TyCtxt,
};
use rustc_span::Symbol;

/// Check whether a local struct declares a RAPx invariant without parsing it.
pub(crate) fn has_rapx_struct_invariant(tcx: TyCtxt<'_>, struct_def_id: DefId) -> bool {
    if tcx.def_kind(struct_def_id) != DefKind::Struct {
        return false;
    }
    let Some(local_def_id) = struct_def_id.as_local() else {
        return false;
    };
    has_rapx_attr(tcx, local_def_id, Symbol::intern("invariant"))
}

/// Check whether a function's owning struct declares a RAPx invariant.
pub(crate) fn function_has_rapx_struct_invariant(tcx: TyCtxt<'_>, def_id: DefId) -> bool {
    get_adt_def_id_by_adt_method(tcx, def_id)
        .is_some_and(|struct_def_id| has_rapx_struct_invariant(tcx, struct_def_id))
}

/// Trait calls use the declaration's requirements; other calls use their own.
pub(crate) fn get_call_requires_from_annotation<'tcx>(
    tcx: TyCtxt<'tcx>,
    callee: DefId,
) -> CollectedProperties<'tcx> {
    let source = tcx
        .opt_associated_item(callee)
        .and_then(|item| item.trait_item_def_id())
        .unwrap_or(callee);
    get_contract_from_annotation(tcx, source, callee)
}

/// Parse attributes from `source` using the callee's signature.
fn get_contract_from_annotation<'tcx>(
    tcx: TyCtxt<'tcx>,
    source: DefId,
    callee: DefId,
) -> CollectedProperties<'tcx> {
    // Prefer HIR-level attrs for local defs (tool attributes visible),
    // fall back to get_all_attrs for external defs.
    let attrs = match source.as_local() {
        Some(local) => tcx.hir_attrs(tcx.local_def_id_to_hir_id(local)),
        None => crate::compat::get_all_attrs(tcx, source),
    };
    collect_properties_with_diagnostics(tcx, attrs, callee, "requires")
}

/// Resolve source invariants against the actual ADT arguments at the use site.
pub(crate) fn instantiated_invariants<'tcx>(
    tcx: TyCtxt<'tcx>,
    caller: DefId,
    ty: Ty<'tcx>,
) -> Vec<Property<'tcx>> {
    let ty::TyKind::Adt(adt, args) = *ty.kind_ref() else {
        return Vec::new();
    };
    let mut facts = get_struct_invariants_from_annotation(tcx, adt.did());
    for fact in &mut facts {
        super::place::instantiate_call_property(tcx, caller, args, fact);
    }
    facts
}

/// Read a struct's invariants for the struct or one of its associated functions.
pub(crate) fn get_struct_invariants_from_annotation<'tcx>(
    tcx: TyCtxt<'tcx>,
    def_id: DefId,
) -> Vec<Property<'tcx>> {
    let struct_def_id = if tcx.def_kind(def_id) == DefKind::Struct {
        def_id
    } else if let Some(struct_def_id) = get_adt_def_id_by_adt_method(tcx, def_id) {
        struct_def_id
    } else {
        return Vec::new();
    };
    let Some(local_def_id) = struct_def_id.as_local() else {
        return Vec::new();
    };

    let item = tcx.hir_expect_item(local_def_id);
    if !matches!(item.kind, ItemKind::Struct(..)) {
        return Vec::new();
    }

    let collected = collect_properties_with_diagnostics(
        tcx,
        crate::compat::get_all_attrs(tcx, struct_def_id),
        def_id,
        "invariant",
    );
    for diagnostic in &collected.diagnostics {
        rap_error!("{}", diagnostic.display(tcx));
    }
    let mut invariants = collected.properties;
    // A lifetime in a struct invariant names the struct's generics, even when
    // the parsing context is an associated function without that lifetime. The
    // function knows it as the lifetime that its impl gives to the struct.
    let self_args = self_adt_args(tcx, def_id);
    for inv in &mut invariants {
        bind_alive_regions(tcx, struct_def_id, inv);
        if let Some(args) = self_args {
            instantiate_alive_regions(inv, args);
        }
    }
    invariants
}

/// Bind `Alive(p, 'a)` region idents in a contract to `Region`s, resolving `'a`
/// against `def_id` (the item that declares `'a`: the struct for its
/// invariants, the function for its `requires`).
pub(crate) fn bind_alive_regions<'tcx>(
    tcx: TyCtxt<'tcx>,
    def_id: DefId,
    property: &mut Property<'tcx>,
) {
    map_alive_regions(property, &|arg| match arg {
        PropertyArg::Ident(name) => resolve_region_name(tcx, def_id, name),
        _ => None,
    });
}

/// Replace the lifetime parameters of a struct in its invariant by the ones of
/// a struct type with `args`, such as `'a` by `'x` for `Iter<'x>`.
pub(crate) fn instantiate_alive_regions<'tcx>(
    property: &mut Property<'tcx>,
    args: GenericArgsRef<'tcx>,
) {
    map_alive_regions(property, &|arg| match arg {
        PropertyArg::Region(region) => match region.kind() {
            RegionKind::ReEarlyParam(param) => args.get(param.index as usize)?.as_region(),
            _ => None,
        },
        _ => None,
    });
}

/// Replace the region argument of each `Alive` for which `map` returns one.
fn map_alive_regions<'tcx>(
    property: &mut Property<'tcx>,
    map: &dyn Fn(&PropertyArg<'tcx>) -> Option<Region<'tcx>>,
) {
    match property {
        Property::Atom(atom) => {
            if atom.kind == PropertyKind::Alive
                && let Some(region) = atom.args.get(1).and_then(map)
            {
                atom.args[1] = PropertyArg::Region(region);
            }
        }
        Property::And(and) => {
            for conjunct in &mut and.conjuncts {
                map_alive_regions(conjunct, map);
            }
        }
        Property::Or(or) => {
            for disjunct in &mut or.disjuncts {
                map_alive_regions(disjunct, map);
            }
        }
    }
}

/// Resolve a lifetime name from a contract (e.g. `"a"`, `"static_lifetime"`) to a
/// concrete `Region`. `name` is the raw ident, without the leading `'`.
pub(crate) fn resolve_region_name<'tcx>(
    tcx: TyCtxt<'tcx>,
    def_id: DefId,
    name: &str,
) -> Option<Region<'tcx>> {
    if is_static_lifetime_ident(name) {
        return Some(tcx.lifetimes.re_static);
    }
    let ticked = format!("'{name}");
    let generics = tcx.generics_of(def_id);
    for param in &generics.own_params {
        if matches!(param.kind, GenericParamDefKind::Lifetime)
            && param.name.as_str() == ticked.as_str()
        {
            return Some(Region::new_early_param(
                tcx,
                EarlyParamRegion {
                    index: param.index,
                    name: param.name,
                },
            ));
        }
    }
    None
}

/// Resolve `Owning(self.field...)` invariants on a local returned struct to
/// field-index paths, without requiring a method `self` binding.
pub(crate) fn owning_field_paths_from_annotation<'tcx>(
    tcx: TyCtxt<'tcx>,
    output: Ty<'tcx>,
) -> Vec<Vec<usize>> {
    let ty::Adt(adt, _) = output.kind() else {
        return Vec::new();
    };
    if !adt.did().is_local() || !adt.is_struct() {
        return Vec::new();
    }
    crate::compat::get_all_attrs(tcx, adt.did())
        .into_iter()
        .filter(|attr| is_rapx_named_attr(attr, "invariant"))
        .filter_map(|attr| {
            let text = crate::compat::attribute_to_string(attr);
            parse_rapx_attr(&text, "invariant").ok().flatten()
        })
        .filter(|property| property.tag == "Owning")
        .filter_map(|property| {
            let mut members = Vec::new();
            let mut expr = property.args.first()?;
            while let syn::Expr::Field(field) = expr {
                members.push(&field.member);
                expr = &field.base;
            }
            let syn::Expr::Path(root) = expr else {
                return None;
            };
            if !root.path.is_ident("self") {
                return None;
            }
            let mut ty = output;
            let mut path = Vec::new();
            for member in members.into_iter().rev() {
                let ty::Adt(adt, args) = ty.kind() else {
                    return None;
                };
                let fields = &adt.non_enum_variant().fields;
                let index = match member {
                    syn::Member::Named(name) => fields
                        .iter()
                        .position(|field| field.name.as_str() == name.to_string())?,
                    syn::Member::Unnamed(index) => index.index as usize,
                };
                let field = fields.iter().nth(index)?;
                path.push(index);
                ty = crate::util::mir_utils::field_ty(tcx, field, args);
            }
            Some(path)
        })
        .collect()
}
