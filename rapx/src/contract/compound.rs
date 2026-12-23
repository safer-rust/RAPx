//! Collect crate-local predicates and resolve their arguments in the calling signature.
use crate::contract::render::RenderArg as _;
use std::{
    collections::HashMap,
    sync::{OnceLock, RwLock},
};

use super::{ContractExpr, Property};
use rustc_attr_ir::Attribute;
use rustc_hir::def_id::{CrateNum, LOCAL_CRATE};
use rustc_span::Symbol;
pub(crate) use safety_tags::expand::subsumption_closure;
use safety_tags::{
    compound::{CompoundSpec, extract_def_property_string, render_expr_src},
    expand::Registry,
};
use syn::Expr;

/// Resolve a call-site argument expression to its display form, following the
/// compound parameter's declared role so internal placeholders (e.g. `Arg_0` from a
/// JSON contract) render as the actual parameter name.
fn resolve_arg_string<'tcx>(
    tcx: rustc_middle::ty::TyCtxt<'tcx>,
    def_id: rustc_hir::def_id::DefId,
    param_ty: &str,
    expr: &Expr,
) -> String {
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
            super::render::display_expr_user_friendly(&ce, tcx, None, Some(def_id))
        }
        _ => render_expr_src(expr),
    }
}

/// Per-crate user compounds, registered from `#[rapx::def_property]` attributes.
///
/// Keyed by `CrateNum` so that compounds defined in one crate cannot leak into (or
/// collide with) another crate analyzed in the same process.  A crate's own
/// compounds shadow builtin compounds of the same name.
fn user_compounds_map() -> &'static RwLock<HashMap<CrateNum, Registry>> {
    static USER: OnceLock<RwLock<HashMap<CrateNum, Registry>>> = OnceLock::new();
    USER.get_or_init(|| RwLock::new(HashMap::new()))
}

// Release the registry read lock before binding nested compounds.
fn lookup(krate: CrateNum, name: &str, check_cycle: bool) -> Option<CompoundSpec> {
    let table = user_compounds_map()
        .read()
        .expect("compound table poisoned");
    let registry = table.get(&krate).unwrap_or(Registry::builtins());
    if check_cycle {
        registry
            .checked(name)
            .unwrap_or_else(|error| {
                rap_error!("{error}");
                None
            })
            .cloned()
    } else {
        registry.lookup(name).cloned()
    }
}
pub(crate) fn find_compound(krate: CrateNum, name: &str) -> Option<CompoundSpec> {
    lookup(krate, name, false)
}

/// Expand a named compound against concrete argument expressions.
pub(crate) fn expand_compound<'tcx>(
    tcx: rustc_middle::ty::TyCtxt<'tcx>,
    def_id: rustc_hir::def_id::DefId,
    name: &str,
    exprs: &[Expr],
) -> Option<Vec<Property<'tcx>>> {
    let compound = lookup(def_id.krate, name, true)?;
    let mut props = compound
        .expand(
            exprs,
            |tag, args| super::builder::parse_list(tcx, def_id, tag, args),
            |message| {
                rap_warn!("{message}");
            },
        )
        .map_err(|err| {
            rap_warn!("{err}");
        })
        .ok()?;
    compound.attach_origin(&mut props, exprs, |role, e| {
        resolve_arg_string(tcx, def_id, role, e)
    });
    Some(props)
}

fn register_compounds_from_source(krate: CrateNum, source: &str) -> usize {
    user_compounds_map()
        .write()
        .expect("compound table poisoned")
        .entry(krate)
        .or_insert_with(|| Registry::builtins().clone())
        .register(source)
        .unwrap_or_else(|err| {
            rap_error!("failed to parse contract compound: {err}");
            0
        })
}

/// Scan the local crate for `#[rapx::def_property("...")]` tool attributes
/// (emitted by the `safety_tags::pred` proc-macro) and register each embedded
/// compound-property string.  Returns the number of compounds registered.
pub(crate) fn register_compound_properties(tcx: rustc_middle::ty::TyCtxt<'_>) -> usize {
    struct Visitor<'tcx> {
        tcx: rustc_middle::ty::TyCtxt<'tcx>,
        count: usize,
    }

    impl<'tcx> rustc_hir::intravisit::Visitor<'tcx> for Visitor<'tcx> {
        fn visit_item(&mut self, item: &'tcx rustc_hir::Item<'tcx>) {
            let attrs = self.tcx.hir_attrs(item.hir_id());
            for attr in attrs {
                if !is_def_property_attr(attr) {
                    continue;
                }
                let attr_str = crate::compat::attribute_to_string(attr);
                if let Some(def_str) = extract_def_property_string(&attr_str) {
                    let n = register_compounds_from_source(LOCAL_CRATE, &def_str);
                    if n > 0 {
                        rap_info!(
                            "rapx: registered {n} contract compound(s) from #[rapx::def_property]"
                        );
                    }
                    self.count += n;
                }
            }
            rustc_hir::intravisit::walk_item(self, item);
        }
    }

    let mut v = Visitor { tcx, count: 0 };
    tcx.hir_visit_all_item_likes_in_crate(&mut v);
    v.count
}

/// Whether an attribute path is `rapx::def_property` (or the bare form with the
/// tool prefix stripped).
fn is_def_property_attr(attr: &Attribute) -> bool {
    let name = Symbol::intern("def_property");
    crate::compat::attribute_path_matches(attr, &[Symbol::intern("rapx"), name])
        || crate::compat::attribute_path_matches(attr, &[name])
}
