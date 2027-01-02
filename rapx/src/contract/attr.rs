//! Collect and bind source attributes on functions, structs and crate-local predicates.

use super::{ContractClause, Property, PropertyArg, is_static_lifetime_ident, resolve::parse_list};
use crate::compat::GenericArgsRef;
#[cfg(not(rapx_ty_kind_ref))]
use crate::compat::TyKindRef as _;
use crate::util::fn_info::{get_adt_def_id_by_adt_method, self_adt_args};
use rustc_attr_ir::Attribute;
use rustc_hir::{
    ItemKind,
    def::DefKind,
    def_id::{CrateNum, DefId, LOCAL_CRATE},
};
use rustc_middle::ty::{
    self, EarlyParamRegion, GenericParamDefKind, Region, RegionKind, Ty, TyCtxt,
};
use rustc_span::{Span, Symbol};
use safety_tags::{
    bind::DeclarationError,
    compound::{CompoundSpec, extract_def_property_string},
    expand::Registry,
    ir::map_alive_regions,
    syntax::{AttrProperty, parse_contract_attr},
};
use std::{
    collections::HashMap,
    sync::{OnceLock, RwLock},
};
use syn::Expr;

/// Use HIR for local declarations and metadata for external declarations.
pub(super) fn declaration_attrs(tcx: TyCtxt<'_>, source: DefId) -> &[Attribute] {
    match source.as_local() {
        Some(local) => tcx.hir_attrs(tcx.local_def_id_to_hir_id(local)),
        None => crate::compat::get_all_attrs(tcx, source),
    }
}

pub(crate) fn is_named_contract_attr(attr: &Attribute, name: &str) -> bool {
    crate::compat::contract_attr_matches(attr, &[], name)
        || (name == "invariant" && crate::compat::contract_attr_matches(attr, &[name], "any"))
        || crate::compat::attribute_path_matches(attr, &[Symbol::intern(name)])
}

#[derive(Clone, Debug)]
pub(crate) struct ContractDiagnostic {
    span: Option<Span>,
    message: String,
}

impl ContractDiagnostic {
    pub(crate) fn display(&self, tcx: TyCtxt<'_>) -> String {
        match self.span {
            Some(span) => format!(
                "{}: {}",
                tcx.sess.source_map().span_to_diagnostic_string(span),
                self.message
            ),
            None => self.message.clone(),
        }
    }
}

#[derive(Clone, Debug, Default)]
pub(crate) struct CollectedProperties<'tcx> {
    pub(crate) properties: Vec<Property<'tcx>>,
    pub(crate) diagnostics: Vec<ContractDiagnostic>,
}

impl CollectedProperties<'_> {
    pub(crate) fn is_empty(&self) -> bool {
        self.properties.is_empty() && self.diagnostics.is_empty()
    }
}

pub(crate) fn requirement_name(attr: &Attribute) -> Option<&'static str> {
    if crate::compat::contract_attr_matches(attr, &["requires"], "any") {
        return Some("requires");
    }
    ["requires", "hazard", "option"]
        .into_iter()
        .find(|name| is_named_contract_attr(attr, name))
}

/// Summaries and predicate helpers must not bypass a declared precondition.
pub(crate) fn has_requirement(attr: &Attribute) -> bool {
    requirement_name(attr).is_some()
        || crate::compat::contract_attr_matches(attr, &[], "rust_requires")
}

// safety-tags 0.11.1 accepts scoped any only on requires. Use the same
// property grammar for both invariant spellings, keeping the original span.
fn parse_source_attr(text: &str, name: &str) -> syn::Result<Option<AttrProperty>> {
    if name == "invariant"
        && let Some((kind, attr)) = safety_tags::syntax::scoped_attribute(text, &[name])?
        && kind == "any"
    {
        let syn::Meta::List(list) = attr.meta else {
            return Ok(None);
        };
        let args = list.tokens;
        let normalized = quote::quote!(#[rapx::invariant(any(#args))]);
        return parse_contract_attr(&normalized.to_string(), name);
    }
    parse_contract_attr(text, name)
}

/// Parse matching attributes and retain diagnostics for attributes that fail to parse.
fn parse_named_attrs<'tcx>(
    attrs: impl IntoIterator<Item = &'tcx Attribute>,
    attr_name: &str,
    parse_error_label: &str,
) -> impl Iterator<Item = Result<(Option<Span>, String, AttrProperty), ContractDiagnostic>> {
    attrs.into_iter().filter_map(move |attr| {
        let attr_name = if attr_name == "requires" {
            requirement_name(attr)?
        } else if is_named_contract_attr(attr, attr_name) {
            attr_name
        } else {
            return None;
        };
        let span = crate::compat::tool_attribute_span(attr);
        let attr_str = crate::compat::attribute_to_string(attr);
        let error = match parse_source_attr(&attr_str, attr_name) {
            Ok(Some(property)) => return Some(Ok((span, attr_str, property))),
            Ok(None) => "expected a property call".into(),
            Err(err) => err.to_string(),
        };
        Some(Err(ContractDiagnostic {
            span,
            message: format!("Failed to parse RAPx {parse_error_label} attr '{attr_str}': {error}"),
        }))
    })
}

pub(crate) type Declaration<'tcx> = safety_tags::ir::Declaration<Property<'tcx>, Span>;
pub(crate) type DeclarationClause<'tcx> = ContractClause<'tcx, Declaration<'tcx>>;

enum AttributeKind {
    Requires,
    Invariant,
    Ensures(&'static str),
}

/// Bind each source attribute once. An invalid premise must never become an
/// empty (unconditional) premise. Keep unresolved requirements visible to
/// the verifier along with their diagnostics.
fn bind_declarations<'tcx>(
    tcx: TyCtxt<'tcx>,
    attrs: impl IntoIterator<Item = &'tcx Attribute>,
    context: DefId,
    kind: AttributeKind,
    diagnostics: &mut Vec<ContractDiagnostic>,
) -> Vec<DeclarationClause<'tcx>> {
    let (name, label) = match kind {
        AttributeKind::Requires => ("requires", "requires"),
        AttributeKind::Invariant => ("invariant", "invariant"),
        AttributeKind::Ensures(label) => ("ensures", label),
    };
    let mut clauses = Vec::new();
    for parsed in parse_named_attrs(attrs, name, label) {
        let (span, text, property) = match parsed {
            Ok(parsed) => parsed,
            Err(error) => {
                diagnostics.push(error);
                continue;
            }
        };

        let clause = safety_tags::bind::declaration(
            &property,
            span,
            matches!(kind, AttributeKind::Ensures(_)),
            |tag, args| {
                let mut properties = parse_list(tcx, context, tag, args);
                super::resolve::retain_source_call(&mut properties, tag, args.iter());
                properties
            },
            || super::resolve::returns_bool(tcx, context),
            |err| {
                use DeclarationError::*;
                let message = match err {
                    ConditionalRequirement => format!(
                        "`if` is only supported in RAPx ensures attrs, found in {name} attr '{text}'"
                    ),
                    ReturnInPremise => format!(
                        "RAPx {label} attr '{text}': an entry property cannot mention `return`"
                    ),
                    UnresolvedPremise => {
                        format!("Could not bind `if` in RAPx {label} attr '{text}'")
                    }
                    UnresolvedProperty => format!("Could not bind RAPx {label} attr '{text}'"),
                    NonBooleanReturn => {
                        format!("RAPx {label} attr '{text}': expected a bool return type")
                    }
                };
                diagnostics.push(ContractDiagnostic { span, message });
            },
        );
        clauses.extend(clause);
    }
    clauses
}

fn collect_properties_with_diagnostics<'tcx>(
    tcx: TyCtxt<'tcx>,
    attrs: impl IntoIterator<Item = &'tcx Attribute>,
    context: DefId,
    kind: AttributeKind,
) -> CollectedProperties<'tcx> {
    let mut diagnostics = Vec::new();
    let properties = bind_declarations(tcx, attrs, context, kind, &mut diagnostics)
        .into_iter()
        .flat_map(|clause| clause.properties)
        .collect();
    CollectedProperties {
        properties,
        diagnostics,
    }
}

pub(crate) fn declared_ensures<'tcx>(
    tcx: TyCtxt<'tcx>,
    id: DefId,
    label: &'static str,
) -> Vec<DeclarationClause<'tcx>> {
    let mut diagnostics = Vec::new();
    let clauses = bind_declarations(
        tcx,
        declaration_attrs(tcx, id),
        id,
        AttributeKind::Ensures(label),
        &mut diagnostics,
    );
    for error in diagnostics {
        rap_error!("{}", error.display(tcx));
    }
    clauses
}

fn rust_predicates<'tcx>(
    tcx: TyCtxt<'tcx>,
    id: DefId,
    kind: super::rust_predicate::Kind,
    diagnostics: &mut Vec<ContractDiagnostic>,
) -> Vec<DeclarationClause<'tcx>> {
    let mut clauses = Vec::new();
    for attr in declaration_attrs(tcx, id) {
        let Some(span) = crate::compat::tool_attribute_span(attr) else {
            continue;
        };
        let text = crate::compat::attribute_to_string(attr);
        let Ok(Some((name, parsed))) = safety_tags::syntax::scoped_attribute(&text, &[]) else {
            continue;
        };
        if name != kind.attribute() {
            continue;
        }
        match super::rust_predicate::bind(tcx, id, &parsed, span, kind) {
            Ok(property) => clauses.push(ContractClause {
                site: Declaration {
                    span: Some(span),
                    premise: Vec::new(),
                },
                properties: vec![property],
            }),
            Err(message) => diagnostics.push(ContractDiagnostic {
                span: Some(span),
                message,
            }),
        }
    }
    clauses
}

/// Rust ensures are exit obligations. Do not export them as trusted call summaries.
pub(crate) fn function_ensures<'tcx>(
    tcx: TyCtxt<'tcx>,
    id: DefId,
) -> (Vec<DeclarationClause<'tcx>>, Vec<ContractDiagnostic>) {
    let mut diagnostics = Vec::new();
    let mut clauses = if tcx.def_kind(id) == DefKind::Fn {
        bind_declarations(
            tcx,
            declaration_attrs(tcx, id),
            id,
            AttributeKind::Ensures("function ensures"),
            &mut diagnostics,
        )
    } else {
        Vec::new()
    };
    clauses.extend(rust_predicates(
        tcx,
        id,
        super::rust_predicate::Kind::Ensures,
        &mut diagnostics,
    ));
    (safety_tags::ir::finish_ensures(clauses), diagnostics)
}

/// Check whether a local struct declares a RAPx invariant without parsing it.
pub(crate) fn has_rapx_struct_invariant(tcx: TyCtxt<'_>, struct_def_id: DefId) -> bool {
    if tcx.def_kind(struct_def_id) != DefKind::Struct {
        return false;
    }
    let Some(local_def_id) = struct_def_id.as_local() else {
        return false;
    };
    tcx.hir_attrs(tcx.local_def_id_to_hir_id(local_def_id))
        .iter()
        .any(|attr| {
            is_named_contract_attr(attr, "invariant")
                || crate::compat::contract_attr_matches(attr, &[], "rust_invariant")
        })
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
    let source = super::trait_method_or_self(tcx, callee);
    let attrs = declaration_attrs(tcx, source);
    let mut result =
        collect_properties_with_diagnostics(tcx, attrs, callee, AttributeKind::Requires);
    let rust = rust_predicates(
        tcx,
        source,
        super::rust_predicate::Kind::Requires,
        &mut result.diagnostics,
    );
    result
        .properties
        .extend(rust.into_iter().flat_map(|clause| clause.properties));
    result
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
    struct_invariants(tcx, def_id).properties
}

pub(crate) fn struct_invariants<'tcx>(
    tcx: TyCtxt<'tcx>,
    def_id: DefId,
) -> CollectedProperties<'tcx> {
    let struct_def_id = if tcx.def_kind(def_id) == DefKind::Struct {
        def_id
    } else if let Some(struct_def_id) = get_adt_def_id_by_adt_method(tcx, def_id) {
        struct_def_id
    } else {
        return CollectedProperties::default();
    };
    let Some(local_def_id) = struct_def_id.as_local() else {
        return CollectedProperties::default();
    };

    let item = tcx.hir_expect_item(local_def_id);
    if !matches!(item.kind, ItemKind::Struct(..)) {
        return CollectedProperties::default();
    }

    use super::rust_predicate::InvariantSource;
    let mut collected = CollectedProperties::default();
    let mut tags = Vec::new();
    for attr in crate::compat::get_all_attrs(tcx, struct_def_id) {
        let rust = crate::compat::contract_attr_matches(attr, &[], "rust_invariant");
        if !rust && !is_named_contract_attr(attr, "invariant") {
            continue;
        }
        if !rust && !crate::compat::contract_attr_matches(attr, &[], "invariant") {
            tags.push(attr);
            continue;
        }
        let text = crate::compat::attribute_to_string(attr);
        let parsed = safety_tags::syntax::scoped_attribute(&text, &[])
            .ok()
            .flatten();
        let expr = parsed.and_then(|(_, attr)| attr.parse_args::<Expr>().ok());
        let (name, source) = match expr {
            Some(Expr::Call(ref call))
                if !rust
                    && let Expr::Path(path) = call.func.as_ref()
                    && let Some(ident) = path.path.get_ident() =>
            {
                let name = ident.to_string();
                // Existing primitive and compound tags keep their declared semantics.
                if safety_tags::spec::find_spec(&name).is_some()
                    || find_compound(struct_def_id.krate, &name).is_some()
                {
                    tags.push(attr);
                    continue;
                }
                let binding = super::rust_predicate::project_tag(tcx, struct_def_id, &name);
                let id = match binding {
                    Ok(None) => {
                        tags.push(attr);
                        continue;
                    }
                    Ok(Some(id)) => id,
                    Err(message) => {
                        collected.diagnostics.push(ContractDiagnostic {
                            span: crate::compat::tool_attribute_span(attr),
                            message,
                        });
                        continue;
                    }
                };
                let args = call
                    .args
                    .iter()
                    .map(|arg| match arg {
                        Expr::Path(p) if p.qself.is_none() => {
                            p.path.get_ident().map(ToString::to_string)
                        }
                        _ => None,
                    })
                    .collect::<Option<Vec<_>>>();
                let Some(args) = args.filter(|args| {
                    !args.is_empty() && (args.len() == 1 || !args.iter().any(|arg| arg == "self"))
                }) else {
                    collected.diagnostics.push(ContractDiagnostic {
                        span: crate::compat::tool_attribute_span(attr),
                        message: format!(
                            "project tag `{name}` expects self or one or more field names"
                        ),
                    });
                    continue;
                };
                (name, InvariantSource::Tag(id, args))
            }
            Some(Expr::MethodCall(call))
                if call.args.is_empty()
                    && call.turbofish.is_none()
                    && matches!(call.receiver.as_ref(), Expr::Path(p) if p.path.is_ident("self")) =>
            {
                (call.method.to_string(), InvariantSource::Method)
            }
            Some(Expr::Path(p)) if rust && p.path.get_ident().is_some() => (
                p.path.get_ident().unwrap().to_string(),
                InvariantSource::Named,
            ),
            _ if !rust => {
                tags.push(attr);
                continue;
            }
            _ => {
                collected.diagnostics.push(ContractDiagnostic {
                    span: crate::compat::tool_attribute_span(attr),
                    message:
                        "expected rust_invariant(predicate) or rust_invariant(self.predicate())"
                            .into(),
                });
                continue;
            }
        };
        // Static helpers have neither a receiver nor a constructed value.
        if def_id != struct_def_id
            && crate::util::fn_info::get_type(tcx, def_id) == crate::util::fn_info::FnKind::Fn
        {
            continue;
        }
        match super::rust_predicate::bind_invariant(tcx, struct_def_id, def_id, &name, source) {
            Ok(fact) => collected.properties.push(fact),
            Err(message) => collected.diagnostics.push(ContractDiagnostic {
                span: crate::compat::tool_attribute_span(attr),
                message,
            }),
        }
    }
    let ordinary = collect_properties_with_diagnostics(tcx, tags, def_id, AttributeKind::Invariant);
    collected.properties.extend(ordinary.properties);
    collected.diagnostics.extend(ordinary.diagnostics);
    // A lifetime in a struct invariant names the struct's generics, even when
    // the parsing context is an associated function without that lifetime. The
    // function knows it as the lifetime that its impl gives to the struct.
    let self_args = self_adt_args(tcx, def_id);
    for inv in &mut collected.properties {
        bind_alive_regions(tcx, struct_def_id, inv);
        if let Some(args) = self_args {
            instantiate_alive_regions(inv, args);
        }
    }
    collected
}

/// Bind `Alive::<'a>(p)` region idents in a contract to `Region`s, resolving `'a`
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
    tcx: TyCtxt<'tcx>,
    def_id: DefId,
    name: &str,
    exprs: &[Expr],
) -> Option<Vec<Property<'tcx>>> {
    let compound = lookup(def_id.krate, name, true)?;
    compound
        .expand(
            exprs,
            |tag, args| parse_list(tcx, def_id, tag, args),
            |message| {
                rap_warn!("{message}");
            },
            |role, e| super::resolve::compound_arg(tcx, def_id, role, e),
        )
        .map_err(|err| {
            rap_warn!("{err}");
        })
        .ok()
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
/// (emitted by the `safety_tags::tag` proc-macro) and register each embedded
/// compound-property string.  Returns the number of compounds registered.
pub(crate) fn register_compound_properties(tcx: TyCtxt<'_>) -> usize {
    struct Visitor<'tcx> {
        tcx: TyCtxt<'tcx>,
        count: usize,
    }

    impl<'tcx> rustc_hir::intravisit::Visitor<'tcx> for Visitor<'tcx> {
        fn visit_item(&mut self, item: &'tcx rustc_hir::Item<'tcx>) {
            let attrs = self.tcx.hir_attrs(item.hir_id());
            for attr in attrs {
                if !is_named_contract_attr(attr, "def_property") {
                    continue;
                }
                let attr_str = crate::compat::attribute_to_string(attr);
                if let Some(def_str) = extract_def_property_string(&attr_str) {
                    let n = register_compounds_from_source(LOCAL_CRATE, &def_str);
                    if n > 0 {
                        rap_info!("rapx: registered {n} contract compound(s) from def_property");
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
