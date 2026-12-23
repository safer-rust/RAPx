//! Bind declaration attributes in the signature or ADT that uses them.
use super::ContractClause;
use super::syntax::{AttrProperty, Condition, parse_rapx_attr};
use quote::ToTokens;
use rustc_attr_ir::Attribute;
use rustc_hir::def_id::DefId;
use rustc_middle::ty::TyCtxt;
use rustc_span::{Span, Symbol};

use super::{Property, PropertyKind};

/// Use HIR for local declarations and metadata for external declarations.
pub(super) fn declaration_attrs(tcx: TyCtxt<'_>, source: DefId) -> &[Attribute] {
    match source.as_local() {
        Some(local) => tcx.hir_attrs(tcx.local_def_id_to_hir_id(local)),
        None => crate::compat::get_all_attrs(tcx, source),
    }
}

pub(crate) fn is_rapx_named_attr(attr: &Attribute, name: &str) -> bool {
    let name = Symbol::intern(name);
    crate::compat::attribute_path_matches(attr, &[Symbol::intern("rapx"), name])
        || crate::compat::attribute_path_matches(attr, &[name])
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

/// Parse matching attributes and retain diagnostics for attributes that fail to parse.
fn parse_named_attrs<'tcx>(
    attrs: impl IntoIterator<Item = &'tcx Attribute>,
    attr_name: &str,
    parse_error_label: &str,
) -> impl Iterator<Item = Result<(Option<Span>, String, AttrProperty), ContractDiagnostic>> {
    attrs.into_iter().filter_map(move |attr| {
        if !is_rapx_named_attr(attr, attr_name) {
            return None;
        }
        let span = crate::compat::tool_attribute_span(attr);
        let attr_str = crate::compat::attribute_to_string(attr);
        let error = match parse_rapx_attr(attr_str.as_str(), attr_name) {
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

/// Resolve one parsed property call in `context_def_id`, with its `kind`.
fn resolve_attr_property<'tcx>(
    tcx: TyCtxt<'tcx>,
    context_def_id: DefId,
    property: &AttrProperty,
) -> Vec<Property<'tcx>> {
    let mut properties =
        Property::parse_list(tcx, context_def_id, property.tag.as_str(), &property.args);
    for p in &mut properties {
        p.apply_kind(property.kind.as_deref());
    }
    properties
}

#[derive(Clone, Debug)]
pub(crate) struct Declaration<'tcx> {
    pub span: Option<Span>,
    pub premise: Vec<Property<'tcx>>,
}

pub(crate) type DeclarationClause<'tcx> = ContractClause<'tcx, Declaration<'tcx>>;

pub(super) enum AttributeKind {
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
        let error = |message| ContractDiagnostic { span, message };
        let unresolved = |properties: &[Property<'tcx>]| {
            properties.is_empty()
                || properties
                    .iter()
                    .any(|p| p.contains_kind(PropertyKind::Unknown))
        };
        let mut entry = Vec::new();
        if let Some(condition) = &property.condition {
            if !matches!(kind, AttributeKind::Ensures(_)) {
                diagnostics.push(error(format!(
                    "`if` is only supported in RAPx ensures attrs, found in {name} attr '{text}'"
                )));
                continue;
            }
            if let Condition::Entry(premise) = condition {
                if premise
                    .args
                    .iter()
                    .any(|arg| mentions_return(&arg.to_token_stream().to_string()))
                {
                    diagnostics.push(error(format!(
                        "RAPx {label} attr '{text}': an entry property cannot mention `return`"
                    )));
                    continue;
                }
                entry = resolve_attr_property(tcx, context, premise);
                if unresolved(&entry) {
                    diagnostics.push(error(format!(
                        "Could not bind `if` in RAPx {label} attr '{text}'"
                    )));
                    continue;
                }
            }
        }
        let mut properties = resolve_attr_property(tcx, context, &property);
        if unresolved(&properties) && (property.tag != "Unknown" || properties.is_empty()) {
            diagnostics.push(error(format!("Could not bind RAPx {label} attr '{text}'")));
            if matches!(kind, AttributeKind::Ensures(_)) {
                continue;
            }
        }
        if let Some(Condition::Return(expected)) = property.condition
            && !super::ensures::guard_return(tcx, context, expected, &mut properties)
        {
            diagnostics.push(error(format!(
                "RAPx {label} attr '{text}': expected a bool return type"
            )));
            continue;
        }
        clauses.push(DeclarationClause {
            site: Declaration {
                span,
                premise: entry,
            },
            properties,
        });
    }
    clauses
}

pub(super) fn collect_properties_with_diagnostics<'tcx>(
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

/// Whether contract source text names the `return` place.
pub(crate) fn mentions_return(text: &str) -> bool {
    text.split(|c: char| !(c.is_ascii_alphanumeric() || c == '_'))
        .any(|word| word == "return")
}
