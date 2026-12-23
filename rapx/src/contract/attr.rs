//! Bind declaration attributes in the signature or ADT that uses them.
use super::ContractClause;
use super::syntax::{AttrProperty, parse_rapx_attr};
use rustc_attr_ir::Attribute;
use rustc_hir::def_id::DefId;
use rustc_middle::ty::TyCtxt;
use rustc_span::{Span, Symbol};
use safety_tags::bind::DeclarationError;

use super::Property;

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

pub(crate) type Declaration<'tcx> = safety_tags::ir::Declaration<Property<'tcx>, Span>;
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

        let clause = safety_tags::bind::declaration(
            &property,
            span,
            matches!(kind, AttributeKind::Ensures(_)),
            |tag, args| super::builder::parse_list(tcx, context, tag, args),
            || super::ensures::returns_bool(tcx, context),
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
