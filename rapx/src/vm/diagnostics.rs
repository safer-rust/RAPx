//! Path-scoped diagnostic evidence and its current MIR source location.

use super::VmExecutor;
use crate::compat::FxHashSet;
use rustc_hir::def_id::DefId;
use rustc_middle::ty::TyCtxt;
use rustc_span::Span;

pub(crate) const UNRESOLVED_POINTEE_DROP: &str = "in-place destructor target not resolved";

/// Source location of the MIR item currently being replayed.
#[derive(Clone, Copy, Debug)]
pub(crate) struct ActiveMirLocation {
    pub def_id: DefId,
    pub block: usize,
    pub item: ActiveMirItem,
    pub span: Span,
}

#[derive(Clone, Copy, Debug)]
pub(crate) enum ActiveMirItem {
    Statement(usize),
    Terminator,
}

impl ActiveMirLocation {
    fn label(&self, tcx: TyCtxt<'_>) -> String {
        let function = tcx.def_path_str(self.def_id);
        match self.item {
            ActiveMirItem::Statement(index) => {
                format!("{function} bb{} statement {index}", self.block)
            }
            ActiveMirItem::Terminator => format!("{function} bb{} terminator", self.block),
        }
    }
}

/// Diagnostic evidence collected while replaying one path.
#[derive(Default, Clone)]
pub(crate) struct Diagnostics {
    /// Current MIR item used to locate new diagnostics and memory events.
    pub(crate) active_mir: Option<ActiveMirLocation>,
    unsupported_mir: bool,
    unattributed_unsupported: bool,
    unsupported_details: FxHashSet<String>,
    unsupported_effects: FxHashSet<String>,
    missing_mir: FxHashSet<String>,
    incomplete_inline_branch: bool,
    /// An arbitrary result is sufficient for a proof, but cannot witness a
    /// concrete failure without knowing the actual implementation.
    pub(crate) abstract_trait_call: Option<DefId>,
}

impl Diagnostics {
    pub(crate) fn location_label(&self, tcx: TyCtxt<'_>) -> Option<String> {
        self.active_mir.as_ref().map(|location| location.label(tcx))
    }

    pub(crate) fn is_unsupported(&self) -> bool {
        self.unsupported_mir
    }

    pub(crate) fn mark_unsupported(&mut self) {
        self.unsupported_mir = true;
        self.unattributed_unsupported = true;
    }

    pub(crate) fn mark_unsupported_if(&mut self, condition: bool) {
        if condition {
            self.mark_unsupported();
        }
    }

    pub(crate) fn has_incomplete_inline_branch(&self) -> bool {
        self.incomplete_inline_branch
    }

    pub(crate) fn unsupported_details(&self) -> &FxHashSet<String> {
        &self.unsupported_details
    }

    pub(crate) fn unsupported_effects(&self) -> &FxHashSet<String> {
        &self.unsupported_effects
    }

    pub(crate) fn missing_mir(&self) -> &FxHashSet<String> {
        &self.missing_mir
    }

    pub(crate) fn record_unsupported(&mut self, location: Option<&str>, operation: &str) {
        self.unsupported_mir = true;
        self.unsupported_details.insert(format!(
            "{}: {operation}",
            location.unwrap_or("unknown location")
        ));
    }

    pub(crate) fn record_unsupported_effect(&mut self, location: Option<&str>, effect: &str) {
        self.unsupported_mir = true;
        self.unsupported_effects.insert(format!(
            "{}: {effect}",
            location.unwrap_or("unknown location")
        ));
    }

    pub(crate) fn record_missing_mir(&mut self, location: Option<&str>, callee: &str) {
        self.unsupported_mir = true;
        self.missing_mir.insert(format!(
            "{callee} at {}",
            location.unwrap_or("unknown location")
        ));
    }

    pub(crate) fn only_unsupported_effect_since(&self, before: &Self, effect: &str) -> bool {
        self.unsupported_mir
            && !before.unsupported_mir
            && !self.unattributed_unsupported
            && self.unsupported_effects.len() > before.unsupported_effects.len()
            && self
                .unsupported_effects
                .difference(&before.unsupported_effects)
                .all(|entry| entry.ends_with(effect))
            && self.unsupported_details == before.unsupported_details
            && self.missing_mir == before.missing_mir
    }

    pub(crate) fn recover_unsupported_effect(&mut self, before: &Self, effect: &str) {
        if self.only_unsupported_effect_since(before, effect) {
            self.unsupported_effects = before.unsupported_effects.clone();
            self.unsupported_mir = before.unsupported_mir;
        }
    }

    pub(crate) fn only_missing_mir_since(&self, before: &Self) -> bool {
        self.unsupported_mir
            && !before.unsupported_mir
            && !self.unattributed_unsupported
            && self.missing_mir.len() > before.missing_mir.len()
            && self.unsupported_details == before.unsupported_details
            && self.unsupported_effects == before.unsupported_effects
    }

    pub(crate) fn recover_missing_mir(&mut self, before: &Self) {
        if self.only_missing_mir_since(before) {
            self.missing_mir = before.missing_mir.clone();
            self.unsupported_mir = before.unsupported_mir;
        }
    }

    pub(crate) fn needs_statement_fallback(&self, was_unsupported: bool) -> bool {
        !was_unsupported
            && self.unsupported_mir
            && self.unsupported_details.is_empty()
            && self.unsupported_effects.is_empty()
    }

    pub(crate) fn needs_terminator_fallback(
        &self,
        was_unsupported: bool,
        previous_missing_mir: usize,
    ) -> bool {
        self.needs_statement_fallback(was_unsupported)
            && self.missing_mir.len() == previous_missing_mir
    }

    pub(crate) fn missing_mir_count(&self) -> usize {
        self.missing_mir.len()
    }

    pub(crate) fn merge_inline_fallback(&mut self, explored: &Self) {
        self.missing_mir
            .extend(explored.missing_mir.iter().cloned());
        self.incomplete_inline_branch = true;
    }
}

impl<'tcx> VmExecutor<'tcx> {
    pub(crate) fn diagnostics(&self) -> &Diagnostics {
        &self.path_state.diagnostics
    }

    pub(crate) fn recover_unsupported_effect(&mut self, before: &Diagnostics, effect: &str) {
        self.path_state
            .diagnostics
            .recover_unsupported_effect(before, effect);
    }

    pub(crate) fn recover_missing_mir(&mut self, before: &Diagnostics) {
        self.path_state.diagnostics.recover_missing_mir(before);
    }
}

impl<'tcx> VmExecutor<'tcx> {
    pub(crate) fn record_unsupported(&mut self, operation: &str) {
        let location = self.path_state.diagnostics.location_label(self.tcx);
        self.path_state
            .diagnostics
            .record_unsupported(location.as_deref(), operation);
    }

    pub(crate) fn record_unsupported_effect(&mut self, effect: &str) {
        let location = self.path_state.diagnostics.location_label(self.tcx);
        self.path_state
            .diagnostics
            .record_unsupported_effect(location.as_deref(), effect);
    }

    pub(crate) fn record_missing_mir(&mut self, callee: DefId) {
        let location = self.path_state.diagnostics.location_label(self.tcx);
        self.path_state
            .diagnostics
            .record_missing_mir(location.as_deref(), &self.tcx.def_path_str(callee));
    }
}
