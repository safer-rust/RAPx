//! VM observations used by verification and other checkers.

use rustc_hir::def_id::DefId;
use rustc_middle::{mir::Local, ty::Ty};
use z3::ast::Int;

use crate::vm::{VmExecutor, diagnostics::Diagnostics, state::{AllocId, VmValue}};

impl<'z3, 'tcx> VmExecutor<'z3, 'tcx> {
    pub(crate) fn diagnostics(&self) -> &Diagnostics {
        &self.path_state.diagnostics
    }

    pub(crate) fn current_def_id(&self) -> DefId {
        self.path_state.current_frame.current_def_id
    }

    pub(crate) fn local_alloc_id(&self, local: Local) -> Option<AllocId> {
        self.path_state.current_frame.local_alloc.get(&local).copied()
    }

    pub(crate) fn local_allocations(&self) -> impl Iterator<Item = (Local, AllocId)> + '_ {
        self.path_state.current_frame.local_alloc.iter().map(|(&local, &id)| (local, id))
    }

    pub(crate) fn cached_size(&self, ty: Ty<'tcx>) -> Option<&Int<'z3>> {
        self.path_state.constraints.term_caches.sizes.get(&ty)
    }

    pub(crate) fn inline_truncated(&self) -> bool {
        self.path_state.inline.inline_truncated
    }

    pub(crate) fn has_matching_index_access_fact(&self, slice_val: &VmValue<'z3, 'tcx>, index_val: &VmValue<'z3, 'tcx>) -> bool {
        let Some(slice_len) = self.len_from_value(slice_val) else { return false };
        index_val.facts.index_bounds.as_deref().is_some_and(|facts| facts.iter().any(|fact| {
            fact.slice_term == slice_val.z3_term
                && fact.slice_len == slice_len
                && fact.slice_alloc == slice_val.provenance_alloc_id()
                && fact.index_term == index_val.z3_term
        }))
    }
}
