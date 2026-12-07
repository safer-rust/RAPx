//! Constructor MIR selection shared by path expansion and the symbolic VM.

use crate::contract::type_invariants::constructor_result_has_invariant;
use crate::def_ids::other_api;
use crate::util::fn_info::{self, FnKind};
use rustc_hir::def_id::DefId;
use rustc_middle::ty::TyCtxt;

/// Internal constructor policy; `Expand` and `Skip` also describe the selected result.
#[derive(Debug, Clone, Copy, Default)]
pub(crate) enum ConstructorMirMode {
    /// Prefer available MIR over registered call models, even with a result invariant.
    Expand,
    /// Skip MIR and model the constructor result; produced by the policy below.
    Skip,
    /// Expand available MIR except for selected constructors with result models;
    /// use a result invariant when MIR is unavailable.
    #[default]
    Default,
    /// Use a result invariant when present; otherwise follow `Default`.
    InvariantFirst,
}

/// Select how this constructor is handled by both path expansion and the VM.
/// `Default` usually selects `Expand` when MIR is available; `InvariantFirst`
/// selects `Skip` only when the result has an invariant.
pub(crate) fn effective_constructor_mir_mode(
    tcx: TyCtxt<'_>,
    callee: DefId,
    mode: ConstructorMirMode,
) -> ConstructorMirMode {
    debug_assert_eq!(fn_info::get_type(tcx, callee), FnKind::Constructor);
    match mode {
        ConstructorMirMode::Default
            if tcx.is_mir_available(callee) && !uses_constructor_result_model(tcx, callee) =>
        {
            ConstructorMirMode::Expand
        }
        ConstructorMirMode::Default | ConstructorMirMode::InvariantFirst
            if constructor_result_has_invariant(tcx, callee) =>
        {
            ConstructorMirMode::Skip
        }
        ConstructorMirMode::InvariantFirst => ConstructorMirMode::Default,
        mode => mode,
    }
}

/// Constructors using registered result models under the default policy.
fn uses_constructor_result_model(tcx: TyCtxt<'_>, callee: DefId) -> bool {
    other_api::is_nonnull_dangling(tcx, callee) || other_api::is_box_new(tcx, callee)
}
