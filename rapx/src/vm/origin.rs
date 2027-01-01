//! Resolve VM values to their originating local or parameter.

use super::state::{VmExecutor, VmValue};
use rustc_hir::def_id::DefId;
use rustc_middle::mir::Local;

/// Information about a value's ultimate origin.
#[derive(Clone, Debug)]
pub(crate) struct VmOrigin {
    /// The local (parameter or stack variable) that is the root source.
    pub local: Local,
    /// The type of the origin local (Ref/MutRef/RawPtr/Adt/...).
    pub kind: VmOriginKind,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum VmOriginKind {
    MutRef,
    SharedRef,
    /// A raw pointer (`*const T` / `*mut T`). The const/mut distinction is
    /// compile-time-only (the casts are safe in both directions), so both are
    /// treated as one origin kind for alias analysis.
    RawPtr,
    /// Type identity only. Ownership requires separate evidence.
    Adt(DefId),
    Unknown,
}

impl<'tcx> VmExecutor<'tcx> {
    /// Trace the origin of a pointer value through VM provenance.
    ///
    /// Given a VmValue (extracted from a query argument), follows
    /// its provenance back to determine where the allocation came from.
    pub(crate) fn resolve_origin(&self, value: &VmValue<'tcx>) -> Option<VmOrigin> {
        let id = value.provenance_alloc_id()?;
        self.all_local_values()
            .into_iter()
            .filter(|(_, val)| val.provenance_alloc_id() == Some(id))
            .map(|(local, _)| VmOrigin {
                local,
                kind: self.classify_local(local),
            })
            .min_by_key(|origin| {
                let param = (1..=self.frame_body().arg_count).contains(&origin.local.as_usize());
                (
                    !param,
                    !param && !matches!(origin.kind, VmOriginKind::Adt(_)),
                    origin.local,
                )
            })
    }

    /// The parameter whose allocation `value` points into, directly or through
    /// views split from it (`split_at`, `from_raw_parts` keep a `parent` edge).
    /// A view of a local re-borrow such as `rest` lives no longer than it.
    pub(crate) fn source_param(&self, value: &VmValue<'tcx>) -> Option<Local> {
        let alloc_id = value.provenance_alloc_id()?;
        (1..=self.frame_body().arg_count)
            .map(Local::from_usize)
            .find(|&local| {
                self.local_value(local)
                    .and_then(VmValue::provenance_alloc_id)
                    .is_some_and(|param| self.alloc_derives_from(alloc_id, param))
            })
    }

    /// Classify a local by its type.
    fn classify_local(&self, local: Local) -> VmOriginKind {
        let ty = self.frame_body().local_decls[local].ty;
        match ty.kind() {
            rustc_middle::ty::TyKind::Ref(_, _, rustc_middle::ty::Mutability::Mut) => {
                VmOriginKind::MutRef
            }
            rustc_middle::ty::TyKind::Ref(_, _, rustc_middle::ty::Mutability::Not) => {
                VmOriginKind::SharedRef
            }
            rustc_middle::ty::TyKind::RawPtr(..) => VmOriginKind::RawPtr,
            rustc_middle::ty::TyKind::Adt(adt_def, _) => VmOriginKind::Adt(adt_def.did()),
            _ => VmOriginKind::Unknown,
        }
    }
}
