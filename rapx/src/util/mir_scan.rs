use rustc_hir::def_id::DefId;
use rustc_middle::{
    mir::{
        Body, Const, ConstOperand, Local, Operand, Place, ProjectionElem, Rvalue, StatementKind,
        interpret::{GlobalAlloc, Scalar},
    },
    ty::{TyCtxt, TyKind, TypingEnv},
};
use std::collections::HashMap;

/// Helper checking if a [`Place`] involves raw pointer dereference.
pub(crate) fn place_has_raw_deref<'tcx>(body: &Body<'tcx>, place: &Place<'tcx>) -> bool {
    let local = place.local;
    for proj in place.projection.iter() {
        if let ProjectionElem::Deref = proj.kind() {
            let ty = body.local_decls[local].ty;
            if let TyKind::RawPtr(_, _) = ty.kind() {
                return true;
            }
        }
    }
    false
}

/// Resolve a constant pointer into a static and its byte offset.
pub(crate) fn static_pointer<'tcx>(
    tcx: TyCtxt<'tcx>,
    constant: &ConstOperand<'tcx>,
) -> Option<(DefId, u64)> {
    if !matches!(constant.ty().kind(), TyKind::RawPtr(..) | TyKind::Ref(..)) {
        return None;
    }
    let scalar = match constant.const_ {
        Const::Unevaluated(..) => constant
            .const_
            .eval(tcx, TypingEnv::fully_monomorphized(), constant.span)
            .ok()?
            .try_to_scalar()?,
        _ => constant.const_.try_to_scalar()?,
    };
    let Scalar::Ptr(pointer, _) = scalar else {
        return None;
    };
    let (provenance, offset) = pointer.into_raw_parts();
    let GlobalAlloc::Static(def_id) = tcx.global_alloc(provenance.alloc_id()) else {
        return None;
    };
    (!tcx.is_thread_local_static(def_id)).then_some((def_id, offset.bytes()))
}

/// Collects pairs of global static variables and their corresponding local variables
/// within a function's MIR that are assigned from statics.
pub fn collect_global_local_pairs(tcx: TyCtxt<'_>, def_id: DefId) -> HashMap<DefId, Vec<Local>> {
    let mut globals: HashMap<DefId, Vec<Local>> = HashMap::new();

    if !tcx.is_mir_available(def_id) {
        return globals;
    }

    let body = tcx.optimized_mir(def_id);

    for bb in body.basic_blocks.iter() {
        for stmt in &bb.statements {
            if let StatementKind::Assign(assign) = &stmt.kind {
                let (lhs, rhs) = &**assign;
                if let Rvalue::Use(Operand::Constant(c), ..) = rhs
                    && let Some(static_def_id) = c.check_static_ptr(tcx)
                {
                    globals.entry(static_def_id).or_default().push(lhs.local);
                }
            }
        }
    }

    globals
}
