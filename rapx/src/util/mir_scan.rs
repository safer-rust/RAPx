use crate::compat::{FxHashSet, MirTerminatorExt as _};
use rustc_hir::def_id::DefId;
use rustc_middle::{
    mir::{
        AggregateKind, Body, Const, ConstOperand, Local, Location, Operand, Place, ProjectionElem,
        Rvalue, StatementKind, TerminatorKind,
        interpret::{GlobalAlloc, Scalar},
        visit::{MutatingUseContext, PlaceContext, Visitor},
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

/// Whether `root`, or a function that it can call in its own crate or in the
/// crate of `adt`, reads field `field` of the struct `adt` in memory. Reading or
/// returning the whole struct counts.
pub(crate) fn may_read_struct_field(
    tcx: TyCtxt<'_>,
    root: DefId,
    adt: DefId,
    field: usize,
) -> bool {
    struct FieldRead<'a, 'tcx> {
        tcx: TyCtxt<'tcx>,
        body: &'a Body<'tcx>,
        adt: DefId,
        field: usize,
        found: bool,
        closures: Vec<DefId>,
    }

    impl<'tcx> Visitor<'tcx> for FieldRead<'_, 'tcx> {
        fn visit_place(&mut self, place: &Place<'tcx>, context: PlaceContext, _: Location) {
            let stored = matches!(
                context,
                PlaceContext::MutatingUse(MutatingUseContext::Store)
            );
            let is_adt = |ty: rustc_middle::ty::Ty<'tcx>| matches!(ty.kind(), TyKind::Adt(def, _) if def.did() == self.adt);
            let last = place.projection.len();
            for (index, (base, element)) in place.iter_projections().enumerate() {
                let overwritten = stored && index + 1 == last;
                self.found |= !overwritten
                    && matches!(element.kind(), ProjectionElem::Field(field, _) if field.as_usize() == self.field)
                    && is_adt(base.ty(self.body, self.tcx).ty);
            }
            self.found |=
                !stored && place.is_indirect() && is_adt(place.ty(self.body, self.tcx).ty);
        }

        fn visit_rvalue(&mut self, rvalue: &Rvalue<'tcx>, location: Location) {
            if let Rvalue::Aggregate(kind, _) = rvalue
                && let AggregateKind::Closure(closure, _) = **kind
            {
                self.closures.push(closure);
            }
            self.super_rvalue(rvalue, location);
        }
    }

    let mut seen = FxHashSet::default();
    let mut work = vec![root];
    while let Some(id) = work.pop() {
        if !seen.insert(id)
            || (id.krate != root.krate && id.krate != adt.krate)
            || !tcx.is_mir_available(id)
        {
            continue;
        }
        let body = tcx.optimized_mir(id);
        let returns_struct = id == root
            && body.return_ty().walk().any(|arg| {
                matches!(arg.as_type().map(|ty| ty.kind()), Some(TyKind::Adt(def, _)) if def.did() == adt)
            });
        let mut read = FieldRead {
            tcx,
            body,
            adt,
            field,
            found: returns_struct,
            closures: Vec::new(),
        };
        read.visit_body(body);
        if read.found {
            return true;
        }
        work.extend(read.closures);
        work.extend(body.basic_blocks.iter().filter_map(|block| {
            let TerminatorKind::Call { func, .. } = &block.rapx_terminator().kind else {
                return None;
            };
            super::resolve::resolve_callee_def_id(tcx, id, func)
        }));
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
