use crate::{
    compat::MirTerminatorExt as _,
    def_ids::other_api,
    util::resolve,
    vm::{
        VmExecutor,
        outcome::ExecutionStatus,
        state::{ValueSource, VmValue},
    },
};
use rustc_hir::def_id::DefId;
use rustc_middle::{
    mir::{Location, Operand, TerminatorKind},
    ty::{TyCtxt, TyKind},
};
use rustc_span::Span;
use z3::ast::Int;

pub(super) struct Candidate<'tcx> {
    pub callee: DefId,
    pub location: Location,
    pub input: Operand<'tcx>,
    pub span: Span,
}

pub(super) fn collect<'tcx>(tcx: TyCtxt<'tcx>, caller: DefId) -> Vec<Candidate<'tcx>> {
    let body = tcx.optimized_mir(caller);
    let mut candidates = Vec::new();
    for (block, data) in body.basic_blocks.iter_enumerated() {
        let term = data.rapx_terminator();
        let TerminatorKind::Call { func, args, .. } = &term.kind else {
            continue;
        };
        let Some(callee) = resolve::resolve_callee_def_id(tcx, caller, func) else {
            continue;
        };
        if (other_api::is_str_from_utf8(tcx, callee)
            || other_api::is_string_from_utf8(tcx, callee)
            || other_api::is_string_from_utf8_lossy(tcx, callee))
            && let Some(arg) = args.first()
        {
            candidates.push(Candidate {
                callee,
                location: body.terminator_loc(block),
                input: arg.node.clone(),
                span: term.source_info.span,
            });
        }
    }
    candidates
}

/// The input range before the call moves or borrows it.
pub(super) struct ByteInput<'z3, 'tcx> {
    pub data: VmValue<'z3, 'tcx>,
    pub len: Int<'z3>,
}

impl<'tcx> Candidate<'tcx> {
    pub(super) fn byte_input<'z3>(
        &self,
        state: &VmExecutor<'z3, 'tcx>,
    ) -> Option<ByteInput<'z3, 'tcx>> {
        if state.execution_status() != ExecutionStatus::Complete {
            return None;
        }
        let value = state.value_of_operand(&self.input);
        let ty = value.ty;
        match ty.kind() {
            TyKind::Ref(_, inner, _) if matches!(inner.kind(), TyKind::Slice(elem) if *elem == state.tcx.types.u8) =>
            {
                let ValueSource::SliceLen(len) = &value.source else {
                    return None;
                };
                Some(ByteInput {
                    len: len.clone(),
                    data: value,
                })
            }
            TyKind::Adt(def, _) if other_api::is_global_byte_vec(state.tcx, ty) => {
                let local = self.input.place()?.as_local()?;
                let data = state.field_value(local, &state.container_ptr_field(ty)?)?;
                // Use the logical length, never the allocation capacity.
                let fields = &def.non_enum_variant().fields;
                let index = fields.iter().position(|f| f.name.as_str() == "len")?;
                let len = state.field_value(local, &[index])?;
                (len.ty == state.tcx.types.usize).then(|| ByteInput {
                    data: data.clone(),
                    len: len.z3_term.clone(),
                })
            }
            _ => None,
        }
    }
}
