//! Postcondition of the standard-library array mapping method.

use rustc_hir::def_id::DefId;
use rustc_middle::{
    mir::{Body, Local, Operand, Place, TerminatorKind},
    ty::{EarlyBinder, Instance, Ty, TyCtxt, TyKind},
};
use z3::ast::Int;

use super::{
    InstantiatedBody,
    state::{ARRAY_INDEX_MAX, VmExecutor, VmValue},
};
#[cfg(not(rapx_ty_kind_ref))]
use crate::compat::TyKindRef as _;
use crate::compat::{MirTerminatorExt as _, Spanned};

/// Replay a pure scalar callback once per distinct materialized array slot.
/// Path composition keeps the call intact only when the VM can use this model.
pub(crate) struct ArrayMapSummary<'tcx> {
    closure: DefId,
    typing_owner: DefId,
    body: Body<'tcx>,
    receiver: Option<Local>,
    source: Option<Local>,
    length: Option<u64>,
}

impl<'tcx> ArrayMapSummary<'tcx> {
    pub(crate) fn new(
        tcx: TyCtxt<'tcx>,
        callee: DefId,
        typing_owner: DefId,
        caller: &Body<'tcx>,
        args: &[Spanned<Operand<'tcx>>],
        dest: Local,
    ) -> Option<Self> {
        if !crate::def_ids::other_api::is_array_map(tcx, callee) {
            return None;
        }
        let [array, callback] = args else { return None };
        let TyKind::Array(input, len) = array.node.ty(caller, tcx).kind_ref() else {
            return None;
        };
        let dest_ty = caller.local_decls[dest].ty;
        let TyKind::Array(output, output_len) = dest_ty.kind_ref() else {
            return None;
        };
        let length = len.try_to_target_usize(tcx);
        if len != output_len || !scalar(*output) {
            return None;
        }
        let source = if input.is_unit() {
            None
        } else {
            if !scalar(*input)
                || length.is_some_and(|n| n > crate::limit::MAX_EXPANDED_INDEX_PREFIX)
            {
                return None;
            }
            Some(array.node.place()?.as_local()?)
        };
        let TyKind::Closure(closure, args) = callback.node.ty(caller, tcx).kind_ref() else {
            return None;
        };
        let captures = args.as_closure().upvar_tys();
        if !captures.iter().all(read_only_scalar) || !tcx.is_mir_available(*closure) {
            return None;
        }
        let receiver = if captures.is_empty() {
            None
        } else {
            Some(callback.node.place()?.as_local()?)
        };

        if crate::util::resolve::has_unresolved_const_args(tcx, typing_owner, *args) {
            return None;
        }
        let instance = Instance::new_raw(*closure, *args);
        let body = instance
            .try_instantiate_mir_and_normalize_erasing_regions(
                tcx,
                crate::compat::typing_env_post_analysis(tcx, typing_owner),
                EarlyBinder::bind(tcx, tcx.optimized_mir(*closure).clone()),
            )
            .ok()?;
        let readable = |op: &Operand<'tcx>| {
            let ty = op.ty(&body, tcx);
            ty.is_unit() || read_only_scalar(ty)
        };
        if body.arg_count != 2
            || !matches!(
                body.local_decls[Local::from_usize(1)].ty.kind_ref(),
                TyKind::Ref(..)
            )
            || body.local_decls[Local::from_usize(2)].ty != *input
            || body.return_ty() != *output
            || !body
                .local_decls
                .iter()
                .enumerate()
                .all(|(i, decl)| i == 1 || decl.ty.is_unit() || read_only_scalar(decl.ty))
            || rustc_data_structures::graph::is_cyclic(&body.basic_blocks)
            || !body.basic_blocks.iter().all(|block| {
                block.statements.iter().all(|stmt| {
                    crate::analysis::dataflow::mir_effects::pure_scalar_statement(
                        stmt, false, readable,
                    )
                }) && match &block.rapx_terminator().kind {
                    TerminatorKind::Return | TerminatorKind::Goto { .. } => true,
                    TerminatorKind::SwitchInt { discr, .. } => readable(discr),
                    _ => false,
                }
            })
        {
            return None;
        }

        Some(Self {
            closure: *closure,
            typing_owner,
            body,
            receiver,
            source,
            length,
        })
    }

    pub(crate) fn apply(self, vm: &mut VmExecutor<'tcx>, dest: Local) -> Option<()> {
        let inputs = self.inputs(vm)?;
        let Self {
            closure,
            typing_owner,
            body,
            receiver,
            ..
        } = self;
        let dest_ty = vm.frame_body().local_decls[dest].ty;
        let mut state = vm.clone();
        let receiver_ty = body.local_decls[Local::from_usize(1)].ty;
        let receiver = if let Some(local) = receiver {
            let mut receiver = state.address_of_place(&Place::from(local))?;
            receiver.ty = receiver_ty;
            Some(receiver)
        } else {
            None
        };
        let body = vm.tcx.arena.alloc(body);
        state.enter_frame(closure, Some(InstantiatedBody { body, typing_owner }));
        if let Some(receiver) = receiver {
            state.set_local(Local::from_usize(1), receiver);
        }
        let mut outputs = Vec::with_capacity(inputs.len());
        for (index, input) in inputs {
            let mut call = state.clone();
            call.set_local(Local::from_usize(2), input);
            let term = vm.scalar_returns(call, false)?;
            let mut element = VmValue::new(term, body.return_ty());
            element.facts.init = true;
            outputs.push((index, element));
        }
        // Publish only after every callback path has been accounted for.
        vm.ensure_local_allocation(dest);
        let id = vm.local_alloc_id(dest)?;
        let content = vm.content_mut(id);
        content.forget_values();
        content.indexed_elements_modified = false;
        content.facts.init = true;
        vm.set_local(
            dest,
            VmValue::new(Int::fresh_const("mapped_array"), dest_ty),
        );
        for (index, element) in outputs {
            if index != ARRAY_INDEX_MAX && element.ty == vm.tcx.types.u8 {
                vm.record_byte_value(id, index, element.z3_term.clone());
            }
            vm.set_field_value(dest, vec![index], element);
        }
        Some(())
    }

    fn inputs(&self, vm: &VmExecutor<'tcx>) -> Option<Vec<(usize, VmValue<'tcx>)>> {
        if self.length == Some(0) {
            return Some(Vec::new());
        }
        let Some(local) = self.source else {
            return Some(vec![(
                ARRAY_INDEX_MAX,
                VmValue::new(vm.int(0), vm.tcx.types.unit),
            )]);
        };
        let id = vm.local_alloc_id(local)?;
        let ty = self.body.local_decls[Local::from_usize(2)].ty;
        let paths = vm.field_paths(local);
        // A repeat initializer stops describing every element after an indexed write.
        if !vm.content(id).indexed_elements_modified
            && paths.len() == 1
            && paths[0] == [ARRAY_INDEX_MAX]
        {
            return Some(vec![(
                ARRAY_INDEX_MAX,
                vm.field_value(local, &[ARRAY_INDEX_MAX])?.clone(),
            )]);
        }
        // Symbolic array parameters may only have a materialized prefix.
        // Never use one of these slots as a default for the rest of the array.
        let indices = if let Some(len) = self.length {
            (0..len).collect::<Vec<_>>()
        } else {
            paths
                .iter()
                .filter_map(|path| match path.as_slice() {
                    [index] if *index != ARRAY_INDEX_MAX => Some(*index as u64),
                    _ => None,
                })
                .collect()
        };
        if indices.is_empty() || indices.len() as u64 > crate::limit::MAX_EXPANDED_INDEX_PREFIX {
            return None;
        }
        indices
            .into_iter()
            .map(|i| {
                let value = vm.stored_indexed_value(id, &vm.int(i), ty)?;
                Some((i as usize, value))
            })
            .collect()
    }
}

fn scalar(ty: Ty<'_>) -> bool {
    matches!(
        ty.kind_ref(),
        TyKind::Int(_) | TyKind::Uint(_) | TyKind::Bool | TyKind::Char
    )
}

fn read_only_scalar(ty: Ty<'_>) -> bool {
    scalar(ty) || matches!(ty.kind_ref(), TyKind::Ref(_, inner, m) if !m.is_mut() && scalar(*inner))
}
