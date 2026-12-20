//! Postcondition of the standard-library array mapping method.

use rustc_hir::def_id::DefId;
use rustc_middle::{
    mir::{BinOp, Body, Local, Operand, Place, Rvalue, START_BLOCK, StatementKind, TerminatorKind},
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

/// Unit inputs and a read-only callback yield the same scalar at every index.
/// Path composition keeps the call intact only when the VM can use this model.
pub(crate) struct ArrayMapSummary<'tcx> {
    closure: DefId,
    typing_owner: DefId,
    body: Body<'tcx>,
    receiver: Option<Local>,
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
        if !input.is_unit()
            || len != output_len
            || !scalar(*output)
            || len.try_to_target_usize(tcx).is_some()
        {
            return None;
        }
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
        let block = &body.basic_blocks[START_BLOCK];
        if body.basic_blocks.len() != 1
            || body.arg_count != 2
            || !matches!(block.rapx_terminator().kind, TerminatorKind::Return)
            || !matches!(
                body.local_decls[Local::from_usize(1)].ty.kind_ref(),
                TyKind::Ref(..)
            )
            || body.local_decls[Local::from_usize(0)].ty != *output
            || !body
                .local_decls
                .iter()
                .enumerate()
                .all(|(i, decl)| i == 1 || decl.ty.is_unit() || read_only_scalar(decl.ty))
            || !block.statements.iter().all(|stmt| match &stmt.kind {
                StatementKind::Assign(assign) => {
                    let (dest, value) = &**assign;
                    dest.as_local().is_some()
                        && matches!(
                            value,
                            Rvalue::Use(..)
                                | Rvalue::BinaryOp(BinOp::BitOr | BinOp::BitAnd | BinOp::BitXor, _)
                        )
                }
                StatementKind::StorageLive(_)
                | StatementKind::StorageDead(_)
                | StatementKind::Nop => true,
                _ => false,
            })
        {
            return None;
        }

        Some(Self {
            closure: *closure,
            typing_owner,
            body,
            receiver,
        })
    }

    pub(crate) fn apply(self, vm: &mut VmExecutor<'tcx>, dest: Local) -> Option<()> {
        let Self {
            closure,
            typing_owner,
            body,
            receiver,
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
        let caller = state.enter_frame(closure, Some(InstantiatedBody { body, typing_owner }));
        if let Some(receiver) = receiver {
            state.set_local(Local::from_usize(1), receiver);
        }
        state.set_local(
            Local::from_usize(2),
            VmValue::new(state.int(0), vm.tcx.types.unit),
        );
        for stmt in &body.basic_blocks[START_BLOCK].statements {
            crate::vm::mir_rules::exec_statement(&mut state, stmt);
        }
        if state.path_state.diagnostics.is_unsupported() {
            return None;
        }
        let element = state.local_value(Local::from_usize(0))?.clone();
        state.path_state.current_frame = caller;
        state.invalidate_indexed_array(dest);
        state.set_local(
            dest,
            VmValue::new(Int::fresh_const("mapped_array"), dest_ty),
        );
        state.set_field_value(dest, vec![ARRAY_INDEX_MAX], element);
        *vm = state;
        Some(())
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
