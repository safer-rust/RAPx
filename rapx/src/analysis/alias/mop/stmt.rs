use super::{AliasGraph, FnAliasMap, summary};
use crate::analysis::points_to::{
    SlotId,
    slot::{AbstractLoc, Slot, ValueKind},
};
use crate::compat::MirTerminatorExt as _;
#[cfg(not(rapx_ty_kind_ref))]
use crate::compat::TyKindRef as _;
use crate::def_ids::lang_api::{is_call_mut, is_clone};
use crate::util::mir_utils::needs_alias_tracking;
use rustc_hir::def_id::DefId;
use rustc_middle::mir::{
    AggregateKind, BasicBlock, Operand, Place, ProjectionElem, Rvalue, StatementKind,
    TerminatorKind,
};
use rustc_middle::ty;
use std::collections::HashSet;

impl<'tcx> AliasGraph<'tcx> {
    pub(super) fn alias_bb(
        &mut self,
        bb_index: usize,
        summaries: &mut FnAliasMap,
        active: &mut HashSet<DefId>,
    ) {
        let body = self.tcx().optimized_mir(self.def_id());
        let block = &body.basic_blocks[BasicBlock::from(bb_index)];
        for stmt in &block.statements {
            if let StatementKind::Assign(assign) = &stmt.kind {
                let (place, rvalue) = &**assign;
                self.process_assignment(place, rvalue);
            }
        }
        self.alias_bbcall(&block.rapx_terminator().kind, summaries, active);
    }

    fn process_assignment(&mut self, place: &Place<'tcx>, rvalue: &Rvalue<'tcx>) {
        let Some(dest) = self.tracked_slot(place) else {
            return;
        };
        match rvalue {
            Rvalue::Use(Operand::Copy(src) | Operand::Move(src), ..)
            | Rvalue::Cast(_, Operand::Copy(src) | Operand::Move(src), _)
            | Rvalue::Discriminant(src) => {
                if let Some(source) = self.tracked_slot(src) {
                    self.pts_graph.assign_value(dest, source);
                }
            }
            Rvalue::Ref(_, _, src) | Rvalue::RawPtr(_, src) | Rvalue::CopyForDeref(src) => {
                let slot = Slot::from_mir_place(src);
                let source = self.pts_graph.get_slot_idx(&slot);
                self.pts_graph.assign_pointee(dest, AbstractLoc::Slot(slot));
                if let Some(source) = source {
                    self.pts_graph.merge_equivalence(dest, source);
                }
            }
            Rvalue::Aggregate(aggregate, operands) => {
                let by_field = matches!(
                    aggregate.as_ref(),
                    AggregateKind::Tuple | AggregateKind::Adt(..)
                );
                for (field, operand) in operands.iter_enumerated() {
                    let (Operand::Copy(src) | Operand::Move(src)) = operand else {
                        continue;
                    };
                    let Some(source) = self.tracked_slot(src) else {
                        continue;
                    };
                    let target = if by_field {
                        let slot = self.pts_graph.slots()[dest].project(field.as_usize());
                        let Some(field) = self.pts_graph.ensure_slot(slot, false) else {
                            continue;
                        };
                        field
                    } else {
                        dest
                    };
                    self.pts_graph.assign_value(target, source);
                }
            }
            _ => {}
        }
    }

    fn tracked_slot(&mut self, place: &Place<'tcx>) -> Option<SlotId> {
        let tcx = self.tcx();
        let body = tcx.optimized_mir(self.def_id());
        let ty = place.ty(&body.local_decls, tcx).ty;
        let idx = self.pts_graph.ensure_slot(
            Slot::from_mir_place_with_deref(place),
            needs_alias_tracking(tcx, ty),
        )?;
        if !self.pts_graph.is_tracked(idx) {
            return None;
        }
        self.register_fields(place);
        Some(idx)
    }

    /// Field paths used for address-taking and calls omit dereference markers.
    fn register_fields(&mut self, place: &Place<'tcx>) {
        let tcx = self.tcx();
        let mut slot = Slot::new(place.local.as_usize());
        for projection in place.projection {
            if let ProjectionElem::Field(field, ty) = projection {
                slot.fields.push(field.as_usize());
                if let Some(idx) = self
                    .pts_graph
                    .ensure_slot(slot.clone(), needs_alias_tracking(tcx, ty))
                {
                    self.pts_graph.set_slot_kind(idx, ValueKind::of(ty));
                }
            }
        }
    }

    fn alias_bbcall(
        &mut self,
        term: &TerminatorKind<'tcx>,
        summaries: &mut FnAliasMap,
        active: &mut HashSet<DefId>,
    ) {
        let tcx = self.tcx();
        let TerminatorKind::Call {
            func,
            args,
            destination,
            ..
        } = term
        else {
            return;
        };
        let target = match func {
            Operand::Constant(c) if let ty::FnDef(id, _) = c.ty().kind_ref() => Some(*id),
            _ => None,
        };
        if let Some(id) = target {
            super::traversal::ensure_fn_aliases_cached(tcx, id, summaries, active);
        }
        let Some(ret) = self
            .pts_graph
            .ensure_slot(Slot::new(destination.local.as_usize()), false)
        else {
            return;
        };
        self.register_fields(destination);
        let projected = Slot::from_mir_place(destination);
        let is_return = projected.local == 0 && projected.fields.is_empty();
        let mut slots = vec![Some(ret)];
        for arg in args {
            match &arg.node {
                Operand::Copy(p) | Operand::Move(p) => {
                    let idx = self
                        .pts_graph
                        .ensure_slot(Slot::new(p.local.as_usize()), false);
                    self.register_fields(p);
                    slots.push(idx);
                }
                Operand::Constant(_) | Operand::RuntimeChecks(_) => slots.push(None),
            }
        }
        let tracked = slots
            .iter()
            .flatten()
            .filter(|&&id| self.pts_graph.is_tracked(id))
            .count();
        if tracked <= 1 {
            if !is_return && self.pts_graph.is_tracked(ret) {
                self.pts_graph.reset_partition(ret);
            }
            return;
        }
        match target {
            Some(id) if is_call_mut(tcx, id) || is_clone(tcx, id) => {}
            Some(id) if tcx.is_mir_available(id) => {
                if let Some(summary) = summaries.get(&id) {
                    summary::apply_callee_summary(&mut self.pts_graph, summary, &slots);
                }
            }
            _ if !is_return => {
                let result = if target.is_some() {
                    self.pts_graph.get_slot_idx(&projected)
                } else {
                    Some(ret)
                };
                if result.is_some_and(|idx| self.pts_graph.slot_is_ptr(idx)) {
                    self.pts_graph.conservative_call_merge(&slots);
                }
            }
            _ => {}
        }
    }
}
