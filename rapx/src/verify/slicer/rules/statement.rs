//! Backward relevance rules for MIR statements.

use rustc_hir::def_id::DefId;
use rustc_middle::mir::{BasicBlock, Body, Operand, Place, ProjectionElem, Rvalue};

use crate::analysis::dataflow::types::DataflowGraph;
use crate::util::def_use::{PlaceKey, RelevantPlaces, operand_uses};
use crate::util::mir_utils;

use super::super::BackwardSlicer;
use super::super::RelevantItem;

impl<'tcx> BackwardSlicer<'tcx> {
    #[allow(clippy::too_many_arguments)]
    pub(super) fn visit_assign_statement(
        &self,
        def_id: DefId,
        block: BasicBlock,
        stmt_index: usize,
        place: &Place<'tcx>,
        rvalue: &'tcx Rvalue<'tcx>,
        body: &'tcx Body<'tcx>,
        flow: &DataflowGraph,
        relevant: &mut RelevantPlaces,
        items: &mut Vec<RelevantItem<'tcx>>,
    ) {
        let mut defs = RelevantPlaces::new();
        defs.insert_mir_place(place);
        if place.projection.is_empty() {
            relevant
                .enum_payload_writes
                .retain(|(owner, key, _)| *owner != def_id || key.local() != Some(place.local));
        }
        // A tag commits every field of this variant, even when the
        // checkpoint reads just one. An indirect write may use another alias.
        if let Some(projection) = mir_utils::field_projection(place)
            && let Some(&(depth, variant)) = projection.variants.last()
            && depth + 1 == projection.fields.len()
            && (projection.indirect || {
                let mut parent = PlaceKey::from_mir_place(place);
                parent.fields.truncate(depth);
                relevant
                    .enum_payload_writes
                    .contains(&(def_id, parent, variant.as_usize()))
            })
        {
            let uses = collect_assignment_uses(rvalue, block, stmt_index, flow, &defs);
            items.push(RelevantItem::Statement {
                global_block: None,
                def_id,
                block,
                stmt_index,
            });
            relevant.extend(uses);
            return;
        }
        // Keep the definition of a `needs_drop` local (an owner's construction
        // chain) so `Owning` can trace its field provenance.
        if super::may_need_drop(self.tcx, def_id, body.local_decls[place.local].ty) {
            let uses = collect_assignment_uses(rvalue, block, stmt_index, flow, &defs);
            items.push(RelevantItem::Statement {
                global_block: None,
                def_id,
                block,
                stmt_index,
            });
            relevant.remove_all(&defs);
            relevant.extend(uses);
            return;
        }

        // A provenance-carrying assignment — a pointer cast (`*const T as
        // *const U`, a reference→pointer cast) or a reborrow through a
        // reference/pointer (`&mut (*_1)`) — carries the source's
        // provenance/align_n even when its destination is not *value*-relevant
        // to the property. Keep it and follow its source so the forward VM
        // propagates the provenance.
        let is_provenance_carrier = {
            let dest_is_ptr = matches!(
                body.local_decls[place.local].ty.kind(),
                rustc_middle::ty::TyKind::RawPtr(..) | rustc_middle::ty::TyKind::Ref(..)
            );
            match rvalue {
                Rvalue::Cast(..) => dest_is_ptr,
                Rvalue::Ref(_, _, src_place) | Rvalue::RawPtr(_, src_place) => src_place
                    .projection
                    .iter()
                    .any(|p| matches!(p.kind(), ProjectionElem::Deref)),
                Rvalue::Use(operand, ..) => {
                    let is_projected = match operand {
                        Operand::Copy(p) | Operand::Move(p) => p
                            .projection
                            .iter()
                            .any(|e| matches!(e.kind(), ProjectionElem::Deref)),
                        _ => false,
                    };
                    dest_is_ptr || is_projected
                }
                Rvalue::CopyForDeref(p) => dest_is_ptr || !p.projection.is_empty(),
                _ => false,
            }
        };

        // A write into a `[u8; N]`/`[u8]` buffer (e.g. `box [a, b, 0]`'s element
        // store `((*_8).1).0 = [a, b, 0]`) must be kept even when it is not
        // *value*-relevant to the property: the forward VM records these stores
        // as per-byte values, and `ValidCString`/`ValidString` reason over them.
        // The backward def-use graph is place-level (it cannot follow the
        // `Box`/`Vec` → buffer indirection), so this structural keep is what
        // preserves the byte-level dataflow.
        let is_byte_write = mir_utils::is_u8_array_or_slice(place.ty(body, self.tcx).ty);

        let is_pointee_write = place
            .projection
            .first()
            .is_some_and(|p| matches!(p.kind(), ProjectionElem::Deref));

        // A pointer captured before a projected store can observe the new bytes.
        let indexed_write = place.projection.iter().any(|p| {
            matches!(
                p.kind(),
                ProjectionElem::Index(_) | ProjectionElem::ConstantIndex { .. }
            )
        });
        if defs.intersects(relevant)
            || is_provenance_carrier
            || is_byte_write
            || is_pointee_write
            || (!place.projection.is_empty() && flow.node(place.local).address_taken)
        {
            let mut uses = collect_assignment_uses(rvalue, block, stmt_index, flow, &defs);
            for projection in place.projection.iter() {
                if let ProjectionElem::Index(index) = projection {
                    uses.insert_local(index);
                }
            }
            if is_pointee_write || indexed_write {
                uses.insert_local(place.local);
            }
            items.push(RelevantItem::Statement {
                global_block: None,
                def_id,
                block,
                stmt_index,
            });
            // Save places already in the relevance set before removing
            // the current definition.  When the uses of this statement
            // would re-add a place whose definition was already found earlier
            // in the walk, skip it unless the assignment reads its own target.
            let already_seen: crate::compat::FxHashSet<crate::util::def_use::PlaceKey> =
                relevant.places.clone();
            if !indexed_write {
                relevant.remove_all(&defs);
            }
            uses.places.retain(|p| {
                !already_seen.contains(p) || defs.places.iter().any(|def| p.overlaps(def))
            });
            relevant.extend(uses);
            return;
        }

        if statement_can_refine(rvalue) {
            let uses = collect_flow_uses(flow, block, stmt_index, &defs);
            if uses.intersects(relevant) {
                items.push(RelevantItem::Statement {
                    global_block: None,
                    def_id,
                    block,
                    stmt_index,
                });
            }
        }
    }
}

fn statement_can_refine(rvalue: &Rvalue<'_>) -> bool {
    matches!(
        rvalue,
        Rvalue::BinaryOp(..) | Rvalue::UnaryOp(..) | Rvalue::Cast(..)
    )
}

/// Collect all place-uses for an assignment from dataflow edges and operands.
fn collect_assignment_uses<'tcx>(
    rvalue: &'tcx Rvalue<'tcx>,
    block: BasicBlock,
    stmt_index: usize,
    flow: &DataflowGraph,
    defs: &RelevantPlaces,
) -> RelevantPlaces {
    let mut uses = collect_flow_uses(flow, block, stmt_index, defs);

    // Also collect uses directly from operands — the dataflow graph
    // creates synthetic nodes for field projections (e.g. _13.0),
    // so we need the direct operand uses to reach through.
    for operand in crate::util::def_use::rvalue_operands(rvalue) {
        uses.extend(operand_uses(operand));
    }
    // A reborrow (`_p = &(*_q)`, `_p = &raw (*_q)`) carries no operands, so
    // `rvalue_operands` misses its referent.  Only when the referent traces
    // back to a projection out of a call's returned tuple (a `split_at`
    // prefix/suffix slice) do we keep the referent's base local, so the
    // split — and its `mid` argument — stays in the backward slice and
    // feeds downstream `len(self)` obligations.  This stays narrow to avoid
    // inflating relevance for ordinary reborrows, which explodes loop path
    // enumeration.
    if let Rvalue::Ref(_, _, place) | Rvalue::RawPtr(_, place) = rvalue {
        uses.insert_local(place.local);
        for projection in place.projection.iter() {
            if let ProjectionElem::Index(index) = projection {
                uses.insert_local(index);
            }
        }
    }
    if let Rvalue::Discriminant(place) = rvalue {
        // The tag depends on the source place even though this rvalue has no Operand.
        uses.insert_local(place.local);
    }

    uses
}

/// Collect the source locals of the dataflow edges entering
/// `(block, stmt_index)` from the def locals of `defs`.
fn collect_flow_uses(
    flow: &DataflowGraph,
    block: BasicBlock,
    stmt_index: usize,
    defs: &RelevantPlaces,
) -> RelevantPlaces {
    let mut uses = RelevantPlaces::new();
    for &local in &defs.locals {
        for &edge_idx in &flow.node(local).in_edges {
            let edge = &flow.edges[edge_idx];
            if edge.block == block.as_usize() && edge.stmt_index == stmt_index {
                uses.insert_local(edge.src);
            }
        }
    }
    uses
}
