//! Identify immutable scalar values captured as a range's runtime upper bound.

use rustc_middle::{
    mir::{
        BasicBlock, Body, Local, Location, Operand, Rvalue, StatementKind, TerminatorKind,
        visit::{PlaceContext, Visitor},
    },
    ty::Ty,
};

use crate::compat::{FxHashSet, MirTerminatorExt as _};

/// Follow the copies into the range constructor. Each local is initialized
/// once before its use and cannot change after the loop head is reached.
/// Model the resulting snapshot as one arbitrary typed value.
pub(super) fn runtime_bound_locals<'tcx>(
    body: &Body<'tcx>,
    ty: Ty<'tcx>,
    bound: &Operand<'tcx>,
    capture: Location,
    header: BasicBlock,
) -> Option<Vec<Local>> {
    let mut reachable = FxHashSet::default();
    let mut pending = vec![header];
    while let Some(block) = pending.pop() {
        if reachable.insert(block) {
            pending.extend(body.basic_blocks[block].rapx_terminator().successors());
        }
    }

    let mut local = bound.place()?.as_local()?;
    let mut use_at = capture;
    let mut locals = Vec::new();
    let dominators = body.basic_blocks.dominators();
    loop {
        if body.local_decls[local].ty != ty || locals.contains(&local) {
            return None;
        }
        locals.push(local);
        let mut origin = BoundOrigin {
            local,
            definition: None,
            unsupported: false,
        };
        origin.visit_body(body);
        if origin.unsupported {
            return None;
        }
        if (1..=body.arg_count).contains(&local.as_usize()) {
            return origin.definition.is_none().then_some(locals);
        }
        let definition = origin.definition?;
        if reachable.contains(&definition.block)
            || !dominators.dominates(definition.block, use_at.block)
            || (definition.block == use_at.block
                && definition.statement_index >= use_at.statement_index)
        {
            return None;
        }
        let block = &body.basic_blocks[definition.block];
        match block.statements.get(definition.statement_index) {
            Some(statement) => {
                let StatementKind::Assign(assign) = &statement.kind else {
                    return None;
                };
                let Rvalue::Use(source, ..) = &assign.1 else {
                    return Some(locals);
                };
                let Some(source) = source.place().and_then(|place| place.as_local()) else {
                    return Some(locals);
                };
                local = source;
                use_at = definition;
            }
            None => {
                let TerminatorKind::Call {
                    target: Some(return_block),
                    ..
                } = block.rapx_terminator().kind
                else {
                    return None;
                };
                // The destination is initialized on the normal call edge.
                return dominators
                    .dominates(return_block, use_at.block)
                    .then_some(locals);
            }
        }
    }
}

struct BoundOrigin {
    local: Local,
    definition: Option<Location>,
    unsupported: bool,
}

impl<'tcx> Visitor<'tcx> for BoundOrigin {
    fn visit_local(&mut self, local: Local, context: PlaceContext, location: Location) {
        if local != self.local {
            return;
        }
        if context.may_observe_address() {
            self.unsupported = true;
        } else if context.is_mutating_use() {
            self.unsupported |=
                !context.is_place_assignment() || self.definition.replace(location).is_some();
        }
    }

    fn visit_var_debug_info(&mut self, _: &rustc_middle::mir::VarDebugInfo<'tcx>) {}
}
