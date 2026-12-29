//! MIR binding stability and liveness across a function.
use rustc_middle::mir::{
    Body, Local, Location, Place, Statement, StatementKind,
    visit::{NonMutatingUseContext, PlaceContext, Visitor},
};

/// At an arbitrary iteration we can reuse the pointer values of these
/// parameters only if no MIR operation can change their bindings.
pub(crate) fn stable_buffer_bindings(body: &Body<'_>, buffers: &[Local]) -> bool {
    unchanged_bindings(body, buffers, false)
}

/// Exit proofs also require the original binding to remain live.
pub(crate) fn binding_is_live(body: &Body<'_>, local: Local) -> bool {
    unchanged_bindings(body, &[local], true)
}

fn unchanged_bindings(body: &Body<'_>, locals: &[Local], require_live: bool) -> bool {
    struct BindingUse<'a> {
        locals: &'a [Local],
        require_live: bool,
        invalidated: bool,
    }

    impl<'tcx> Visitor<'tcx> for BindingUse<'_> {
        fn visit_place(&mut self, place: &Place<'tcx>, context: PlaceContext, _: Location) {
            self.invalidated |= place
                .as_local()
                .is_some_and(|local| self.locals.contains(&local))
                && (context.is_mutating_use()
                    || context.may_observe_address()
                    || self.require_live
                        && matches!(
                            context,
                            PlaceContext::NonMutatingUse(NonMutatingUseContext::Move)
                        ));
        }

        fn visit_statement(&mut self, statement: &Statement<'tcx>, location: Location) {
            self.invalidated |= self.require_live
                && matches!(statement.kind, StatementKind::StorageDead(local) if self.locals.contains(&local));
            self.super_statement(statement, location);
        }
    }

    if locals.is_empty() {
        return true;
    }
    let mut uses = BindingUse {
        locals,
        require_live,
        invalidated: false,
    };
    for (block, data) in body.basic_blocks.iter_enumerated() {
        uses.visit_basic_block_data(block, data);
    }
    !uses.invalidated
}
