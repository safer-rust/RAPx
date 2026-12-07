//! MIR read and write facts for locals and ADT fields.

use crate::compat::{FxHashMap, FxHashSet};
use rustc_hir::def_id::DefId;
use rustc_middle::{
    mir::{
        Body, BorrowKind, Local, Location, Place, ProjectionElem, Rvalue, StatementKind,
        visit::{MutatingUseContext, NonMutatingUseContext, PlaceContext, Visitor},
    },
    ty::{TyCtxt, TyKind},
};

#[derive(Clone, Copy, Default)]
pub(crate) struct Access {
    pub(crate) read: bool,
    pub(crate) written: bool,
}

impl Access {
    fn record(&mut self, context: PlaceContext) {
        match context {
            PlaceContext::NonUse(_)
            | PlaceContext::NonMutatingUse(
                NonMutatingUseContext::Projection
                | NonMutatingUseContext::PlaceMention
                | NonMutatingUseContext::FakeBorrow,
            ) => {}
            PlaceContext::MutatingUse(
                MutatingUseContext::Store
                | MutatingUseContext::SetDiscriminant
                | MutatingUseContext::AsmOutput
                | MutatingUseContext::Call
                | MutatingUseContext::Yield
                | MutatingUseContext::Projection,
            ) => self.written = true,
            _ => self.read = true,
        }
    }

    pub(crate) fn merge(&mut self, other: Self) {
        self.read |= other.read;
        self.written |= other.written;
    }
}

/// Accesses observed in one MIR body. Field keys are ADT definition IDs.
pub(crate) struct AccessSummary {
    pub(crate) locals: Vec<Access>,
    pub(crate) fields: FxHashMap<DefId, Vec<Access>>,
}

struct AccessVisitor<'a, 'tcx> {
    tcx: TyCtxt<'tcx>,
    body: &'a Body<'tcx>,
    summary: AccessSummary,
    mutable_borrows: FxHashMap<Local, Vec<Place<'tcx>>>,
    borrow_locations: FxHashSet<Location>,
}

impl<'tcx> AccessVisitor<'_, 'tcx> {
    fn record_fields(&mut self, did: DefId, context: PlaceContext, field: Option<usize>) {
        let adt = self.tcx.adt_def(did);
        if adt.is_enum() || adt.is_union() {
            return;
        }
        let fields = self
            .summary
            .fields
            .entry(did)
            .or_insert_with(|| vec![Access::default(); adt.non_enum_variant().fields.len()]);
        if let Some(field) = field {
            if let Some(access) = fields.get_mut(field) {
                access.record(context);
            }
        } else {
            for access in fields {
                access.record(context);
            }
        }
    }

    fn record_place(&mut self, place: &Place<'tcx>, context: PlaceContext) {
        let local = place.local.as_usize();
        let local_context = if matches!(place.projection.first(), Some(ProjectionElem::Deref)) {
            PlaceContext::NonMutatingUse(NonMutatingUseContext::Inspect)
        } else {
            context
        };
        self.summary.locals[local].record(local_context);

        for (index, projection) in place.projection.iter().enumerate() {
            let ProjectionElem::Field(field, _) = projection else {
                continue;
            };
            let parent =
                Place::ty_from(place.local, &place.projection[..index], self.body, self.tcx).ty;
            if let TyKind::Adt(adt, _) = parent.kind() {
                let field_context = if place.projection[index + 1..]
                    .iter()
                    .any(|p| matches!(p, ProjectionElem::Deref))
                {
                    PlaceContext::NonMutatingUse(NonMutatingUseContext::Inspect)
                } else {
                    context
                };
                self.record_fields(adt.did(), field_context, Some(field.as_usize()));
            }
        }
        if place.projection.is_empty()
            && let TyKind::Adt(adt, _) = self.body.local_decls[place.local].ty.kind()
        {
            self.record_fields(adt.did(), context, None);
        }
    }
}

impl<'tcx> Visitor<'tcx> for AccessVisitor<'_, 'tcx> {
    fn visit_place(&mut self, place: &Place<'tcx>, context: PlaceContext, location: Location) {
        // Creating a tracked `&mut` does not read the borrowed value.
        let tracked_borrow = matches!(
            context,
            PlaceContext::MutatingUse(MutatingUseContext::Borrow)
        ) && self.borrow_locations.contains(&location);
        if !tracked_borrow {
            self.record_place(place, context);
        }
        if let Some(targets) = self.mutable_borrows.get(&place.local).cloned() {
            if matches!(place.projection.first(), Some(ProjectionElem::Deref)) {
                let target_context = if place.projection.len() == 1 && !tracked_borrow {
                    context
                } else {
                    PlaceContext::NonMutatingUse(NonMutatingUseContext::Inspect)
                };
                for target in targets {
                    self.record_place(&target, target_context);
                }
            } else if matches!(
                context,
                PlaceContext::NonMutatingUse(
                    NonMutatingUseContext::Inspect
                        | NonMutatingUseContext::Copy
                        | NonMutatingUseContext::Move
                ) | PlaceContext::MutatingUse(MutatingUseContext::Drop)
            ) {
                // A reference passed elsewhere may be read through that alias.
                for target in targets {
                    self.record_place(
                        &target,
                        PlaceContext::NonMutatingUse(NonMutatingUseContext::Inspect),
                    );
                }
            }
        }
        self.super_place(place, context, location);
    }
}

pub(crate) fn collect<'tcx>(tcx: TyCtxt<'tcx>, body: &Body<'tcx>) -> AccessSummary {
    // Retain direct mutable borrows so dereferences can update their pointees.
    let mut mutable_borrows: FxHashMap<Local, Vec<Place<'tcx>>> = FxHashMap::default();
    let mut borrow_locations = FxHashSet::default();
    for (block, data) in body.basic_blocks.iter_enumerated() {
        for (statement_index, statement) in data.statements.iter().enumerate() {
            let StatementKind::Assign(assign) = &statement.kind else {
                continue;
            };
            let (destination, rvalue) = &**assign;
            if !destination.projection.is_empty() {
                continue;
            }
            if let Rvalue::Ref(_, BorrowKind::Mut { .. }, source) = rvalue {
                mutable_borrows
                    .entry(destination.local)
                    .or_default()
                    .push(*source);
                borrow_locations.insert(Location {
                    block,
                    statement_index,
                });
            }
        }
    }
    let mut visitor = AccessVisitor {
        tcx,
        body,
        summary: AccessSummary {
            locals: vec![Access::default(); body.local_decls.len()],
            fields: FxHashMap::default(),
        },
        mutable_borrows,
        borrow_locations,
    };
    visitor.visit_body(body);
    visitor.summary
}
