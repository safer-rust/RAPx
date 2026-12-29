//! Identify mutable slice arguments through unique MIR definitions.
//! A view and an indexed element have different effects. Keep their
//! provenance separate from the proof of bounds and aliasing.
use crate::compat::MirTerminatorExt as _;
use crate::{
    analysis::path::graph::PathGraph,
    compat::{FxHashMap, FxHashSet},
    def_ids::other_api,
};
use rustc_middle::{
    mir::{
        Body, BorrowKind, Local, Operand, ProjectionElem, Rvalue, StatementKind, TerminatorKind,
    },
    ty::{Mutability, TyKind},
};

use rustc_middle::mir::AggregateKind;

enum Origin {
    Tuple(Vec<Local>),
    Reborrow(Local),
    Index(Local),
    Half(Local),
    Split(Local),
}

#[derive(Default)]
pub(crate) struct SliceOrigins(FxHashMap<Local, Option<Origin>>);

pub(crate) fn is_mut_slice(body: &Body<'_>, local: Local) -> bool {
    matches!(body.local_decls[local].ty.kind(), TyKind::Ref(_, ty, Mutability::Mut) if matches!(ty.kind(), TyKind::Slice(_)))
}

impl SliceOrigins {
    /// Track only unique definitions. Taking the address of a binding can
    /// introduce an indirect definition, so exclude that binding as well.
    pub(crate) fn collect(graph: &PathGraph<'_>) -> Option<Self> {
        let mut definitions = FxHashMap::default();
        let mut define = |local, origin| {
            definitions
                .entry(local)
                .and_modify(|old| *old = None)
                .or_insert(origin);
        };
        for data in graph.cfg.body().basic_blocks.iter() {
            for stmt in &data.statements {
                let StatementKind::Assign(assign) = &stmt.kind else {
                    continue;
                };
                if let Rvalue::Ref(_, _, place) | Rvalue::RawPtr(_, place) = &assign.1
                    && !place.is_indirect()
                {
                    define(place.local, None);
                }
                let origin = match &assign.1 {
                    Rvalue::Aggregate(kind, fields) if matches!(&**kind, AggregateKind::Tuple) => {
                        fields
                            .iter()
                            .map(|op| op.place()?.as_local())
                            .collect::<Option<Vec<_>>>()
                            .map(Origin::Tuple)
                    }
                    Rvalue::Ref(_, BorrowKind::Mut { .. }, place) => match &place.projection[..] {
                        [ProjectionElem::Deref] => Some(Origin::Reborrow(place.local)),
                        [ProjectionElem::Deref, ProjectionElem::Index(_)] => {
                            Some(Origin::Index(place.local))
                        }
                        _ => None,
                    },
                    Rvalue::Use(Operand::Move(place), ..)
                        if place.as_local().is_some()
                            && graph.cfg.body().local_decls[place.local].ty.is_ref() =>
                    {
                        Some(Origin::Reborrow(place.local))
                    }
                    Rvalue::Use(Operand::Move(place), ..)
                        if matches!(&place.projection[..], [ProjectionElem::Field(..)]) =>
                    {
                        Some(Origin::Half(place.local))
                    }
                    _ => None,
                };
                if !assign.0.is_indirect() {
                    define(assign.0.local, assign.0.as_local().and(origin));
                }
            }
            match &data.rapx_terminator().kind {
                TerminatorKind::Call {
                    func,
                    args,
                    destination,
                    ..
                } if !destination.is_indirect() => {
                    let split = func
                        .const_fn_def()
                        .filter(|(id, _)| other_api::is_slice_split_at_mut(graph.tcx(), *id))
                        .and_then(|_| args.first()?.node.place()?.as_local())
                        .map(Origin::Split);
                    define(destination.local, destination.as_local().and(split));
                }
                TerminatorKind::InlineAsm { .. } | TerminatorKind::Yield { .. } => return None,
                _ => {}
            }
        }
        Some(Self(definitions))
    }

    pub(crate) fn tuple(&self, local: Local) -> Option<&[Local]> {
        match self.0.get(&local)?.as_ref()? {
            Origin::Tuple(fields) if !fields.is_empty() => Some(fields),
            _ => None,
        }
    }

    /// The caller checks the raw dereference against its checkpoint and
    /// traces the pointer back to a stable slice base.
    pub(crate) fn borrowed_pointer(&self, body: &Body<'_>, mut local: Local) -> Option<Local> {
        let mut seen = FxHashSet::default();
        while seen.insert(local)
            && matches!(
                body.local_decls[local].ty.kind(),
                TyKind::Ref(_, _, Mutability::Mut)
            )
        {
            let Origin::Reborrow(source) = *self.0.get(&local)?.as_ref()? else {
                return None;
            };
            if body.local_decls[source].ty.is_raw_ptr() {
                return Some(source);
            }
            local = source;
        }
        None
    }

    /// A checked index yields a valid element on the normal path. Either
    /// split half is a view of its input regardless of the split point.
    pub(crate) fn indexed_input(&self, body: &Body<'_>, local: Local) -> Option<Local> {
        self.input(body, local, true)
    }

    pub(crate) fn direct_input(&self, body: &Body<'_>, local: Local) -> Option<Local> {
        self.input(body, local, false)
    }

    fn input(&self, body: &Body<'_>, mut local: Local, element: bool) -> Option<Local> {
        let origins = &self.0;
        let mut seen = FxHashSet::default();
        let mut indexed = false;
        while seen.insert(local) {
            if (1..=body.arg_count).contains(&local.as_usize()) {
                return (indexed == element
                    && !origins.contains_key(&local)
                    && is_mut_slice(body, local))
                .then_some(local);
            }
            local = match *origins.get(&local)?.as_ref()? {
                Origin::Reborrow(source) => source,
                Origin::Index(source) if element && !indexed => {
                    indexed = true;
                    source
                }
                Origin::Half(pair) if indexed => {
                    let Origin::Split(source) = *origins.get(&pair)?.as_ref()? else {
                        return None;
                    };
                    source
                }
                _ => return None,
            };
        }
        None
    }
}
