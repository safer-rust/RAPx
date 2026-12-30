//! Bind traversal inputs to receiver fields and derive the local constraints.
use crate::{
    compat::FxHashMap,
    contract::{self, Property},
    vm::traversal::{self, Action, Term, Test},
};
use rustc_hir::def_id::DefId;
use rustc_middle::ty::TyCtxt;

pub(crate) fn query_binding<'a, 'tcx>(
    tcx: TyCtxt<'tcx>,
    property: &'a Property<'tcx>,
) -> Option<(DefId, Vec<&'a contract::ContractPlace>)> {
    let args = safety_tags::spec::ValidNumArgs::from_property(property)?;
    let [condition] = args.condition else {
        return None;
    };
    let contract::ContractExpr::MethodCall {
        method,
        receiver,
        args,
    } = &condition.lhs
    else {
        return None;
    };
    if condition.op != contract::RelOp::Eq
        || !matches!(condition.rhs, contract::ContractExpr::Const(1))
        || !traversal::pointer_query(tcx, *method)
    {
        return None;
    }
    let places = std::iter::once(receiver.as_ref())
        .chain(args)
        .map(|arg| match arg {
            contract::ContractExpr::Place(place) if place.base == contract::PlaceBase::Local(1) => {
                Some(place)
            }
            _ => None,
        })
        .collect::<Option<Vec<_>>>()?;
    Some((*method, places))
}

/// A local equality in the traversal predicate determines a field's value.
/// No relation is inferred from the field name or from its type alone.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum Relation {
    Next,
    Previous,
    Current,
    Null,
}

pub(crate) struct Segment {
    pub root: usize,
    pub successor: usize,
    pub(super) tail: Option<usize>,
    pub(super) fields: FxHashMap<usize, Relation>,
}

impl Segment {
    // A stronger entry fact may supply a missing endpoint for replay, but
    // only if its exit condition and all field constraints imply the goal.
    pub(crate) fn implies(&self, goal: &Self) -> bool {
        self.root == goal.root
            && self.successor == goal.successor
            && (goal.tail.is_none() || goal.tail == self.tail)
            && goal
                .fields
                .iter()
                .all(|(f, r)| self.fields.get(f) == Some(r))
    }
}

pub(crate) fn bound_segment(
    tcx: TyCtxt<'_>,
    method: DefId,
    places: &[&contract::ContractPlace],
) -> Option<Segment> {
    use traversal::InputPlace;
    let s = traversal::summary(tcx, method)?;
    let bind = |input| match input {
        InputPlace::ReceiverField(i) if matches!(places, [p] if p.projections.is_empty()) => {
            Some(i)
        }
        InputPlace::Arg(l) => match places
            .get(l.as_usize().checked_sub(1)?)?
            .projections
            .as_slice()
        {
            [contract::ContractProjection::Field { index }] => Some(*index),
            _ => None,
        },
        _ => None,
    };
    let root = bind(s.start)?;
    let mut fields = FxHashMap::default();
    fields.insert(s.successor, Relation::Next);
    let mut distinct = false;
    // Every carried pointer used here starts null and advances to the old
    // cursor. Other updates require a richer segment boundary state.
    for &(_, init, update) in &s.state {
        if init != Term::Null || update != Term::State(s.cursor) {
            return None;
        }
    }
    let prior = |l| s.state.iter().any(|&(local, _, _)| local == l);
    for &action in &s.actions {
        match action {
            Action::Visit { on_repeat: false } => distinct = true,
            Action::Read(_) => (),
            Action::Require(Test::Equal(a, b, true)) => {
                let (field, value) = match (a, b) {
                    (Term::Field(i), v) | (v, Term::Field(i)) => (i, v),
                    _ => return None,
                };
                let relation = match value {
                    Term::State(l) if prior(l) => Relation::Previous,
                    Term::State(l) if l == s.cursor => Relation::Current,
                    Term::Null => Relation::Null,
                    _ => return None,
                };
                if fields
                    .insert(field, relation)
                    .is_some_and(|old| old != relation)
                {
                    return None;
                }
                // The first repeated node would have two different predecessors.
                distinct |= relation == Relation::Previous;
            }
            _ => return None,
        }
    }
    if !distinct
        || s.actions
            .iter()
            .any(|a| matches!(a, Action::Read(i) if !fields.contains_key(i)))
    {
        return None;
    }
    let tail = match s.post {
        Test::Bool(true) => None,
        Test::Equal(Term::State(l), Term::Input(p), true)
        | Test::Equal(Term::Input(p), Term::State(l), true)
            if prior(l) =>
        {
            Some(bind(p)?)
        }
        _ => return None,
    };
    (tail != Some(root)).then_some(Segment {
        root,
        successor: s.successor,
        tail,
        fields,
    })
}

impl Segment {
    /// Only an unconditional fact on this exact field excludes an empty
    /// traversal. In particular a nullable disjunction is not sufficient.
    pub(super) fn nonempty(&self, entry: &[Property<'_>]) -> bool {
        use contract::{ContractExpr, ContractProjection, PlaceBase, PropertyArg, PropertyKind};
        entry.iter().any(|p| p.kind() == Some(PropertyKind::NonNull)
            && matches!(p.args(), [PropertyArg::Expr(ContractExpr::Place(place))]
                if place.base == PlaceBase::Local(1)
                && matches!(place.projections.as_slice(), [ContractProjection::Field{index}] if *index == self.root)))
    }
}
