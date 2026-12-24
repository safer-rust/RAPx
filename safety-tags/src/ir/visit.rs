//! Rebind places and lifetime arguments in a contract tree.
use super::*;
/// Move a property's places one step into a containing value, keeping their
/// base.
pub fn prefix_property_projection<T, D, R>(
    property: &mut Property<T, D, R>,
    projection: &ContractProjection,
) {
    map_property_places(property, &mut |place| {
        place.projections.insert(0, projection.clone());
    });
}

/// Split a property about one place into that place and the same property
/// about the base of the place. `None` if the property is about several places.
pub fn split_property_place<T: Copy, D: Copy, R: Copy>(
    property: &Property<T, D, R>,
) -> Option<(ContractPlace, Property<T, D, R>)> {
    let mut property = property.clone();
    let mut places = Vec::new();
    map_property_places(&mut property, &mut |place| {
        let base = ContractPlace {
            base: place.base,
            projections: Vec::new(),
        };
        places.push(std::mem::replace(place, base));
    });
    let place = places.pop()?;
    places
        .iter()
        .all(|other| *other == place)
        .then_some((place, property))
}

pub fn map_property_places<T, D, R>(
    property: &mut Property<T, D, R>,
    map: &mut impl FnMut(&mut ContractPlace),
) {
    map_expressions(property, &mut |expr| {
        if let ContractExpr::Place(place) = expr {
            map(place);
        }
    });
}

/// Visit every atom inside conjunctions and disjunctions.
pub fn map_atoms<T, D, R>(
    property: &mut Property<T, D, R>,
    map: &mut impl FnMut(&mut AtomProperty<T, D, R>),
) {
    match property {
        Property::Atom(atom) => map(atom),
        Property::And(and) => {
            for conjunct in &mut and.conjuncts {
                map_atoms(conjunct, map)
            }
        }
        Property::Or(or) => {
            for disjunct in &mut or.disjuncts {
                map_atoms(disjunct, map)
            }
        }
    }
}

pub(super) fn map_expressions<T, D, R>(
    property: &mut Property<T, D, R>,
    map: &mut impl FnMut(&mut ContractExpr<T, D>),
) {
    map_atoms(property, &mut |atom| {
        for arg in &mut atom.args {
            match arg {
                PropertyArg::Expr(expr) | PropertyArg::ForEach(expr) => walk_expr(expr, map),
                PropertyArg::Predicates(preds) => {
                    for pred in preds {
                        walk_expr(&mut pred.lhs, map);
                        walk_expr(&mut pred.rhs, map);
                    }
                }
                _ => {}
            }
        }
    });
}

fn walk_expr<T, D>(expr: &mut ContractExpr<T, D>, map: &mut impl FnMut(&mut ContractExpr<T, D>)) {
    match expr {
        ContractExpr::Len(inner, _)
        | ContractExpr::Memory { ptr: inner, .. }
        | ContractExpr::StrongRefCount { ptr: inner, .. }
        | ContractExpr::RcOwnerCount { ptr: inner, .. }
        | ContractExpr::IsEmpty(inner, _)
        | ContractExpr::Unary { expr: inner, .. } => walk_expr(inner, map),
        ContractExpr::IndexAccess { slice, index } => {
            walk_expr(slice, map);
            walk_expr(index, map);
        }
        ContractExpr::Binary { lhs, rhs, .. } => {
            walk_expr(lhs, map);
            walk_expr(rhs, map);
        }
        ContractExpr::MethodCall { receiver, args, .. } => {
            walk_expr(receiver, map);
            for arg in args {
                walk_expr(arg, map)
            }
        }
        ContractExpr::If {
            cond,
            then_expr,
            else_expr,
        } => {
            walk_expr(&mut cond.lhs, map);
            walk_expr(&mut cond.rhs, map);
            walk_expr(then_expr, map);
            walk_expr(else_expr, map);
        }
        _ => {}
    }
    map(expr);
}

/// A value supplied to a call, with locals represented by the host.
#[derive(Clone, Copy, Debug)]
pub enum CallArgBinding<L> {
    Local(L),
    Literal(u128),
    Unknown,
}

/// Substitute argument and return places throughout a callee property.
/// Discard the result if any place could not be bound.
#[must_use]
pub fn bind_call<T, D, R, L: Copy>(
    property: &mut Property<T, D, R>,
    args: &[CallArgBinding<L>],
    destination: L,
    local_index: impl Fn(L) -> usize,
) -> bool {
    let mut bound = true;
    map_expressions(property, &mut |expr| {
        let ContractExpr::Place(place) = expr else {
            return;
        };
        let arg = match place.base {
            PlaceBase::Return | PlaceBase::Local(0) => Some(CallArgBinding::Local(destination)),
            PlaceBase::Arg(index) => args.get(index).copied(),
            PlaceBase::Local(index) => args.get(index - 1).copied(),
        };
        match arg {
            Some(CallArgBinding::Local(local)) => place.base = PlaceBase::Local(local_index(local)),
            Some(CallArgBinding::Literal(value)) if place.projections.is_empty() => {
                *expr = ContractExpr::Const(value)
            }
            _ => bound = false,
        }
    });
    bound
}

/// Strip a `ForEach` projection from a property argument.
fn strip_for_each<T, D, R>(arg: &mut PropertyArg<T, D, R>) -> bool {
    if let PropertyArg::Expr(ContractExpr::Place(place)) = arg
        && place
            .projections
            .iter()
            .any(|p| matches!(p, ContractProjection::ForEach))
    {
        place
            .projections
            .retain(|p| !matches!(p, ContractProjection::ForEach));
        return true;
    }
    false
}

type RegionMapper<'a, T, D, R> = dyn Fn(&PropertyArg<T, D, R>) -> Option<R> + 'a;

/// Replace the region argument of each `Alive` for which `map` returns one.
pub fn map_alive_regions<T, D, R>(
    property: &mut Property<T, D, R>,
    map: &RegionMapper<'_, T, D, R>,
) {
    map_atoms(property, &mut |atom| {
        if atom.kind == PropertyKind::Alive
            && let Some(region) = atom.args.get(1).and_then(map)
        {
            atom.args[1] = PropertyArg::Region(region);
        }
    });
}

pub fn normalize_iteration<T: Copy, D: Copy, R: Copy>(props: &mut [Property<T, D, R>]) {
    for prop in props {
        if let Property::Atom(atom) = prop
            && !atom
                .args
                .iter()
                .any(|arg| matches!(arg, PropertyArg::ForEach(_)))
        {
            for arg in &mut atom.args {
                if strip_for_each(arg)
                    && let PropertyArg::Expr(expr) = arg
                {
                    *arg = PropertyArg::ForEach(expr.clone());
                    break;
                }
            }
        }
    }
}
