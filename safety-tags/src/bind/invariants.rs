//! Type invariant rules independent of the host type system.
use crate::{
    PropertyKind,
    bind::Numbers,
    ir::{ContractExpr, ContractPlace, ContractProjection, Property, PropertyArg},
    json::{JsonProperty, get_std_type_invariants},
    spec::{self, ArgKind},
};
use syn::Expr;

/// Two held references must be disjoint when either is mutable, unless
/// the first divergent projections select mutually exclusive variants.
pub fn must_not_overlap(
    left: &ContractPlace,
    left_mut: bool,
    right: &ContractPlace,
    right_mut: bool,
) -> bool {
    if !left_mut && !right_mut {
        return false;
    }
    let mut steps = left.projections.iter().zip(&right.projections);
    !matches!(
        steps.find(|(a, b)| a != b),
        Some((
            ContractProjection::Downcast { variant_index: a, .. },
            ContractProjection::Downcast { variant_index: b, .. },
        )) if a != b
    )
}

/// All returned references coexist. Require disjointness if any pair can
/// select the same variant and at least one reference is mutable.
pub fn return_disjointness<T: Copy, D: Copy, R: Copy>(
    references: &[(ContractPlace, T)],
    mutable: impl Fn(T) -> bool,
) -> Option<Property<T, D, R>> {
    references
        .iter()
        .enumerate()
        .any(|(i, (left, a))| {
            references[i + 1..]
                .iter()
                .any(|(right, b)| must_not_overlap(left, mutable(*a), right, mutable(*b)))
        })
        .then(|| {
            Property::new_atom(
                PropertyKind::NonOverlap,
                vec![PropertyArg::Expr(ContractExpr::Place(
                    ContractPlace::local(0, Vec::new()),
                ))],
            )
        })
}

/// Check whether an owning pointer has a positive allocation or ownership fact.
pub fn owner_fact<T: Copy, D: Copy, R: Copy>(
    property: &Property<T, D, R>,
    kind: PropertyKind,
    path: &[usize],
) -> bool {
    property.kind() == Some(kind)
        && (kind != PropertyKind::Allocated
            || property.args().get(2).is_none_or(
                |arg| matches!(arg.expr(), Some(ContractExpr::Const(count)) if *count > 0),
            ))
        && property
            .target_place()
            .is_some_and(|place| place.plain_field_path().as_deref() == Some(path))
}

/// Match an invariant template and return its self-relative field path.
pub fn owner_field(entry: &JsonProperty, kind: PropertyKind) -> Option<&str> {
    if !matches!(kind, PropertyKind::Allocated | PropertyKind::Owning)
        || Some(entry.tag.as_str()) != spec::tag_name_for_kind(kind)
        || (kind == PropertyKind::Allocated
            && entry
                .args
                .get(2)
                .is_some_and(|n| !n.parse::<u128>().is_ok_and(|n| n > 0)))
    {
        return None;
    }
    entry.args.first()?.strip_prefix("$self.")
}

/// Returned references carry the reference obligations in addition to the
/// type's own entry. A Vec of zero-sized elements has no stored capacity bound.
pub fn templates(
    key: &str,
    returned_reference: bool,
    zst_vec: bool,
) -> impl Iterator<Item = (&'static JsonProperty, bool)> {
    let db = get_std_type_invariants();
    let references = returned_reference
        .then(|| db.get("&T"))
        .flatten()
        .into_iter()
        .flatten()
        .map(|entry| (entry, false));
    let own = db
        .get(key)
        .into_iter()
        .flatten()
        .filter(move |entry| !zst_vec || !is_vec_capacity_bound(entry))
        .map(|entry| (entry, true));
    references.chain(own)
}

fn is_vec_capacity_bound(entry: &JsonProperty) -> bool {
    entry.tag == "ValidNum" && entry.args == ["$self.len <= $self.buf.inner.cap.0"]
}

/// Instantiate all applicable rules. Reference obligations and the
/// type-specific templates can have different element scopes.
pub fn bind_templates<T: Copy, D: Copy, R: Copy, S: Numbers<T, D>>(
    key: &str,
    returned_reference: bool,
    zst_vec: bool,
    scope: impl Fn(bool) -> S,
    transparent_path: impl Fn(&[usize]) -> Option<Vec<usize>>,
    mut diagnostic: impl FnMut(String),
) -> Vec<Property<T, D, R>> {
    let mut result = Vec::new();
    for (entry, use_element) in templates(key, returned_reference, zst_vec) {
        let scope = scope(use_element);
        match entry.bind(|leaf| {
            instantiate(leaf, &scope, &transparent_path)
                .map(|p| vec![p])
                .ok_or_else(|| format!("unresolved invariant {}", leaf.tag))
        }) {
            Ok(properties) => result.extend(properties),
            Err(error) => diagnostic(error),
        }
    }
    result
}

/// Project through transparent pointer wrappers for memory obligations.
/// NonNull and Align refer to the original field itself.
pub fn instantiate<T: Copy, D: Copy, R: Copy>(
    entry: &JsonProperty,
    scope: &impl Numbers<T, D>,
    transparent_path: impl Fn(&[usize]) -> Option<Vec<usize>>,
) -> Option<Property<T, D, R>> {
    let spec = spec::find_spec(&entry.tag)?;

    let expressions = entry.invariant_args().ok()?;
    let parse_type = |expr: &Expr| {
        let Expr::Path(path) = expr else { return None };
        scope.ty(path.path.get_ident()?)
    };
    let mut property = crate::bind::primitive(
        spec,
        &expressions,
        scope,
        |expr, role| match role {
            ArgKind::Ty => parse_type(expr).is_some(),
            ArgKind::Expr => parse_type(expr).is_none(),
            ArgKind::Target => true,
            _ => false,
        },
        |_, kind, expr| match kind {
            ArgKind::Target | ArgKind::Expr => Some(PropertyArg::Expr(scope.number(expr)?)),
            ArgKind::Ty => Some(PropertyArg::Ty(parse_type(expr)?)),
            ArgKind::Ident if spec.kind == PropertyKind::Size => {
                let Expr::Path(path) = expr else { return None };
                Some(PropertyArg::Ident(path.path.get_ident()?.to_string()))
            }
            _ => None,
        },
        |slice, index| {
            Some(PropertyArg::Expr(ContractExpr::IndexAccess {
                slice: Box::new(scope.number(slice)?),
                index: Box::new(scope.number(index)?),
            }))
        },
    )
    .ok()?;

    if let Property::Atom(atom) = &mut property
        && !matches!(atom.kind, PropertyKind::NonNull | PropertyKind::Align)
        && let Some(PropertyArg::Expr(ContractExpr::Place(place))) = atom.args.first_mut()
        && let Some(path) = place.plain_field_path()
        && !path.is_empty()
        && let Some(fields) = transparent_path(&path)
    {
        place.projections.extend(
            fields
                .into_iter()
                .map(|index| ContractProjection::Field { index }),
        );
    }
    Some(property)
}
