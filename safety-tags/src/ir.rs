//! Shared contract tree. The host supplies type (T), definition (D) and region (R) handles.
use crate::{ContractKind, PropertyKind};
use std::hash::{Hash, Hasher};

mod clause;
mod render;
pub use render::Names;
mod visit;
pub use clause::{ContractClause, Declaration, DeclarationClause, finish_ensures, guard_return};
pub use visit::{
    CallArgBinding, bind_call, map_alive_regions, map_atoms, map_property_places,
    normalize_iteration, prefix_property_projection, split_property_place,
};

/// The root of a contract place: a function's return value, an argument, or a
/// raw MIR local.  `Return` ⇔ `Local(0)`; `Arg(n)` ⇔ `Local(n + 1)`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum PlaceBase {
    /// The function's return value.
    Return,
    /// The n-th parameter (0-indexed).
    Arg(usize),
    /// A MIR local (`0` is the return place, `1..` are the parameters).
    Local(usize),
}

/// Index operands supported by a direct SliceOffset assertion.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SliceOffsetIndex {
    Place(PlaceBase),
    Literal(u128),
}

/// A step into a place, from the base down to the value a contract talks
/// about (written as `x.field`, `mem(x)`, `unwrap_if_some(x)`, or `iter(x)` in the DSL).
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum ContractProjection {
    /// Select a struct/tuple field by index; its type is derived when needed.
    Field { index: usize },
    /// Read the designated pointee from the VM's tracked storage.
    Deref,
    /// Select a field of an enum variant, e.g. the payload of `Some`.
    Downcast {
        variant_index: usize,
        variant_name: String,
        field_index: usize,
    },
    /// Treat `iter(x)` as a per-element projection.
    ForEach,
}

/// A place a contract refers to: a [`PlaceBase`] root plus a sequence of
/// [`ContractProjection`] steps into it (e.g. `self.next.value`).
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct ContractPlace {
    /// The root: return value, an argument, or a MIR local.
    pub base: PlaceBase,
    /// Projection steps from the base down.
    pub projections: Vec<ContractProjection>,
}

impl ContractPlace {
    pub fn local(base: usize, fields: Vec<usize>) -> Self {
        Self {
            base: if base == 0 {
                PlaceBase::Return
            } else {
                PlaceBase::Local(base)
            },
            projections: fields
                .into_iter()
                .map(|index| ContractProjection::Field { index })
                .collect(),
        }
    }

    pub fn arg(index: usize) -> Self {
        Self {
            base: PlaceBase::Arg(index),
            projections: Vec::new(),
        }
    }

    pub fn local_base(&self) -> Option<usize> {
        match self.base {
            PlaceBase::Return => Some(0),
            PlaceBase::Local(local) => Some(local),
            PlaceBase::Arg(_) => None,
        }
    }

    /// The field indices when this place is a pure `Field` chain,
    /// otherwise `None`. Shared by the exec- and
    /// checker-side `Len` evaluators.
    pub fn plain_field_path(&self) -> Option<Vec<usize>> {
        let mut path = Vec::new();
        for proj in &self.projections {
            match proj {
                ContractProjection::Field { index } => path.push(*index),
                _ => return None,
            }
        }
        Some(path)
    }
}

pub use crate::expression::{BinOp, UnaryOp};

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum ContractExpr<T, D> {
    Place(ContractPlace),
    Const(u128),
    ConstParam {
        index: u32,
        name: String,
    },
    SizeOf(T),
    AlignOf(T),
    Len(Box<ContractExpr<T, D>>, Option<D>),
    Memory {
        op: crate::expression::MemoryOp,
        ptr: Box<ContractExpr<T, D>>,
    },
    /// Strong count at a field path in the allocation containing the pointer.
    StrongRefCount {
        ptr: Box<ContractExpr<T, D>>,
        field_path: Vec<String>,
    },
    /// Owner instances visible from this verification entry, keyed by owner type.
    RcOwnerCount {
        ptr: Box<ContractExpr<T, D>>,
        owner: D,
    },
    MethodCall {
        receiver: Box<ContractExpr<T, D>>,
        method: D,
        args: Vec<ContractExpr<T, D>>,
    },
    IsEmpty(Box<ContractExpr<T, D>>, Option<D>),
    IndexAccess {
        slice: Box<ContractExpr<T, D>>,
        index: Box<ContractExpr<T, D>>,
    },
    Binary {
        op: BinOp,
        lhs: Box<ContractExpr<T, D>>,
        rhs: Box<ContractExpr<T, D>>,
    },
    Unary {
        op: UnaryOp,
        expr: Box<ContractExpr<T, D>>,
    },
    If {
        cond: Box<NumericPredicate<T, D>>,
        then_expr: Box<ContractExpr<T, D>>,
        else_expr: Box<ContractExpr<T, D>>,
    },
    Unknown,
}

pub use crate::numeric::RelOp;

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct NumericPredicate<T, D> {
    pub lhs: ContractExpr<T, D>,
    pub op: RelOp,
    pub rhs: ContractExpr<T, D>,
}

impl<T, D> NumericPredicate<T, D> {
    pub fn new(lhs: ContractExpr<T, D>, op: RelOp, rhs: ContractExpr<T, D>) -> Self {
        Self { lhs, op, rhs }
    }
}

impl<T, D> ContractExpr<T, D> {
    fn direct_base(&self) -> Option<PlaceBase> {
        match self {
            Self::Place(place) if place.projections.is_empty() => Some(place.base),
            _ => None,
        }
    }
}

/// One argument of a predicate call — what the property is applied to.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum PropertyArg<T, D, R> {
    /// A type (e.g. `T` in `Align(ptr, T)`).
    Ty(T),
    /// A value expression (e.g. `buf`, `n`).
    Expr(ContractExpr<T, D>),
    /// An expression checked for each element of its container.
    ForEach(ContractExpr<T, D>),
    /// Numeric comparisons used by `ValidNum`.
    Predicates(Vec<NumericPredicate<T, D>>),
    /// A name: lifetime, allocator, trait (e.g. `Copy`), or `sized`/`unsized`.
    Ident(String),
    /// A boolean flag with its declared name for diagnostics.
    Bool(&'static str, bool),
    /// Resolved lifetime region (e.g. `'a` in `Alive(p, 'a)`).
    Region(R),
}

impl<T, D, R> PropertyArg<T, D, R> {
    pub fn expr(&self) -> Option<&ContractExpr<T, D>> {
        match self {
            Self::Expr(expr) | Self::ForEach(expr) => Some(expr),
            _ => None,
        }
    }
}

/// Original compound call retained for grouping and displaying expanded properties.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct ContractOrigin {
    pub name: String,
    pub args: Vec<String>,
}

/// A safety property: a boolean formula over atomic predicates.
///
/// The formula is a tree of three node kinds — `Atom` (a single predicate),
/// `And` (conjunction: all members hold), and `Or` (disjunction: at least one
/// member holds). Vectors provide the indirection; the top-level `Vec<Property>`
/// is an implicit conjunction of requirements.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum Property<T, D, R> {
    Atom(AtomProperty<T, D, R>),
    And(AndProperty<T, D, R>),
    Or(OrProperty<T, D, R>),
}

#[derive(Clone, Debug)]
pub struct AtomProperty<T, D, R> {
    pub kind: PropertyKind,
    pub args: Vec<PropertyArg<T, D, R>>,
    /// Index of the selected source signature, when this atom came from a declared call.
    pub declared_form: Option<usize>,
    pub contract_kind: ContractKind,
    /// Display metadata when this property was expanded from a compound property.
    pub origin: Option<ContractOrigin>,
}

impl<T: PartialEq, D: PartialEq, R: PartialEq> PartialEq for AtomProperty<T, D, R> {
    fn eq(&self, other: &Self) -> bool {
        self.kind == other.kind
            && self.args == other.args
            && self.contract_kind == other.contract_kind
            && self.origin == other.origin
    }
}

impl<T: Eq, D: Eq, R: Eq> Eq for AtomProperty<T, D, R> {}

impl<T: Hash, D: Hash, R: Hash> Hash for AtomProperty<T, D, R> {
    fn hash<H: Hasher>(&self, state: &mut H) {
        self.kind.hash(state);
        self.args.hash(state);
        self.contract_kind.hash(state);
        self.origin.hash(state);
    }
}

/// A conjunction: every [`conjuncts`](Self::conjuncts) member must hold.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct AndProperty<T, D, R> {
    pub conjuncts: Vec<Property<T, D, R>>,
    /// Display metadata when this property was expanded from a compound property.
    pub origin: Option<ContractOrigin>,
}

/// A disjunction: at least one [`disjuncts`](Self::disjuncts) member must hold.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct OrProperty<T, D, R> {
    pub disjuncts: Vec<Property<T, D, R>>,
    /// Display metadata when this property was expanded from a compound property.
    pub origin: Option<ContractOrigin>,
}

impl<T: Copy + Eq, D, R> Property<T, D, R> {
    /// Build a condition for an expanded property, preserving conjunctions and alternatives.
    /// Any unresolved atom makes the entire condition unavailable. The host must still
    /// prove the condition under the applicable entry premises and path constraints.
    pub fn check_with<L, H>(&self, logic: &L, host: &H) -> Option<L::Bool>
    where
        L: crate::formula::Logic,
        L::Bool: std::ops::Not<Output = L::Bool>,
        H: crate::spec::CheckHost<T, D, R, L::Int>,
    {
        match self {
            Self::Atom(_) => {
                crate::spec::CheckRequest::from_property(self)?.check_with(logic, host)
            }
            Self::And(and) => {
                let Some((first, rest)) = and.conjuncts.split_first() else {
                    return Some(logic.truth());
                };
                rest.iter()
                    .try_fold(first.check_with(logic, host)?, |all, p| {
                        Some(all & p.check_with(logic, host)?)
                    })
            }
            Self::Or(or) => {
                let Some((first, rest)) = or.disjuncts.split_first() else {
                    return Some(!logic.truth());
                };
                rest.iter()
                    .try_fold(first.check_with(logic, host)?, |any, p| {
                        Some(any | p.check_with(logic, host)?)
                    })
            }
        }
    }
}

impl<T: Copy, D: Copy, R: Copy> Property<T, D, R> {
    /// Build a single atomic predicate.
    pub fn new_atom(kind: PropertyKind, args: Vec<PropertyArg<T, D, R>>) -> Self {
        Self::Atom(AtomProperty {
            kind,
            args,
            declared_form: None,
            contract_kind: ContractKind::Precond,
            origin: None,
        })
    }

    /// Build a conjunction (`And`) of already-expanded conjuncts.
    pub fn new_and(conjuncts: Vec<Property<T, D, R>>) -> Self {
        Self::And(AndProperty {
            conjuncts,
            origin: None,
        })
    }

    /// Build a disjunction (`Or`) of already-expanded disjuncts.
    pub fn new_or(disjuncts: Vec<Property<T, D, R>>) -> Self {
        Self::Or(OrProperty {
            disjuncts,
            origin: None,
        })
    }

    /// Validate after template expansion, which can remove alternatives.
    pub(crate) fn alternatives(branches: Vec<Self>) -> Result<Self, String> {
        if matches!(branches.as_slice(), [only] if only.contract_kind() == ContractKind::Option_) {
            return Err("Option requires another alternative in any(...)".into());
        }
        Ok(Self::new_or(branches))
    }

    /// Normalize a list of conjuncts into a single `Property`: a singleton is
    /// returned as-is, otherwise the list is wrapped in an `And` node.
    pub fn conjunction(conjuncts: Vec<Property<T, D, R>>) -> Self {
        if conjuncts.len() == 1 {
            conjuncts.into_iter().next().unwrap()
        } else {
            Self::new_and(conjuncts)
        }
    }

    /// The predicate kind of an atom (`None` for `And`/`Or`, which have no
    /// single kind).
    pub fn kind(&self) -> Option<PropertyKind> {
        match self {
            Property::Atom(a) => Some(a.kind),
            Property::And(_) | Property::Or(_) => None,
        }
    }

    /// Visit all atoms, including alternatives inside disjunctions.
    pub fn visit_atoms(&self, visit: &mut impl FnMut(&AtomProperty<T, D, R>)) {
        match self {
            Property::Atom(atom) => visit(atom),
            Property::And(and) => and.conjuncts.iter().for_each(|p| p.visit_atoms(visit)),
            Property::Or(or) => or.disjuncts.iter().for_each(|p| p.visit_atoms(visit)),
        }
    }

    pub fn contains_kind(&self, kind: PropertyKind) -> bool {
        match self {
            Property::Atom(atom) => atom.kind == kind,
            Property::And(and) => and.conjuncts.iter().any(|p| p.contains_kind(kind)),
            Property::Or(or) => or.disjuncts.iter().any(|p| p.contains_kind(kind)),
        }
    }

    /// The positional arguments of an atom (`And`/`Or` have none).
    pub fn args(&self) -> &[PropertyArg<T, D, R>] {
        match self {
            Property::Atom(a) => &a.args,
            Property::And(_) | Property::Or(_) => &[],
        }
    }

    pub fn cstr_input<N>(
        &self,
        length: impl FnOnce(&PropertyArg<T, D, R>) -> Option<N>,
    ) -> Option<crate::strings::CStrInput<N>> {
        crate::spec::ValidCString::input(self.args(), length, |arg| match arg {
            PropertyArg::Bool("with_nul", flag) => Some(*flag),
            _ => None,
        })
    }

    /// Resolve the element type and count of a memory access. Only an omitted
    /// count denotes one element. An unresolved explicit count stays unknown.
    pub fn memory_access<N>(
        &self,
        resolve: impl FnOnce(&PropertyArg<T, D, R>) -> Option<N>,
    ) -> Option<(Option<T>, N)> {
        use crate::spec::ArgKind;
        use PropertyArg::{Expr, Ty};
        let kind = self.kind()?;
        let (_, default) = kind.default_expr(&[ArgKind::Target, ArgKind::Ty, ArgKind::Expr])?;
        let one = Expr(ContractExpr::Const(default.into()));
        let (ty, count) = match self.args() {
            [target] if !matches!(target.expr()?, ContractExpr::IndexAccess { .. }) => (None, &one),
            [_, Ty(ty)] => (Some(*ty), &one),
            [_, Ty(ty), n] => (Some(*ty), n),
            [_, Ty(ty), n, PropertyArg::Ident(_)] if kind == PropertyKind::Allocated => {
                (Some(*ty), n)
            }
            _ => return None,
        };
        Some((ty, resolve(count)?))
    }

    pub fn try_type_arg_at(&self, index: usize) -> Option<T> {
        match self.args().get(index) {
            Some(PropertyArg::Ty(ty)) => Some(*ty),
            _ => None,
        }
    }

    /// The `ContractPlace` this atom's first argument refers to, when the
    /// first argument is a place (or an index access over one, e.g. `slice[i]`).
    pub fn target_place(&self) -> Option<&ContractPlace> {
        match self.args().first()?.expr()? {
            ContractExpr::Place(cp) => Some(cp),
            ContractExpr::IndexAccess { slice, .. } => match slice.as_ref() {
                ContractExpr::Place(cp) => Some(cp),
                _ => None,
            },
            _ => None,
        }
    }

    /// The conjuncts of an `And` property (`Atom`/`Or` have none).
    pub fn conjuncts(&self) -> &[Property<T, D, R>] {
        match self {
            Property::And(a) => &a.conjuncts,
            Property::Atom(_) | Property::Or(_) => &[],
        }
    }

    /// The disjuncts of an `Or` property (`Atom`/`And` have none).
    pub fn disjuncts(&self) -> &[Property<T, D, R>] {
        match self {
            Property::Or(o) => &o.disjuncts,
            Property::Atom(_) | Property::And(_) => &[],
        }
    }

    pub fn contract_kind(&self) -> ContractKind {
        match self {
            Property::Atom(a) => a.contract_kind,
            Property::And(and) => Self::shared_contract_kind(&and.conjuncts),
            // Individual options are sufficient conditions. The disjunction
            // itself must still be checked and included in the verdict.
            Property::Or(or) => match Self::shared_contract_kind(&or.disjuncts) {
                ContractKind::Option_ => ContractKind::Precond,
                role => role,
            },
        }
    }

    fn shared_contract_kind(children: &[Property<T, D, R>]) -> ContractKind {
        let mut kinds = children.iter().map(Property::contract_kind);
        let Some(first) = kinds.next() else {
            return ContractKind::Precond;
        };
        if kinds.all(|kind| kind == first) {
            first
        } else {
            ContractKind::Precond
        }
    }

    /// Defer `ContractKind::Hazard` properties to the use point. A hazard
    /// (e.g. `Alias`) marks exclusive ownership in a struct invariant, but
    /// is not a standing fact: it is enforced at the operation that consumes the
    /// pointer (whose `requires` names it), not verified at construction nor
    /// carried as an entry fact (where `assert_contract_fact` would treat
    /// `Alias` as an *accepted* structural-alias hazard via `alias_hazard_allocs`).
    pub fn strip_hazards(&self) -> Option<Property<T, D, R>> {
        match self {
            Property::Atom(atom) if atom.contract_kind == ContractKind::Hazard => None,
            Property::Atom(_) => Some(self.clone()),
            Property::And(and) => {
                let conjuncts: Vec<Property<T, D, R>> = and
                    .conjuncts
                    .iter()
                    .filter_map(Property::strip_hazards)
                    .collect();
                match conjuncts.len() {
                    0 => None,
                    1 => conjuncts.into_iter().next(),
                    _ => {
                        let mut stripped = and.clone();
                        stripped.conjuncts = conjuncts;
                        Some(Property::And(stripped))
                    }
                }
            }
            Property::Or(or) => {
                // A removed disjunct is vacuously true, so the whole OR gives
                // no usable entry fact.
                let disjuncts: Vec<Property<T, D, R>> = or
                    .disjuncts
                    .iter()
                    .map(Property::strip_hazards)
                    .collect::<Option<_>>()?;
                match disjuncts.len() {
                    0 => None,
                    1 => disjuncts.into_iter().next(),
                    _ => {
                        let mut stripped = or.clone();
                        stripped.disjuncts = disjuncts;
                        Some(Property::Or(stripped))
                    }
                }
            }
        }
    }

    /// A direct access has two whole operands. Projected fields cannot be
    /// replaced by their containing locals, and arrays use index_array_bound.
    pub fn index_access_bases(&self) -> Option<(PlaceBase, PlaceBase)> {
        if self.kind() != Some(PropertyKind::InBound) {
            return None;
        }
        let [PropertyArg::Expr(ContractExpr::IndexAccess { slice, index })] = self.args() else {
            return None;
        };
        Some((slice.direct_base()?, index.direct_base()?))
    }

    /// Extract the result, slice and index without discarding field projections.
    pub fn slice_offset_operands(&self) -> Option<(PlaceBase, PlaceBase, SliceOffsetIndex)> {
        let args = crate::spec::SliceOffsetArgs::from_property(self)?;
        let index = match args.index.expr()? {
            ContractExpr::Const(value) => SliceOffsetIndex::Literal(*value),
            expr => SliceOffsetIndex::Place(expr.direct_base()?),
        };
        Some((
            args.result.expr()?.direct_base()?,
            args.slice.expr()?.direct_base()?,
            index,
        ))
    }

    pub fn index_array_bound(&self) -> Option<Self> {
        let [PropertyArg::ForEach(ContractExpr::IndexAccess { slice, index })] = self.args() else {
            return None;
        };
        if self.kind() != Some(PropertyKind::InBound) {
            return None;
        }
        Some(Self::new_atom(
            PropertyKind::IndicesInBound,
            vec![
                PropertyArg::Expr(index.as_ref().clone()),
                PropertyArg::Expr(ContractExpr::Len(slice.clone(), None)),
            ],
        ))
    }

    pub fn index_array_non_overlap(&self) -> Option<Self> {
        let [PropertyArg::Expr(array @ ContractExpr::Place(_))] = self.args() else {
            return None;
        };
        if self.kind() != Some(PropertyKind::NonOverlap) {
            return None;
        }
        Some(Self::new_atom(
            PropertyKind::NonOverlapPrefix,
            vec![
                PropertyArg::Expr(array.clone()),
                PropertyArg::Expr(ContractExpr::Len(Box::new(array.clone()), None)),
            ],
        ))
    }

    pub fn for_each(&self) -> Option<&PlaceBase> {
        match self {
            Property::Atom(a) => a.args.iter().find_map(|arg| match arg {
                PropertyArg::ForEach(ContractExpr::Place(place)) => Some(&place.base),
                PropertyArg::ForEach(ContractExpr::IndexAccess { index, .. }) => {
                    match index.as_ref() {
                        ContractExpr::Place(place) => Some(&place.base),
                        _ => None,
                    }
                }
                _ => None,
            }),
            Property::And(_) | Property::Or(_) => None,
        }
    }

    /// Display metadata when this property was expanded from a compound property.
    pub fn origin(&self) -> Option<&ContractOrigin> {
        match self {
            Property::Atom(atom) => atom.origin.as_ref(),
            Property::And(and) => and.origin.as_ref(),
            Property::Or(or) => or.origin.as_ref(),
        }
    }

    /// Apply contract kind metadata from a JSON entry or attribute.
    pub fn apply_kind(&mut self, kind: Option<&str>) -> Result<(), String> {
        if kind == Some("option") {
            return Err("Option is only valid on an alternative in any(...)".into());
        }
        self.apply_alternative_kind(kind)
    }

    pub(crate) fn apply_alternative_kind(&mut self, kind: Option<&str>) -> Result<(), String> {
        let role = match kind {
            None => return Ok(()),
            Some("precond") => ContractKind::Precond,
            Some("hazard") => ContractKind::Hazard,
            Some("option") => ContractKind::Option_,
            Some("postcond") => ContractKind::Postcond,
            Some(name) => return Err(format!("unknown contract role '{name}'")),
        };
        let mut invalid = None;
        self.visit_atoms(&mut |atom| {
            if !atom.kind.contract_roles().contains(&role) {
                invalid = Some(atom.kind);
            }
        });
        if let Some(tag) = invalid {
            return Err(format!("{tag:?} does not support the {role:?} role"));
        }
        self.set_contract_kind(role);
        Ok(())
    }

    /// Record the original call without inserting default arguments.
    pub fn set_origin(&mut self, name: String, args: Vec<String>) {
        let origin = ContractOrigin { name, args };
        match self {
            Property::Atom(a) => a.origin = Some(origin),
            Property::And(a) => a.origin = Some(origin),
            Property::Or(o) => o.origin = Some(origin),
        }
    }

    /// Remove the compound-origin display metadata from this property.
    pub fn clear_origin(&mut self) {
        match self {
            Property::Atom(a) => a.origin = None,
            Property::And(a) => a.origin = None,
            Property::Or(o) => o.origin = None,
        }
    }

    /// Override the contract kind (e.g. `Alias` → `Hazard`).
    pub fn set_contract_kind(&mut self, k: ContractKind) {
        map_atoms(self, &mut |atom| atom.contract_kind = k);
    }
    /// Function and loop contracts resolve names in different scopes, then share this atom.
    pub fn from_numeric_predicates(predicates: Vec<NumericPredicate<T, D>>) -> Self {
        if predicates.is_empty() {
            Self::new_simple(PropertyKind::Unknown)
        } else {
            Self::new_atom(
                PropertyKind::ValidNum,
                vec![PropertyArg::Predicates(predicates)],
            )
        }
    }

    pub fn new_simple(kind: PropertyKind) -> Self {
        Self::new_atom(kind, Vec::new())
    }
}
