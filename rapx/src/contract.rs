//! Contract IR and type invariants.
//!
//! Inline attributes, embedded JSON, and `pred!`-style compound properties
//! produce the contract IR defined here. Attribute and JSON arguments are parsed
//! as `syn` expressions; compound bodies use the pest grammar.
//!
//! `type_invariants` synthesizes properties for known types.
//!
//! ## Layering
//!
//! Contracts go through two stages, each with its own type:
//!
//! ```text
//! attribute ──▶ AttrProperty ─┐
//! JSON ───────▶ JsonProperty ─┴──▶ builder.rs ──▶ Property (Atom | And | Or)
//! pred! ──────▶ CompoundSpec ─────▶ compound.rs ─▶ Property
//! ```
//!
//! `Property::parse_list` dispatches compound tags to `compound::expand_compound`;
//! their `CompoundSpec` bypasses the primitive property builder.
//!
//! Within the resolved IR, the naming follows granularity rather than stage:
//! `Property*` names the formula level (`Property`, `PropertyKind`,
//! `PropertyArg`), while `Contract*` names the expression sub-language used by
//! `PropertyArg::Expr` and `PropertyArg::ForEach` (`ContractPlace`, `ContractExpr`,
//! `ContractProjection`).

pub(crate) mod annotation;
pub(crate) mod attr;
pub(crate) mod builder;
pub(crate) mod compound;
pub(crate) mod ensures;
pub(crate) mod json;
pub(crate) mod loop_annotations;
pub(crate) mod pest;
pub(crate) mod place;
pub(crate) mod registry;
pub(crate) mod render;
pub(crate) mod resolve;
pub(crate) mod spec;
mod syntax;
pub(crate) mod type_invariants;

/// A bound group of properties from one attribute or JSON entry. Its site
/// carries the information needed to apply it (a premise or a loop location).
#[derive(Clone, Debug)]
pub(crate) struct ContractClause<'tcx, Site> {
    pub site: Site,
    pub properties: Vec<Property<'tcx>>,
}

use rustc_hir::def_id::DefId;
use rustc_middle::{
    mir::Local,
    ty::{Region, Ty},
};

/// The `Ident` a contract uses for the `'static` lifetime. `'static` is a Rust
/// keyword, so after the leading `'` is stripped it cannot be a plain ident
/// token; the attribute and JSON parsers map it to this name.
pub(crate) const STATIC_LIFETIME_IDENT: &str = "static_lifetime";

/// Whether a contract lifetime ident is the keyword-safe `'static` placeholder.
pub(crate) fn is_static_lifetime_ident(name: &str) -> bool {
    name == STATIC_LIFETIME_IDENT
}

/// The root of a contract place: a function's return value, an argument, or a
/// raw MIR local.  `Return` ⇔ `Local(0)`; `Arg(n)` ⇔ `Local(n + 1)`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub(crate) enum PlaceBase {
    /// The function's return value.
    Return,
    /// The n-th parameter (0-indexed).
    Arg(usize),
    /// A MIR local (`0` is the return place, `1..` are the parameters).
    Local(usize),
}

impl PlaceBase {
    /// The MIR local this base denotes (`Return` ⇔ `Local(0)`, `Arg(n)` ⇔ `Local(n + 1)`).
    pub(crate) fn to_local(&self) -> Local {
        match self {
            PlaceBase::Return => Local::from_usize(0),
            PlaceBase::Arg(n) => Local::from_usize(*n + 1),
            PlaceBase::Local(n) => Local::from_usize(*n),
        }
    }
}

/// A step into a place, from the base down to the value a contract talks
/// about (written as `x.field`, `Deref(x)`, `UnwrapIfSome(x)`, or `Iter(x)` in the DSL).
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub(crate) enum ContractProjection {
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
    /// Treat `Iter(x)` as a per-element projection.
    ForEach,
}

/// A place a contract refers to: a [`PlaceBase`] root plus a sequence of
/// [`ContractProjection`] steps into it (e.g. `self.next.value`).
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub(crate) struct ContractPlace {
    /// The root: return value, an argument, or a MIR local.
    pub base: PlaceBase,
    /// Projection steps from the base down.
    pub projections: Vec<ContractProjection>,
}

impl ContractPlace {
    pub(crate) fn local(base: usize, fields: Vec<usize>) -> Self {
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

    pub(crate) fn arg(index: usize) -> Self {
        Self {
            base: PlaceBase::Arg(index),
            projections: Vec::new(),
        }
    }

    pub(crate) fn local_base(&self) -> Option<usize> {
        match self.base {
            PlaceBase::Return => Some(0),
            PlaceBase::Local(local) => Some(local),
            PlaceBase::Arg(_) => None,
        }
    }

    /// The field indices when this place is a pure `Field` chain,
    /// otherwise `None`. Shared by the exec- and
    /// checker-side `Len` evaluators.
    pub(crate) fn plain_field_path(&self) -> Option<Vec<usize>> {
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

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub(crate) enum BinOp {
    Add,
    Sub,
    Mul,
    Div,
    Rem,
    Min,
    Max,
    BitAnd,
    BitOr,
    BitXor,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub(crate) enum UnaryOp {
    Not,
    Neg,
}

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub(crate) enum ContractExpr<'tcx> {
    Place(ContractPlace),
    Const(u128),
    ConstParam {
        index: u32,
        name: String,
    },
    SizeOf(Ty<'tcx>),
    AlignOf(Ty<'tcx>),
    Len(Box<ContractExpr<'tcx>>, Option<DefId>),
    /// Strong count at a field path in the allocation containing the pointer.
    StrongRefCount {
        ptr: Box<ContractExpr<'tcx>>,
        field_path: Vec<String>,
    },
    /// Owner instances visible from this verification entry, keyed by owner type.
    RcOwnerCount {
        ptr: Box<ContractExpr<'tcx>>,
        owner: DefId,
    },
    MethodCall {
        receiver: Box<ContractExpr<'tcx>>,
        method: DefId,
        args: Vec<ContractExpr<'tcx>>,
    },
    IsEmpty(Box<ContractExpr<'tcx>>, Option<DefId>),
    IndexAccess {
        slice: Box<ContractExpr<'tcx>>,
        index: Box<ContractExpr<'tcx>>,
    },
    Binary {
        op: BinOp,
        lhs: Box<ContractExpr<'tcx>>,
        rhs: Box<ContractExpr<'tcx>>,
    },
    Unary {
        op: UnaryOp,
        expr: Box<ContractExpr<'tcx>>,
    },
    If {
        cond: Box<NumericPredicate<'tcx>>,
        then_expr: Box<ContractExpr<'tcx>>,
        else_expr: Box<ContractExpr<'tcx>>,
    },
    Unknown,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub(crate) enum RelOp {
    Eq,
    Ne,
    Lt,
    Le,
    Gt,
    Ge,
}

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub(crate) struct NumericPredicate<'tcx> {
    pub lhs: ContractExpr<'tcx>,
    pub op: RelOp,
    pub rhs: ContractExpr<'tcx>,
}

impl<'tcx> NumericPredicate<'tcx> {
    pub(crate) fn new(lhs: ContractExpr<'tcx>, op: RelOp, rhs: ContractExpr<'tcx>) -> Self {
        Self { lhs, op, rhs }
    }
}

/// The vocabulary of safety predicates a contract can assert.
///
/// Each kind's meaning and accepted argument shapes are declared in
/// `spec::SPECS` (the single source of truth); this enum only names the kinds.
/// A few kinds carry extra semantics: `Null` is the guard branch of
/// `any(Null(p), …)` (proved when `p` is null), and `Owning` asserts
/// `ownership(*p) = none` (psp IV.1 in primitive-sp.md).  The kinds `Unwrap`,
/// `Pinned`, `Opened` and `Unreachable` are declared but not yet verified (the
/// checker returns `Unknown`), and `NonVolatile` is assumed satisfied (the VM
/// does not model volatile access).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub(crate) enum PropertyKind {
    Align,
    Size,
    NoPadding,
    NonNull,
    Allocated,
    InBound,
    IndexInBound,
    IndicesDisjoint,
    IndicesInBound,
    SliceOffset,
    NonOverlap,
    NonOverlapPrefix,
    ValidNum,
    ValidString,
    ValidCStr,
    Init,
    /// Mem(dst, lo..hi) == Mem(src, lo..hi)@loop_entry.
    /// Only the source memory is frozen. Both bounds use the current loop head.
    Mem,
    Unwrap,
    Typed,
    Owning,
    PtrFrom,
    Alias,
    /// VM write check synthesized from MIR and call effects, not a contract tag.
    WriteAccess,
    Alive,
    Pinned,
    NonVolatile,
    Opened,
    Null,
    Trait,
    Unreachable,
    ValidTransmute,
    SplitTransmute,
    ContainNoType,
    NoRawPtr,
    NoInternalMut,
    UniInternalMut,
    AtomicUpdate,
    RefSend,
    Unknown,
}

/// One argument of a predicate call — what the property is applied to.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub(crate) enum PropertyArg<'tcx> {
    /// A type (e.g. `T` in `Align(ptr, T)`).
    Ty(Ty<'tcx>),
    /// A value expression (e.g. `buf`, `n`).
    Expr(ContractExpr<'tcx>),
    /// An expression checked for each element of its container.
    ForEach(ContractExpr<'tcx>),
    /// Numeric comparisons used by `ValidNum`.
    Predicates(Vec<NumericPredicate<'tcx>>),
    /// A name: lifetime, allocator, trait (e.g. `Copy`), or `sized`/`unsized`.
    Ident(String),
    /// Resolved lifetime region (e.g. `'a` in `Alive(p, 'a)`).
    Region(Region<'tcx>),
}

impl<'tcx> PropertyArg<'tcx> {
    pub(crate) fn expr(&self) -> Option<&ContractExpr<'tcx>> {
        match self {
            Self::Expr(expr) | Self::ForEach(expr) => Some(expr),
            _ => None,
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub(crate) enum ContractKind {
    Precond,
    Hazard,
    Option_,
    Postcond,
}

/// Display metadata for a property expanded from a compound property
/// (`pred!`-style macro).  Purely presentational: it lets reports render a
/// macro-expanded contract as a single `name(args)` entry with its doc-derived
/// meaning, instead of the underlying primitives it expanded into.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub(crate) struct ContractOrigin {
    pub name: String,
    pub args: Vec<String>,
    pub meaning: Option<String>,
}

/// A safety property: a boolean formula over atomic predicates.
///
/// The formula is a tree of three node kinds — `Atom` (a single predicate),
/// `And` (conjunction: all members hold), and `Or` (disjunction: at least one
/// member holds). Vectors provide the indirection; the top-level `Vec<Property>`
/// is an implicit conjunction of requirements.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub(crate) enum Property<'tcx> {
    Atom(AtomProperty<'tcx>),
    And(AndProperty<'tcx>),
    Or(OrProperty<'tcx>),
}

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub(crate) struct AtomProperty<'tcx> {
    pub kind: PropertyKind,
    pub args: Vec<PropertyArg<'tcx>>,
    pub contract_kind: ContractKind,
    /// Display metadata when this property was expanded from a compound property.
    pub origin: Option<ContractOrigin>,
}

/// A conjunction: every [`conjuncts`](Self::conjuncts) member must hold.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub(crate) struct AndProperty<'tcx> {
    pub conjuncts: Vec<Property<'tcx>>,
    /// Display metadata when this property was expanded from a compound property.
    pub origin: Option<ContractOrigin>,
}

/// A disjunction: at least one [`disjuncts`](Self::disjuncts) member must hold.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub(crate) struct OrProperty<'tcx> {
    pub disjuncts: Vec<Property<'tcx>>,
    /// Display metadata when this property was expanded from a compound property.
    pub origin: Option<ContractOrigin>,
}

impl<'tcx> Property<'tcx> {
    /// Build a single atomic predicate.
    pub(crate) fn new_atom(kind: PropertyKind, args: Vec<PropertyArg<'tcx>>) -> Self {
        Self::Atom(AtomProperty {
            kind,
            args,
            contract_kind: ContractKind::Precond,
            origin: None,
        })
    }

    /// Build a conjunction (`And`) of already-expanded conjuncts.
    pub(crate) fn new_and(conjuncts: Vec<Property<'tcx>>) -> Self {
        Self::And(AndProperty {
            conjuncts,
            origin: None,
        })
    }

    /// Build a disjunction (`Or`) of already-expanded disjuncts.
    pub(crate) fn new_or(disjuncts: Vec<Property<'tcx>>) -> Self {
        Self::Or(OrProperty {
            disjuncts,
            origin: None,
        })
    }

    /// Normalize a list of conjuncts into a single `Property`: a singleton is
    /// returned as-is, otherwise the list is wrapped in an `And` node.
    pub(crate) fn conjunction(conjuncts: Vec<Property<'tcx>>) -> Self {
        if conjuncts.len() == 1 {
            conjuncts.into_iter().next().unwrap()
        } else {
            Self::new_and(conjuncts)
        }
    }

    /// The predicate kind of an atom (`None` for `And`/`Or`, which have no
    /// single kind).
    pub(crate) fn kind(&self) -> Option<PropertyKind> {
        match self {
            Property::Atom(a) => Some(a.kind),
            Property::And(_) | Property::Or(_) => None,
        }
    }

    /// Whether any atom in this property tree has the requested kind.
    pub(crate) fn contains_kind(&self, kind: PropertyKind) -> bool {
        match self {
            Property::Atom(atom) => atom.kind == kind,
            Property::And(and) => and
                .conjuncts
                .iter()
                .any(|property| property.contains_kind(kind)),
            Property::Or(or) => or
                .disjuncts
                .iter()
                .any(|property| property.contains_kind(kind)),
        }
    }

    /// The positional arguments of an atom (`And`/`Or` have none).
    pub(crate) fn args(&self) -> &[PropertyArg<'tcx>] {
        match self {
            Property::Atom(a) => &a.args,
            Property::And(_) | Property::Or(_) => &[],
        }
    }

    pub(crate) fn try_type_arg_at(&self, index: usize) -> Option<Ty<'tcx>> {
        match self.args().get(index) {
            Some(PropertyArg::Ty(ty)) => Some(*ty),
            _ => None,
        }
    }

    /// The `ContractPlace` this atom's first argument refers to, when the
    /// first argument is a place (or an index access over one, e.g. `slice[i]`).
    pub(crate) fn target_place(&self) -> Option<&ContractPlace> {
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
    pub(crate) fn conjuncts(&self) -> &[Property<'tcx>] {
        match self {
            Property::And(a) => &a.conjuncts,
            Property::Atom(_) | Property::Or(_) => &[],
        }
    }

    /// The disjuncts of an `Or` property (`Atom`/`And` have none).
    pub(crate) fn disjuncts(&self) -> &[Property<'tcx>] {
        match self {
            Property::Or(o) => &o.disjuncts,
            Property::Atom(_) | Property::And(_) => &[],
        }
    }

    pub(crate) fn contract_kind(&self) -> ContractKind {
        match self {
            Property::Atom(a) => a.contract_kind,
            Property::And(and) => Self::shared_contract_kind(&and.conjuncts),
            Property::Or(or) => Self::shared_contract_kind(&or.disjuncts),
        }
    }

    fn shared_contract_kind(children: &[Property<'tcx>]) -> ContractKind {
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
    pub(crate) fn strip_hazards(&self) -> Option<Property<'tcx>> {
        match self {
            Property::Atom(atom) if atom.contract_kind == ContractKind::Hazard => None,
            Property::Atom(_) => Some(self.clone()),
            Property::And(and) => {
                let conjuncts: Vec<Property<'tcx>> = and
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
                let disjuncts: Vec<Property<'tcx>> = or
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

    pub(crate) fn index_array_bound(&self) -> Option<Self> {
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

    pub(crate) fn index_array_non_overlap(&self) -> Option<Self> {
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

    pub(crate) fn for_each(&self) -> Option<&PlaceBase> {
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
    pub(crate) fn origin(&self) -> Option<&ContractOrigin> {
        match self {
            Property::Atom(atom) => atom.origin.as_ref(),
            Property::And(and) => and.origin.as_ref(),
            Property::Or(or) => or.origin.as_ref(),
        }
    }

    /// Apply contract kind metadata from a JSON entry or attribute.
    pub(crate) fn apply_kind(&mut self, kind: Option<&str>) {
        match kind {
            Some("hazard") => self.set_contract_kind(ContractKind::Hazard),
            Some("option") => self.set_contract_kind(ContractKind::Option_),
            Some("postcond") => self.set_contract_kind(ContractKind::Postcond),
            _ => {}
        }
    }

    /// Tag a property (atom, `And`, or `Or`) with the display name, full
    /// call-site arguments, and meaning of the compound property it expanded from.
    pub(crate) fn set_origin(&mut self, name: String, args: Vec<String>, meaning: Option<String>) {
        let origin = ContractOrigin {
            name,
            args,
            meaning,
        };
        match self {
            Property::Atom(a) => a.origin = Some(origin),
            Property::And(a) => a.origin = Some(origin),
            Property::Or(o) => o.origin = Some(origin),
        }
    }

    /// Remove the compound-origin display metadata from this property.
    pub(crate) fn clear_origin(&mut self) {
        match self {
            Property::Atom(a) => a.origin = None,
            Property::And(a) => a.origin = None,
            Property::Or(o) => o.origin = None,
        }
    }

    /// Override the contract kind (e.g. `Alias` → `Hazard`).
    pub(crate) fn set_contract_kind(&mut self, k: ContractKind) {
        match self {
            Property::Atom(a) => a.contract_kind = k,
            Property::And(and) => and
                .conjuncts
                .iter_mut()
                .for_each(|child| child.set_contract_kind(k)),
            Property::Or(or) => or
                .disjuncts
                .iter_mut()
                .for_each(|child| child.set_contract_kind(k)),
        }
    }
}
