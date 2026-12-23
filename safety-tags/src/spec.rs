//! Built-in safety predicates, their positional arguments and meaning templates.
//! A declaration describes syntax. Proof support depends on the verifier.
//! `Pinned` and `Opened` require evidence beyond the numeric pointer or descriptor.
//! The VM assumes `NonVolatile` because it does not model volatile access.

use crate::formula::{Logic, byte_len};
use crate::layout::Bits;
use crate::ownership::{Origin, Ownership, Storage};
use crate::predicate::{AddressPredicate, definition};
use crate::strings::{ByteLogic, CStrInput, CStrMode, Utf8Input};

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum ContractKind {
    Precond,
    Hazard,
    Option_,
    Postcond,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ArgKind {
    Target,
    Ty,
    Expr,
    Ident,
    Lifetime,
    Bool(&'static str),
}

/// Accept a boolean literal or a named flag matching the declared parameter.
pub fn bool_arg(name: &str, expr: &syn::Expr) -> Option<bool> {
    let value = match expr {
        syn::Expr::Assign(a) if matches!(&*a.left, syn::Expr::Path(p) if p.path.is_ident(name)) => {
            &*a.right
        }
        _ => expr,
    };
    match value {
        syn::Expr::Lit(syn::ExprLit {
            lit: syn::Lit::Bool(b),
            ..
        }) => Some(b.value),
        _ => None,
    }
}

/// How the host binds the operands of a selected signature.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Binding {
    Direct,
    SliceIndex,
    /// Resolve each type operand as a slice element.
    SliceElement,
    /// The final parameter occurs one or more times.
    RepeatLast,
    /// Insert the element count before the named allocator.
    DefaultCount(u64),
}

pub struct PropertySpec {
    /// Tag name as written in contracts (e.g. `"Allocated"`).
    pub tag: &'static str,
    /// The `PropertyKind` this tag resolves to.
    pub kind: PropertyKind,
    /// Accepted argument shapes (authoritative for positional builds only).
    pub forms: &'static [&'static [ArgKind]],
    /// Default contract kind (`Precond` / `Hazard` / `Option_`).
    pub contract_kind: ContractKind,
    /// Explanation template with `{0}`, `{1}`, `{2}` placeholders.
    pub meaning: &'static str,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum FormError {
    NoMatch,
    Ambiguous,
}

impl PropertySpec {
    /// Expand a declaration to the actual argument roles without allocating.
    /// A variadic signature includes its first required occurrence.
    pub fn roles(
        &self,
        form: &'static [ArgKind],
        arity: usize,
    ) -> Option<impl Iterator<Item = ArgKind>> {
        let extra = arity.checked_sub(form.len())?;
        if extra != 0 && (form.is_empty() || self.kind.binding(form) != Binding::RepeatLast) {
            return None;
        }
        // Zero-argument calls have an empty iterator.
        let last = form.len().saturating_sub(1);
        Some((0..arity).map(move |index| form[index.min(last)]))
    }

    pub fn accepts_arity(&self, arity: usize) -> bool {
        self.forms.iter().any(|f| self.roles(f, arity).is_some())
    }

    /// Disambiguate positional calls before binding operands. Fixed roles are
    /// validated by the binder. The host supplies type and value name resolution.
    pub fn select_call(
        &self,
        args: &[syn::Expr],
        mut accepts: impl FnMut(&syn::Expr, ArgKind) -> bool,
    ) -> Result<&'static [ArgKind], FormError> {
        use ArgKind::{Expr, Ident};
        self.select_form(args.len(), |i, role| {
            if role == ArgKind::Lifetime {
                return matches!(&args[i], syn::Expr::Path(p) if p.qself.is_none() && p.path.get_ident().is_some());
            }
            if let ArgKind::Bool(name) = role {
                return bool_arg(name, &args[i]).is_some();
            }
            if role == Expr && matches!(&args[i], syn::Expr::Assign(_)) {
                return false;
            }
            if !self.forms.iter().any(|f| {
                self.roles(f, args.len()).is_some_and(|mut roles| roles.nth(i) != Some(role))
            }) {
                return true;
            }
            let arg = &args[i];
            match self.kind {
                PropertyKind::Size => {
                    let keyword = matches!(arg, syn::Expr::Path(path)
                        if path.path.is_ident("sized") || path.path.is_ident("unsized"));
                    role == if keyword { Ident } else { Expr }
                }
                PropertyKind::Allocated => match arg {
                    syn::Expr::Assign(a) => role == Ident
                        && matches!(&*a.left, syn::Expr::Path(p) if p.path.is_ident("allocator"))
                        && matches!(&*a.right, syn::Expr::Path(p) if p.path.get_ident().is_some()),
                    _ => role == Expr,
                },
                _ => accepts(arg, role),
            }
        })
    }

    /// Select a unique signature using the roles accepted by each actual argument.
    /// The order of declarations never breaks a tie. The result is the declared
    /// signature. Use [Self::roles] to bind every argument of a variadic call.
    pub fn select_form(
        &self,
        arity: usize,
        mut accepts: impl FnMut(usize, ArgKind) -> bool,
    ) -> Result<&'static [ArgKind], FormError> {
        let mut matches = self.forms.iter().copied().filter(|form| {
            self.roles(form, arity)
                .is_some_and(|roles| roles.enumerate().all(|(i, role)| accepts(i, role)))
        });
        let form = matches.next().ok_or(FormError::NoMatch)?;
        if matches.next().is_some() {
            return Err(FormError::Ambiguous);
        }
        Ok(form)
    }
}

// Keep source names, accepted forms and the enum in sync. A source tag can
// have a different spelling from its internal kind (e.g. TobeSpecified).
macro_rules! define_properties {
    ($(
        $(#[$doc:meta])*
        $kind:ident $(as $tag:literal)?
        $(($($param:ident: $arg:ident),*) $([$binding:expr])?)|*
        $(-> bool $body:tt)?
        $(impl { $($method:item)+ })?
        => $role:ident $(, $meaning:literal)?;
    )*) => {
        /// Safety predicates recognized by RAPx, including internal proof obligations.
        #[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
        pub enum PropertyKind {
            $(
                $(#[$doc])*
                $(#[doc = concat!("\n\n`", stringify!($kind($($param: $arg),*)), "`")])*
                $(#[doc = concat!("\n\n`", stringify!($body), "`")])?
                $kind,
            )*
            /// Equality of memory ranges with a loop-entry snapshot.
            LoopEntryRangeEq,
            /// Disjointness of the initialized prefix of a reference array.
            NonOverlapPrefix,
            /// Write access synthesized from MIR and call effects.
            WriteAccess,
        }

        impl PropertyKind {
            /// Binding instructions for a form returned by [PropertySpec::select_call].
            pub fn binding(self, form: &[ArgKind]) -> Binding {
                match (self, form) {
                    $($(
                        (Self::$kind, [$(define_properties!(@arg $param $arg)),*]) =>
                            define_properties!(@binding $($binding)?),
                    )*)*
                    _ => Binding::Direct,
                }
            }

            /// The compiled predicate, if this tag has a declarative body.
            pub const fn predicate(self) -> Option<AddressPredicate> {
                self.definition().0
            }

            // Generate the solver predicate and its report template together.
            const fn definition(self) -> (Option<AddressPredicate>, &'static str) {
                match self {
                    $(Self::$kind => definition!([$(($($param: $arg),*))*] $($body)? $($meaning)?),)*
                    Self::LoopEntryRangeEq | Self::NonOverlapPrefix | Self::WriteAccess => (None, "(unresolved contract)"),
                }
            }
        }

        // Methods operate on bound values. The same definitions run with
        // concrete integers in tests and symbolic integers in RAPx.
        $(define_properties!(@methods $kind [$(#[$doc])*] $({ $($method)+ })?);)*

        /// Positional property tags available to contract authors.
        pub static SPECS: &[PropertySpec] = &[
            $(PropertySpec {
                tag: define_properties!(@name $kind $($tag)?),
                kind: PropertyKind::$kind,
                forms: &[$(&[$(define_properties!(@arg $param $arg)),*]),*],
                contract_kind: ContractKind::$role,
                meaning: PropertyKind::$kind.definition().1,
            }),*
        ];
    };
    (@methods $kind:ident [$($docs:tt)*]) => {};
    (@methods $kind:ident [$($docs:tt)*] { $($method:item)+ }) => {
        $($docs)*
        pub struct $kind;
        impl $kind { $($method)+ }
    };
    (@binding) => { Binding::Direct };
    (@binding $binding:expr) => { $binding };
    (@arg $param:ident Bool) => { ArgKind::Bool(stringify!($param)) };
    (@arg $param:ident $arg:ident) => { ArgKind::$arg };
    (@name $kind:ident $tag:literal) => { $tag };
    (@name $kind:ident) => { stringify!($kind) };
}

/// Three-valued structural verdict: a type definitely contains a negative
/// (`Yes`), definitely does not (`No`), or contains an unresolved generic
/// parameter so the answer is unknown (`Maybe`).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Contains {
    Yes,
    No,
    Maybe,
}

impl Contains {
    /// `Yes` dominates; `Maybe` dominates `No` (conservative merge).
    pub fn join(self, other: Contains) -> Contains {
        match (self, other) {
            (Contains::Yes, _) | (_, Contains::Yes) => Contains::Yes,
            (Contains::Maybe, _) | (_, Contains::Maybe) => Contains::Maybe,
            (Contains::No, Contains::No) => Contains::No,
        }
    }
}

define_properties! {
    /// The address of `p` is nonzero.
    NonNull(p: Target) -> bool { addr(p) != 0 } => Precond;

    /// The result starts at the selected offset in the slice and preserves the selected length for slice results.
    SliceOffset(result: Target, slice: Target, index: Target)
    impl {
        /// Constrain abstract selections in elements, including zero-sized elements.
        pub fn within<D: Logic>(
            d: &D,
            start: &D::Int,
            len: Option<&D::Int>,
            limit: &D::Int,
        ) -> D::Bool {
            let zero = d.zero();
            d.at_most(&zero, start)
                & match len {
                    Some(n) => d.at_most(&zero, n) & d.at_most(&d.add(start, n), limit),
                    None => d.less(start, limit),
                }
        }
        /// Slice results must preserve metadata as well as the selected address.
        pub fn matches<D: Logic>(
            d: &D,
            actual: &D::Int,
            expected: &D::Int,
            lengths: Option<(&D::Int, &D::Int)>,
        ) -> D::Bool {
            d.equal(actual, expected) & lengths.map_or_else(|| d.truth(), |(a, b)| d.equal(a, b))
        }
    } => Postcond,
        "{0} points into {1} at the start of {2} and preserves the selected length for slice results";

    /// The address of `p` is zero.
    Null(p: Target) -> bool { addr(p) == 0 } => Precond;

    /// The pointee has [no other live owner](Owning::check).
    Owning(p: Target)
        | (p: Target, T: Ty)
        | (p: Target, T: Ty, n: Expr)
    impl {
        /// A competing live owner disproves uniqueness. Lack of a recognizable
        /// transfer alone leaves ownership undecided.
        pub fn check(facts: Ownership, competing_owner: bool) -> Option<bool> {
            if competing_owner {
                return Some(false);
            }
            let fresh = facts.storage == Storage::Internal;
            let local_drop = facts.manually_drop && facts.storage == Storage::Local;
            let trusted = match facts.origin {
                Origin::Unresolved => fresh,
                Origin::RawOrShared => false,
                Origin::MutableBorrow => facts.field_invariant || local_drop,
                Origin::Owner { standard } => standard || facts.field_invariant || fresh || local_drop,
            };
            (facts.declared_owner || trusted).then_some(true)
        }

        /// Only a distinct live local that drops this allocation competes
        /// with an owner being reconstructed at the call destination.
        pub fn competing<L: Eq>(
            local: L,
            destination: Option<L>,
            live: bool,
            needs_drop: impl FnOnce() -> bool,
            refers_to_allocation: impl FnOnce() -> bool,
        ) -> bool {
            Some(local) != destination && live && needs_drop() && refers_to_allocation()
        }
    } => Precond,
        "ownership(*{0}) = none: no other live owner points to the pointee";

    /// The pointer came from [a matching transfer](PtrFrom::check) via `T::into_raw` on this path.
    PtrFrom(p: Target, T: Ty)
    impl {
        /// Match a recorded transfer against both the owner type and
        /// the root allocation. The caller selects the transfer by its ID.
        pub fn matching_shares<T: Eq, A: Eq>(
            expected: T,
            root: Option<A>,
            owner: T,
            allocation: A,
            remaining: usize,
        ) -> Option<usize> {
            (owner == expected && root == Some(allocation)).then_some(remaining)
        }

        /// A matching into_raw transfer establishes origin. Reconstructing an owner
        /// also consumes a share, so a previously exhausted transfer is insufficient.
        pub fn check(shares: Option<usize>, reconstructs_owner: impl FnOnce() -> bool) -> bool {
            shares.is_some_and(|n| n > 0 || !reconstructs_owner())
        }
    } => Precond,
        "{0} originates from an into_raw call on {1} in this path";

    /// The descriptor is open. Nonnegative numbers alone do not establish this.
    Opened(fd: Target)
    impl {
        /// A negative Unix file descriptor cannot refer to an open file.
        pub fn check(negative: bool, open: Option<bool>) -> Option<bool> {
            if negative { Some(false) } else { open }
        }
    } => Precond,
        "{0} is a valid open file descriptor";

    /// Execution cannot reach this point.
    Unreachable()
    impl {
        /// False on every execution. Only an infeasible path satisfies the obligation.
        pub fn condition<D: Logic>(d: &D) -> D::Bool
        where D::Bool: std::ops::Not<Output = D::Bool> {
            !d.truth()
        }
    } => Precond,
        "this branch is unreachable";

    /// The address of `p` is a multiple of the alignment of `T`.
    Align(p: Target, T: Ty) -> bool { addr(p) % align_of(T) == 0 } => Precond;

    /// Each selected value satisfies the type invariant of `T`. See [direct type evidence](Typed::direct).
    Typed(p: Target)
        | (p: Target, T: Ty)
        | (p: Target, T: Ty, n: Expr)
    impl {
        /// Direct evidence for `Typed(p, T)`. A sequence view checks its element
        /// type. A recorded write applies only at the initialized object's base.
        /// A mismatch here leaves field projections and conversions to the host.
        pub fn direct<T: Eq>(
            stored: T,
            expected: T,
            sequence_element: Option<T>,
            initialized_write: Option<T>,
        ) -> bool {
            stored == expected
                || sequence_element.as_ref() == Some(&stored)
                || initialized_write.as_ref() == Some(&expected)
        }

        /// A write to the object base is evidence only for the initialized object
        /// itself. An unknown offset cannot establish a match.
        pub fn written_at_base<T>(initialized: bool, offset: Option<u64>, written: Option<T>) -> Option<T> {
            if initialized && offset == Some(0) { written } else { None }
        }
    } => Precond,
        "*{0} holds TypeInvariant({1})";

    /// The selected elements are initialized and satisfy the type invariant of `T`. See [prefix coverage](Init::prefix).
    Init(p: Target)
        | (p: Target, T: Ty)
        | (p: Target, T: Ty, n: Expr)
    impl {
        /// A prefix must fit in the logical sequence, even for zero-sized elements.
        pub fn prefix_len<D: Logic>(d: &D, len: &D::Int, count: &D::Int) -> D::Bool {
            d.at_most(&d.zero(), count) & d.at_most(count, len)
        }

        /// An empty request needs no recorded initialization. Otherwise a matching
        /// typed prefix must cover the requested length.
        pub fn established<D: Logic>(
            d: &D,
            len: &D::Int,
            count: &D::Int,
            prefix: Option<&D::Int>,
        ) -> D::Bool {
            Self::prefix_len(d, len, count)
                & match prefix {
                    Some(n) => d.at_most(count, n),
                    None => d.equal(count, &d.zero()),
                }
        }

        /// `Init` for an initialized prefix. All operands use the same unit.
        pub fn prefix<D: Logic>(
            d: &D,
            len: &D::Int,
            index: &D::Int,
            count: &D::Int,
        ) -> D::Bool {
            Allocated::covers(d, &d.zero(), len, index, count)
        }

        /// Byte offset into a prefix of typed elements. The caller establishes a
        /// positive element width and supplies the offset's remainder modulo that width.
        pub fn at_byte<D: Logic>(
            d: &D,
            len: &D::Int,
            offset: &D::Int,
            count: &D::Int,
            stride: &D::Int,
            remainder: &D::Int,
        ) -> D::Bool {
            d.equal(remainder, &d.zero())
                & Self::prefix(
                    d,
                    &byte_len(d, len, stride),
                    offset,
                    &byte_len(d, count, stride),
                )
        }
    } => Precond,
        "forall i in 0..{2}: *({0} + i*sizeof({1})) |= type_invariant({1}), and the {2} value(s) are initialized";

    /// The selected bytes form [valid UTF-8](crate::strings::valid_utf8).
    ValidString(p: Target, T: Ty, n: Expr)
        | (p: Target)
    impl {
        pub fn input<A, N>(args: &[A], length: impl FnOnce(&A) -> Option<N>) -> Option<Utf8Input<N>> {
            match args {
                [_] => Some(Utf8Input::Iterator),
                [_, _, n] => Some(Utf8Input::Bytes(length(n)?)),
                _ => None,
            }
        }

        /// A subrange can cut through a multibyte character.
        pub fn same_range<D: Logic>(
            d: &D, start: &D::Int, len: &D::Int, base: &D::Int, size: &D::Int,
        ) -> D::Bool {
            d.equal(start, base) & d.equal(len, size)
        }

        pub fn valid<D: ByteLogic>(d: &D, bytes: &[D::Int]) -> D::Bool
        where D::Bool: Clone + std::ops::Not<Output = D::Bool> {
            crate::strings::valid_utf8(d, bytes)
        }
    } => Precond,
        "{0} is valid UTF-8";

    /// The memory is nonvolatile. RAPx currently assumes this condition.
    NonVolatile(p: Target)
        | (p: Target, T: Ty)
        | (p: Target, T: Ty, n: Expr)
    impl {
        /// Explicit model assumption until volatile accesses are tracked.
        pub const ASSUMED: bool = true;
    } => Precond,
        "{0} does not reference volatile memory";

    /// Every valid source representation is [valid for the destination](ValidTransmute::check).
    ValidTransmute(From: Ty, To: Ty)
    impl {
        /// Check universal representation compatibility. Equal sizes alone do not
        /// establish validity for a restricted destination.
        pub fn check(
            identical: bool,
            source: (Option<u64>, Bits),
            destination: (Option<u64>, Bits),
        ) -> Option<bool> {
            if identical {
                return Some(true);
            }
            if source.0? != destination.0? {
                return Some(false);
            }
            match (source.1, destination.1) {
                (Bits::Any | Bits::Restricted, Bits::Any) => Some(true),
                (Bits::Any, Bits::Restricted) => Some(false),
                _ => None,
            }
        }
    } => Precond,
        "bytes_of({1}) within bytes_of({0})";

    /// The type implements the named trait.
    Trait(T: Ty, bound: Ident)
    impl {
        /// Copy must hold for every instantiation. Missing evidence for an
        /// arbitrary named bound is inconclusive.
        pub fn check(
            name: &str,
            copy: impl FnOnce() -> bool,
            sized: impl FnOnce() -> bool,
            declared: impl FnOnce() -> bool,
        ) -> Option<bool> {
            match name {
                "Sized" => Some(sized()),
                "Copy" => Some(copy() || declared()),
                _ => declared().then_some(true),
            }
        }
    } => Precond,
        "{0} satisfies the trait bound {1}";

    /// The type structurally excludes the named types. More than one exclusion is allowed.
    ContainNoType(T: Ty, excluded: Ident) [Binding::RepeatLast]
    impl {
        pub fn check(found: Contains) -> Option<bool> {
            match found {
                Contains::Yes => Some(false),
                Contains::No => Some(true),
                Contains::Maybe => None,
            }
        }
    } => Precond,
        "{0} does not structurally contain {1}";

    /// Shared mutations through `&T` are synchronized.
    RefSend(T: Ty)
    impl {
        pub fn check(unsynchronized: Contains) -> Option<bool> {
            ContainNoType::check(unsynchronized)
        }
    } => Precond,
        "&{0} is Send: all shared mutations of {0} go through a synchronization primitive";

    /// The type contains no raw pointers.
    NoRawPtr(T: Ty)
    impl {
        pub fn check(raw_pointer: Contains) -> Option<bool> {
            ContainNoType::check(raw_pointer)
        }
    } => Precond,
        "{0} has no raw pointers";

    /// The type contains no interior mutability.
    NoInternalMut(T: Ty)
    impl {
        pub fn check(plain_write: bool, atomic_update: impl FnOnce() -> bool) -> bool {
            !plain_write && !atomic_update()
        }
    } => Precond,
        "{0} has no interior mutation through raw pointers";

    /// Interior mutation is exclusive to a unique owner.
    UniInternalMut(T: Ty)
    impl {
        pub fn check(
            plain_write: bool,
            atomic_update: impl FnOnce() -> bool,
            clonable: impl FnOnce() -> bool,
        ) -> bool {
            !NoInternalMut::check(plain_write, atomic_update) && !clonable()
        }
    } => Precond,
        "{0} has unique interior mutation (exclusive owner, no aliasing Clone)";

    /// Raw pointer updates are synchronized or atomic.
    AtomicUpdate(T: Ty)
    impl {
        /// An unrelated atomic operation cannot protect a plain write.
        pub fn check(
            unsynchronized: Contains,
            atomic_update: impl FnOnce() -> bool,
            plain_write: impl FnOnce() -> bool,
        ) -> Option<bool> {
            match unsynchronized {
                Contains::Yes => Some(atomic_update() && !plain_write()),
                other => RefSend::check(other),
            }
        }
    } => Precond,
        "{0} updates its raw pointers under synchronization or atomically";

    /// The type has [no internal or trailing padding](NoPadding::fields).
    NoPadding(T: Ty)
    impl {
        /// A tuple or struct has no padding when its fields have none and their
        /// sizes account for the full layout, including trailing alignment.
        pub fn fields(
            size: Option<u64>,
            fields: impl IntoIterator<Item = (Option<u64>, Option<bool>)>,
        ) -> Option<bool> {
            let mut sum = Some(0u64);
            for (width, dense) in fields {
                if dense == Some(false) {
                    return Some(false);
                }
                sum = sum.and_then(|n| n.checked_add(width.filter(|_| dense == Some(true))?));
            }
            Some(size? == sum?)
        }

        /// Empty arrays have no bytes even if their element type contains padding.
        pub fn array(len: Option<u64>, element: impl FnOnce() -> Option<bool>) -> Option<bool> {
            match len {
                Some(0) => Some(true),
                Some(_) => element(),
                None => element().filter(|dense| *dense),
            }
        }
    } => Precond,
        "{0} has no padding bytes between fields";

    /// Scan to the first NUL, or check a [bounded string](crate::strings::CStrMode).
    /// With a length, `with_nul` defaults to true.
    ValidCString(p: Target)
        | (p: Target, n: Expr)
        | (p: Target, n: Expr, with_nul: Bool)
    impl {
        /// An unresolved length must never become a pointer scan.
        pub fn input<A, N>(
            args: &[A],
            length: impl FnOnce(&A) -> Option<N>,
            flag: impl FnOnce(&A) -> Option<bool>,
        ) -> Option<CStrInput<N>> {
            match args {
                [_] => Some(CStrInput::Prefix),
                [_, n] => Some(CStrInput::Exact(length(n)?)),
                [_, n, with_nul] => Some(if flag(with_nul)? {
                    CStrInput::Exact(length(n)?)
                } else {
                    CStrInput::Payload(length(n)?)
                }),
                _ => None,
            }
        }

        /// A single tracked byte can refute a bounded contract. Its end
        /// is exclusive and relative to the start of the selected range.
        pub fn violation<D: Logic>(
            d: &D, mode: CStrMode, end: &D::Int, len: &D::Int, nul: D::Bool,
        ) -> Option<D::Bool>
        where D::Bool: Clone + std::ops::Not<Output = D::Bool> {
            match mode {
                CStrMode::Prefix => None,
                CStrMode::Payload => Some(d.at_most(end, len) & nul),
                CStrMode::Exact => Some((d.less(end, len) & nul.clone()) | (d.equal(end, len) & !nul)),
            }
        }

        /// Reuse evidence in the same live allocation. Every suffix of an
        /// exact string ends at its unique NUL. A scan supplies no length.
        pub fn evidence<D: Logic>(
            d: &D, start: &D::Int, requested: &CStrInput<D::Int>,
            base: &D::Int, known: &CStrInput<D::Int>, implies: impl Fn(D::Bool) -> bool,
        ) -> Option<bool>
        where D::Bool: Clone + std::ops::Not<Output = D::Bool> {
            use CStrInput::{Exact, Payload, Prefix};
            match known {
                Prefix => (matches!(requested, Prefix) && implies(d.equal(start, base))).then_some(true),
                Payload(size) => {
                    let n = requested.length()?;
                    implies(Allocated::covers(d, base, size, start, n))
                        .then_some(matches!(requested, Payload(_)))
                }
                Exact(size) => {
                    let end = d.add(base, size);
                    if !implies(d.at_most(base, start) & d.less(start, &end)) {
                        return None;
                    }
                    let condition = match requested {
                        Prefix => return Some(true),
                        Exact(n) => d.equal(&d.add(start, n), &end),
                        Payload(n) => d.at_most(&d.zero(), n) & d.less(&d.add(start, n), &end),
                    };
                    if implies(condition.clone()) { Some(true) } else { implies(!condition).then_some(false) }
                }
            }
        }
    } => Precond,
        "{0} is a NUL-terminated C string";

    /// The discriminant equals that of the requested variant.
    Unwrap(value: Target, variant: Ident)
    impl {
        pub fn matches<D: Logic>(d: &D, actual: &D::Int, expected: &D::Int) -> D::Bool {
            d.equal(actual, expected)
        }
    } => Precond,
        "unwrap({0}) = {1}";

    /// The type has the specified [size in bytes](Size::bytes) or the indicated sizedness.
    Size(T: Ty, sizedness: Ident)
        | (T: Ty, bytes: Expr)
    impl {
        /// Exact byte count, including zero. The caller must resolve the layout.
        pub fn bytes<D: Logic>(d: &D, actual: &D::Int, expected: &D::Int) -> D::Bool {
            d.equal(actual, expected)
        }

        /// The historical `sized` keyword requires a known nonzero layout.
        /// Missing layout alone does not prove `unsized`.
        pub fn keyword(name: &str, bytes: Option<u64>, dynamically_sized: bool) -> Option<bool> {
            match name {
                "sized" => bytes.map(|n| n != 0),
                "unsized" if dynamically_sized => Some(true),
                _ => None,
            }
        }

        /// Every field must fit even when the complete layout is symbolic.
        pub fn fits_fields(expected: u64, fields: impl IntoIterator<Item = Option<u64>>) -> bool {
            fields.into_iter().flatten().all(|n| n <= expected)
        }
    } => Precond,
        "sizeof({0}) = {1}";

    /// A live allocation [covers](Allocated::covers) the requested elements at `p`. A named allocator can be specified with `allocator = name`.
    Allocated(p: Target)
        | (p: Target, T: Ty)
        | (p: Target, T: Ty, n: Expr)
        | (p: Target, T: Ty, allocator: Ident) [Binding::DefaultCount(1)]
        | (p: Target, T: Ty, n: Expr, allocator: Ident)
    impl {
        /// Spatial part of `Allocated` for a live allocation or a recorded subrange.
        /// A zero-length access may start one past the end.
        pub fn covers<D: Logic>(
            d: &D,
            base: &D::Int,
            size: &D::Int,
            p: &D::Int,
            bytes: &D::Int,
        ) -> D::Bool {
            d.at_most(&d.zero(), bytes) & InBound::within(d, base, size, p, bytes, false)
        }

        /// Concrete offset form of [Self::covers]. An overflowing endpoint cannot fit.
        pub fn covers_at(size: u64, offset: u64, bytes: u64) -> bool {
            offset.checked_add(bytes).is_some_and(|end| end <= size)
        }
    } => Precond,
        "{0} points to a live allocation of size: size_of({1}) * {2}";

    /// The index selects a valid element or range for a slice of this length.
    IndexInBound(index: Target, len: Expr)
    impl {
        /// Exclusive ranges may be empty. A scalar or inclusive selection must advance.
        pub fn range<D: Logic>(
            d: &D,
            start: &D::Int,
            end: &D::Int,
            len: &D::Int,
            allow_empty: bool,
        ) -> D::Bool {
            if allow_empty {
                InBound::range(d, start, end, len)
            } else {
                InBound::nonempty_range(d, start, end, len)
            }
        }
    } => Precond,
        "Index {0} is valid for a slice of length {1}";

    /// The two indices select disjoint elements.
    IndicesDisjoint(left: Target, right: Target)
    impl {
        pub fn ranges<D: Logic>(
            d: &D,
            left: (&D::Int, Option<&D::Int>),
            right: (&D::Int, Option<&D::Int>),
        ) -> D::Bool
        where
            D::Bool: std::ops::Not<Output = D::Bool>,
        {
            !NonOverlap::index_overlap(d, left, right)
        }
        /// Opaque indices must exclude overlap in both orientations.
        pub fn opaque<B: std::ops::BitOr<Output = B> + std::ops::Not<Output = B>>(
            forward: B,
            reverse: B,
        ) -> B {
            !(forward | reverse)
        }
    } => Precond,
        "Indices {0} and {1} select disjoint elements";

    /// Every index selects a valid element or range for this length.
    IndicesInBound(indices: Target, len: Expr)
    impl {
        /// The host expands or quantifies the element checks over this prefix.
        pub fn prefix<D: Logic>(d: &D, n: &D::Int, capacity: &D::Int) -> D::Bool {
            d.at_most(&d.zero(), n) & d.at_most(n, capacity)
        }
        pub fn member<D: Logic>(d: &D, index: &D::Int, n: &D::Int) -> D::Bool {
            d.at_most(&d.zero(), index) & d.less(index, n)
        }
    } => Precond,
        "Each index in {0} is valid for a slice of length {1}";

    /// A [pointer movement](InBound::within) stays within its allocation,
    /// or a slice [index](InBound::index) or [range](InBound::range) fits.
    InBound(p: Target)
        | (p: Target, T: Ty)
        | (slice: Target, index: Expr) [Binding::SliceIndex]
        | (p: Target, T: Ty, count: Expr)
    impl {
        /// `InBound(slice, index)` for one usize index.
        pub fn index<D: Logic>(d: &D, index: &D::Int, len: &D::Int) -> D::Bool {
            d.less(index, len)
        }

        /// `InBound(slice, start..end)` permits an empty range at the end.
        pub fn range<D: Logic>(d: &D, start: &D::Int, end: &D::Int, len: &D::Int) -> D::Bool {
            d.at_most(start, end) & Self::prefix(d, end, len)
        }

        /// A range with an implicit start, or an access beginning at a field base.
        pub fn prefix<D: Logic>(d: &D, end: &D::Int, len: &D::Int) -> D::Bool {
            d.at_most(end, len)
        }

        /// Inclusive ranges and single elements normalized to nonempty half-open spans.
        pub fn nonempty_range<D: Logic>(
            d: &D,
            start: &D::Int,
            end: &D::Int,
            len: &D::Int,
        ) -> D::Bool {
            d.less(start, end) & Self::prefix(d, end, len)
        }

        /// The full interval traversed by a pointer must fit inside [base, base + size].
        /// The caller resolves the direction and the extent in bytes or elements.
        pub fn within<D: Logic>(
            d: &D,
            base: &D::Int,
            size: &D::Int,
            pointer: &D::Int,
            extent: &D::Int,
            backward: bool,
        ) -> D::Bool {
            let limit = d.add(base, size);
            if backward {
                d.at_most(base, &d.sub(pointer, extent)) & d.at_most(pointer, &limit)
            } else {
                d.at_most(base, pointer) & d.at_most(&d.add(pointer, extent), &limit)
            }
        }
    } => Precond,
        "same_alloc([{0}, {0} + sizeof({1})*{2}])";

    /// The selected [memory ranges](NonOverlap::elements) or
    /// [index ranges](NonOverlap::index_overlap) are pairwise disjoint.
    NonOverlap(indices: Target)
        | (left: Target, right: Target)
        | (left: Target, right: Target, T: Ty)
        | (left: Target, right: Target, T: Ty, n: Expr)
    impl {
        /// Different known root allocations are disjoint. An unknown root or two
        /// views of the same root require a range proof.
        pub fn distinct_roots<T: Eq>(left: Option<T>, right: Option<T>) -> bool {
            matches!((left, right), (Some(a), Some(b)) if a != b)
        }

        /// `NonOverlap` for two memory regions. Empty and adjacent regions are disjoint.
        pub fn regions<D: Logic>(
            d: &D,
            left: &D::Int,
            left_bytes: &D::Int,
            right: &D::Int,
            right_bytes: &D::Int,
        ) -> D::Bool {
            let zero = d.zero();
            d.at_most(left_bytes, &zero)
                | d.at_most(right_bytes, &zero)
                | d.at_most(&d.add(left, left_bytes), right)
                | d.at_most(&d.add(right, right_bytes), left)
        }

        /// `NonOverlap(a, b, T, count)` uses the same extent for both pointers.
        pub fn elements<D: Logic>(
            d: &D,
            left: &D::Int,
            right: &D::Int,
            elem_size: &D::Int,
            count: &D::Int,
        ) -> D::Bool {
            let bytes = byte_len(d, count, elem_size);
            Self::regions(d, left, &bytes, right, &bytes)
        }

        /// Index ranges follow the slice index contract. An empty index range strictly
        /// inside another range still intersects it for this check. An absent upper
        /// endpoint means that the range extends to the end of the slice.
        pub fn index_overlap<D: Logic>(
            d: &D,
            left: (&D::Int, Option<&D::Int>),
            right: (&D::Int, Option<&D::Int>),
        ) -> D::Bool {
            match (left.1, right.1) {
                (Some(b), Some(e)) => d.less(left.0, e) & d.less(right.0, b),
                (Some(b), None) => d.less(right.0, b),
                (None, Some(e)) => d.less(left.0, e),
                (None, None) => d.truth(),
            }
        }
    } => Precond,
        "[{0}] are pairwise disjoint memory ranges";

    /// All supplied [numeric comparisons](crate::numeric::RelOp) hold, for example `ValidNum(i <= n)`.
    ValidNum(condition: Expr) [Binding::RepeatLast]
    impl {
        /// Every comparison must hold. Empty lists are invalid contracts.
        pub fn all<B: std::ops::BitAnd<Output = B>>(terms: impl IntoIterator<Item = B>) -> Option<B> {
            terms.into_iter().reduce(|a, b| a & b)
        }
    } => Precond,
        "{0}";

    /// Aliasing with another live place or a named second target. See [live reference conflicts](Alias::conflict).
    Alias(p: Target)
        | (left: Target, right: Target)
    impl {
        /// Alias hazard for two live references. Shared views
        /// coexist. Mixed mutability conflicts under the allocation-level model.
        /// Two unique views require a reborrow or disjoint byte ranges.
        pub fn conflict<A: Eq>(
            root: A,
            live_root: A,
            unique: bool,
            live_unique: bool,
            reborrow: impl FnOnce() -> bool,
            overlaps: impl FnOnce() -> Option<bool>,
        ) -> Option<bool> {
            if root != live_root {
                return Some(false);
            }
            match (unique, live_unique) {
                (false, false) => Some(false),
                (true, true) if reborrow() => Some(false),
                (true, true) => overlaps(),
                _ => Some(true),
            }
        }
    } => Hazard,
        "{0} and {1} alias each other (hazard)";

    /// The pointee [outlives the specified lifetime](Alive::covers).
    Alive(p: Target)
        | (p: Target, lifetime: Lifetime)
    impl {
        /// A source outlives itself and a static source outlives every region.
        /// The host resolves other relations from the signature's lifetime bounds.
        pub fn outlives<R: Eq>(
            source: R,
            required: R,
            static_region: R,
            declared: impl FnOnce() -> bool,
        ) -> bool {
            source == required || source == static_region || (required != static_region && declared())
        }

        /// Check a live pointer against an optional lifetime requirement. A live
        /// allocation alone supplies no proof of an explicit lifetime.
        pub fn covers<R>(
            source: Option<R>,
            required: Option<R>,
            covers: impl FnOnce(R, R) -> bool,
        ) -> Option<bool> {
            match required {
                None => Some(true),
                Some(required) => source.map(|source| covers(source, required)),
            }
        }

        /// A local owner disproves a static lifetime. Its absence alone
        /// does not establish that a heap allocation is static.
        pub fn static_heap(owned_here: bool) -> Option<bool> {
            owned_here.then_some(false)
        }

        /// An external allocation can be backed by a live reference or owner.
        /// Without an identifiable origin there is no liveness verdict.
        pub fn external(live_reference: bool, live_owner: bool, known_origin: impl FnOnce() -> bool) -> Option<bool> {
            if live_reference || live_owner {
                Some(true)
            } else {
                known_origin().then_some(false)
            }
        }
    } => Precond,
        "*{0} outlives '{1}";

    /// The pointee stays at its address for the required lifetime.
    Pinned(p: Target, lifetime: Lifetime)
    impl {
        /// A null pointer has no pointee. A non-null address alone gives no
        /// evidence that the pointee stays in place for the required lifetime.
        pub fn check(null: bool, stable_for_lifetime: Option<bool>) -> Option<bool> {
            if null { Some(false) } else { stable_for_lifetime }
        }
    } => Precond,
        "{0} will not be moved";

    /// Each destination-sized chunk of the source is a valid destination value.
    SubsliceTransmute(From: Ty, To: Ty) [Binding::SliceElement]
    impl {
        /// A matching allocation contract authorizes this destination. Otherwise
        /// preserve element identity or require nonzero layouts and unrestricted bits.
        pub fn check<T: Eq>(
            source: Option<T>,
            destination: Option<T>,
            licensed: Option<T>,
            simd_lane: impl FnOnce(&T, &T) -> bool,
            unrestricted: impl FnOnce(&T) -> bool,
            size: impl Fn(&T) -> Option<u64>,
        ) -> Option<bool> {
            let Some(dst) = destination else {
                return Some(false);
            };
            if licensed.as_ref() == Some(&dst) {
                return Some(true);
            }
            let Some(src) = source else {
                return Some(false);
            };
            if src == dst || simd_lane(&src, &dst) {
                return Some(true);
            }
            if !unrestricted(&dst) {
                return Some(false);
            }
            let widths = (size(&src)?, size(&dst)?);
            Some(widths.0 != 0 && widths.1 != 0)
        }
    } => Precond,
        "[{0}] as [{1}]: every size_of({1})-byte contiguous chunk of [{0}] is a valid bit-pattern of {1} (type_invariant satisfied, alignment not required)\nforall w subset bytes([{0}]), |w| == |{1}|: reinterpret_as_{1}(w) |= type_invariant({1})";

    /// Placeholder for an unresolved contract.
    Unknown as "TobeSpecified" => Precond,
        "(unresolved contract)";
}

pub fn find_spec(name: &str) -> Option<&'static PropertySpec> {
    SPECS.iter().find(|s| s.tag == name)
}

/// The first tag name that maps to `kind` (the inverse of [`find_spec`]).
pub fn tag_name_for_kind(kind: PropertyKind) -> Option<&'static str> {
    SPECS.iter().find(|s| s.kind == kind).map(|s| s.tag)
}

/// Render operands without interpreting placeholders inside an operand.
pub fn render_template(template: &str, args: &[String]) -> String {
    let mut out = String::with_capacity(template.len());
    let mut rest = template;
    while let Some((prefix, tail)) = rest.split_once('{') {
        out.push_str(prefix);
        if let Some((position, suffix)) = tail.split_once('}')
            && let Ok(i) = position.parse::<usize>()
        {
            out.push_str(args.get(i).map(String::as_str).unwrap_or("_"));
            rest = suffix;
        } else {
            out.push('{');
            rest = tail;
        }
    }
    out.push_str(rest);
    out
}

impl PropertyKind {
    /// Select the explanation for a bound call, including omitted operands.
    pub fn render_meaning(self, args: &[String]) -> String {
        let template = match (self, args) {
            (Self::Size, [_, keyword]) if keyword == "sized" => "{0} is Sized (non-ZST)",
            (Self::Size, [_, keyword]) if keyword == "unsized" => "{0} is !Sized",
            (Self::Alive, [_]) => "*{0} outlives return",
            (Self::Alive, [ptr, lt]) => {
                return format!("*{ptr} outlives '{}", lt.trim_start_matches('\''));
            }
            (Self::Allocated, [_]) => "{0} points to a live allocation",
            (Self::Allocated, [_, _]) => "{0} points to a live allocation of size: size_of({1})",
            (Self::Alias, [_]) => "{0} aliases another live place (hazard)",
            (Self::InBound, [ptr, tail @ ..]) if tail.len() < 2 => {
                let ty = tail.first().map(String::as_str).unwrap_or("?");
                return render_template(self.definition().1, &[ptr.clone(), ty.into(), "1".into()]);
            }
            (Self::NonOverlap, _) => {
                return render_template(self.definition().1, &[args.join(", ")]);
            }
            (Self::ValidNum, _) => return args.join(" && "),
            (Self::ContainNoType, [ty, excluded @ ..]) => {
                return render_template(self.definition().1, &[ty.clone(), excluded.join(", ")]);
            }
            (Self::WriteAccess, _) => "{0} cannot be written through this pointer",
            _ => self.definition().1,
        };
        render_template(template, args)
    }
}

/// Internal write obligation synthesized from MIR, including shared borrows.
pub struct WriteAccess;
impl WriteAccess {
    /// Zero-byte writes are vacuous. A read-only pointer forbids other writes.
    /// Each enclosing shared borrow must allow the write.
    pub fn check(
        empty: bool,
        read_only: bool,
        scopes: impl IntoIterator<Item = Option<bool>>,
    ) -> Option<bool> {
        if empty {
            return Some(true);
        }
        if read_only {
            return Some(false);
        }
        let mut result = Some(true);
        for scope in scopes {
            match scope {
                Some(false) => return Some(false),
                None => result = None,
                Some(true) => {}
            }
        }
        result
    }
    pub fn within<D: Logic>(
        d: &D,
        start: &D::Int,
        size: &D::Int,
        range: &std::ops::Range<D::Int>,
    ) -> D::Bool {
        d.at_most(&range.start, start)
            & d.less(start, &range.end)
            & d.at_most(&d.add(start, size), &range.end)
    }
}
