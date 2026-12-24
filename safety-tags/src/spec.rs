//! Built-in safety predicates, their positional arguments and meaning templates.
//! A declaration describes syntax. Proof support depends on the verifier.
//! `Pinned` and `Opened` require evidence beyond the numeric pointer or descriptor.
//! The VM assumes `NonVolatile` because it does not model volatile access.

use crate::predicate::{AddressPredicate, definition};

mod bounds;
mod layout;
mod memory;
mod ownership;
mod strings;
mod traits;
mod values;
pub use memory::WriteAccess;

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

        // Ordinary Rust implementations live in spec/*.rs.
        $(define_properties!(@marker $kind [$(#[$doc])*] $($body)?);)*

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
    (@marker Unknown [$($docs:tt)*]) => {};
    (@marker $kind:ident [$($docs:tt)*] $body:tt) => {};
    (@marker $kind:ident [$($docs:tt)*]) => {
        $($docs)*
        pub struct $kind;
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
    SliceOffset(result: Target, slice: Target, index: Target) => Postcond,
        "{0} points into {1} at the start of {2} and preserves the selected length for slice results";

    /// The address of `p` is zero.
    Null(p: Target) -> bool { addr(p) == 0 } => Precond;

    /// The pointee has [no other live owner](Owning::check).
    Owning(p: Target)
        | (p: Target, T: Ty)
        | (p: Target, T: Ty, n: Expr) => Precond,
        "ownership(*{0}) = none: no other live owner points to the pointee";

    /// The pointer came from [a matching transfer](PtrFrom::check) via `T::into_raw` on this path.
    PtrFrom(p: Target, T: Ty) => Precond,
        "{0} originates from an into_raw call on {1} in this path";

    /// The descriptor is open. Nonnegative numbers alone do not establish this.
    Opened(fd: Target) => Precond,
        "{0} is a valid open file descriptor";

    /// Execution cannot reach this point.
    Unreachable() => Precond,
        "this branch is unreachable";

    /// The address of `p` is a multiple of the alignment of `T`.
    Align(p: Target, T: Ty) -> bool { addr(p) % align_of(T) == 0 } => Precond;

    /// Each selected value satisfies the type invariant of `T`. See [direct type evidence](Typed::direct).
    Typed(p: Target)
        | (p: Target, T: Ty)
        | (p: Target, T: Ty, n: Expr) => Precond,
        "*{0} holds TypeInvariant({1})";

    /// The selected elements are initialized and satisfy the type invariant of `T`. See [prefix coverage](Init::prefix).
    Init(p: Target)
        | (p: Target, T: Ty)
        | (p: Target, T: Ty, n: Expr) => Precond,
        "forall i in 0..{2}: *({0} + i*sizeof({1})) |= type_invariant({1}), and the {2} value(s) are initialized";

    /// The selected bytes form [valid UTF-8](crate::strings::valid_utf8).
    ValidString(p: Target, T: Ty, n: Expr)
        | (p: Target) => Precond,
        "{0} is valid UTF-8";

    /// The memory is nonvolatile. RAPx currently assumes this condition.
    NonVolatile(p: Target)
        | (p: Target, T: Ty)
        | (p: Target, T: Ty, n: Expr) => Precond,
        "{0} does not reference volatile memory";

    /// Every valid source representation is [valid for the destination](ValidTransmute::check).
    ValidTransmute(From: Ty, To: Ty) => Precond,
        "bytes_of({1}) within bytes_of({0})";

    /// The type implements the named trait.
    Trait(T: Ty, bound: Ident) => Precond,
        "{0} satisfies the trait bound {1}";

    /// The type structurally excludes the named types. More than one exclusion is allowed.
    ContainNoType(T: Ty, excluded: Ident) [Binding::RepeatLast] => Precond,
        "{0} does not structurally contain {1}";

    /// Shared mutations through `&T` are synchronized.
    RefSend(T: Ty) => Precond,
        "&{0} is Send: all shared mutations of {0} go through a synchronization primitive";

    /// The type contains no raw pointers.
    NoRawPtr(T: Ty) => Precond,
        "{0} has no raw pointers";

    /// The type contains no interior mutability.
    NoInternalMut(T: Ty) => Precond,
        "{0} has no interior mutation through raw pointers";

    /// Interior mutation is exclusive to a unique owner.
    UniInternalMut(T: Ty) => Precond,
        "{0} has unique interior mutation (exclusive owner, no aliasing Clone)";

    /// Raw pointer updates are synchronized or atomic.
    AtomicUpdate(T: Ty) => Precond,
        "{0} updates its raw pointers under synchronization or atomically";

    /// The type has [no internal or trailing padding](NoPadding::fields).
    NoPadding(T: Ty) => Precond,
        "{0} has no padding bytes between fields";

    /// Scan to the first NUL, or check a [bounded string](crate::strings::CStrMode).
    /// With a length, `with_nul` defaults to true.
    ValidCString(p: Target)
        | (p: Target, n: Expr)
        | (p: Target, n: Expr, with_nul: Bool) => Precond,
        "{0} is a NUL-terminated C string";

    /// The discriminant equals that of the requested variant.
    Unwrap(value: Target, variant: Ident) => Precond,
        "unwrap({0}) = {1}";

    /// The type has the specified [size in bytes](Size::bytes) or the indicated sizedness.
    Size(T: Ty, sizedness: Ident)
        | (T: Ty, bytes: Expr) => Precond,
        "sizeof({0}) = {1}";

    /// A live allocation [covers](Allocated::covers) the requested elements at `p`. A named allocator can be specified with `allocator = name`.
    Allocated(p: Target)
        | (p: Target, T: Ty)
        | (p: Target, T: Ty, n: Expr)
        | (p: Target, T: Ty, allocator: Ident) [Binding::DefaultCount(1)]
        | (p: Target, T: Ty, n: Expr, allocator: Ident) => Precond,
        "{0} points to a live allocation of size: size_of({1}) * {2}";

    /// The index selects a valid element or range for a slice of this length.
    IndexInBound(index: Target, len: Expr) => Precond,
        "Index {0} is valid for a slice of length {1}";

    /// The two indices select disjoint elements.
    IndicesDisjoint(left: Target, right: Target) => Precond,
        "Indices {0} and {1} select disjoint elements";

    /// Every index selects a valid element or range for this length.
    IndicesInBound(indices: Target, len: Expr) => Precond,
        "Each index in {0} is valid for a slice of length {1}";

    /// A [pointer movement](InBound::within) stays within its allocation,
    /// or a slice [index](InBound::index) or [range](InBound::range) fits.
    InBound(p: Target)
        | (p: Target, T: Ty)
        | (slice: Target, index: Expr) [Binding::SliceIndex]
        | (p: Target, T: Ty, count: Expr) => Precond,
        "same_alloc([{0}, {0} + sizeof({1})*{2}])";

    /// The selected [memory ranges](NonOverlap::elements) or
    /// [index ranges](NonOverlap::index_overlap) are pairwise disjoint.
    NonOverlap(indices: Target)
        | (left: Target, right: Target)
        | (left: Target, right: Target, T: Ty)
        | (left: Target, right: Target, T: Ty, n: Expr) => Precond,
        "[{0}] are pairwise disjoint memory ranges";

    /// All supplied [numeric comparisons](crate::numeric::RelOp) hold, for example `ValidNum(i <= n)`.
    ValidNum(condition: Expr) [Binding::RepeatLast] => Precond,
        "{0}";

    /// Aliasing with another live place or a named second target. See [live reference conflicts](Alias::conflict).
    Alias(p: Target)
        | (left: Target, right: Target) => Hazard,
        "{0} and {1} alias each other (hazard)";

    /// The pointee [outlives the specified lifetime](Alive::covers).
    Alive(p: Target)
        | (p: Target, lifetime: Lifetime) => Precond,
        "*{0} outlives '{1}";

    /// The pointee stays at its address for the required lifetime.
    Pinned(p: Target, lifetime: Lifetime) => Precond,
        "{0} will not be moved";

    /// Each destination-sized chunk of the source is a valid destination value.
    SubsliceTransmute(From: Ty, To: Ty) [Binding::SliceElement] => Precond,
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
