//! Built-in safety predicates, their positional arguments and meaning templates.
//! A declaration describes syntax. Proof support depends on the verifier.
//! `Pinned` and `Opened` require evidence beyond the numeric pointer or descriptor.
//! The VM assumes `NonVolatile` because it does not model volatile access.

use crate::predicate::{AddressPredicate, definition};

mod bounds;
pub(crate) mod compound;
mod layout;
mod memory;
mod ownership;
mod strings;
mod traits;
mod values;
pub use bounds::SliceSelection;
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

pub(crate) const DEFAULT_COUNT: u64 = 1;

define_properties! {
    /// The address of `p` is nonzero.
    NonNull(p: Target) -> bool { addr(p) != 0 } => Precond;

    /// The result starts at the selected offset in the slice and preserves the selected length for slice results.
    SliceOffset(result: Target, slice: Target, index: Target) => Postcond,
        "matches_slice_offset({0}, {1}, {2})";

    /// The address of `p` is zero.
    Null(p: Target) -> bool { addr(p) == 0 } => Precond;

    /// The pointee has [no other live owner](Owning::check).
    Owning(p: Target)
        | (p: Target, T: Ty)
        | (p: Target, T: Ty, n: Expr) => Precond,
        "!has_other_live_owner({0})";

    /// The pointer came from [a matching transfer](PtrFrom::check) via `T::into_raw` on this path.
    PtrFrom(p: Target, T: Ty) => Precond,
        "origin({0}) == {1}::into_raw";

    /// The descriptor is open. Nonnegative numbers alone do not establish this.
    Opened(fd: Target) => Precond,
        "is_open({0})";

    /// Execution cannot reach this point.
    Unreachable() => Precond,
        "false";

    /// The address of `p` is a multiple of the alignment of `T`.
    Align(p: Target, T: Ty) -> bool { addr(p) % align_of(T) == 0 } => Precond;

    /// Each selected value satisfies the type invariant of `T`. See [direct type evidence](Typed::direct).
    Typed(p: Target)
        | (p: Target, T: Ty)
        | (p: Target, T: Ty, n: Expr) => Precond,
        "forall i in 0..{2}: type_invariant(mem({0}, i), {1})";

    /// The selected elements are initialized and satisfy the type invariant of `T`. See [prefix coverage](Init::prefix).
    Init(p: Target)
        | (p: Target, T: Ty)
        | (p: Target, T: Ty, n: Expr) => Precond,
        "initialized({0}, {1}, {2}) && Typed({0}, {1}, {2})";

    /// The selected bytes form [valid UTF-8](crate::strings::valid_utf8).
    ValidString(p: Target, T: Ty, n: Expr)
        | (p: Target) => Precond,
        "valid_utf8({0}, {1}, {2})";

    /// The memory is nonvolatile. RAPx currently assumes this condition.
    NonVolatile(p: Target)
        | (p: Target, T: Ty)
        | (p: Target, T: Ty, n: Expr) => Precond,
        "!volatile({0})";

    /// Every valid source representation is [valid for the destination](ValidTransmute::check).
    ValidTransmute(From: Ty, To: Ty) => Precond,
        "size_of({0}) == size_of({1}) && valid_bits({0}) ⊆ valid_bits({1})";

    /// The type implements the named trait.
    Trait(T: Ty, bound: Ident) => Precond,
        "{0}: {1}";

    /// The type structurally excludes the named types. More than one exclusion is allowed.
    ContainNoType(T: Ty, excluded: Ident) [Binding::RepeatLast] => Precond,
        "!contains_type({0}, {1})";

    /// Shared mutations through `&T` are synchronized.
    RefSend(T: Ty) => Precond,
        "synchronized_shared_mutation({0})";

    /// The type contains no raw pointers.
    NoRawPtr(T: Ty) => Precond,
        "!contains_raw_ptr({0})";

    /// The type contains no interior mutability.
    NoInternalMut(T: Ty) => Precond,
        "!interior_mutation({0})";

    /// Interior mutation is exclusive to a unique owner.
    UniInternalMut(T: Ty) => Precond,
        "unique_interior_mutation({0})";

    /// Raw pointer updates are synchronized or atomic.
    AtomicUpdate(T: Ty) => Precond,
        "atomic_or_synchronized_updates({0})";

    /// The type has [no internal or trailing padding](NoPadding::fields).
    NoPadding(T: Ty) => Precond,
        "padding_bytes({0}) == 0";

    /// Scan to the first NUL, or check a [bounded string](crate::strings::CStrMode).
    /// With a length, `with_nul` defaults to true.
    ValidCString(p: Target)
        | (p: Target, n: Expr)
        | (p: Target, n: Expr, with_nul: Bool) => Precond,
        "nul_terminated({0})";

    /// The discriminant equals that of the requested variant.
    Unwrap(value: Target, variant: Ident) => Precond,
        "variant({0}) == {1}";

    /// The type has the specified [size in bytes](Size::bytes) or the indicated sizedness.
    Size(T: Ty, sizedness: Ident)
        | (T: Ty, bytes: Expr) => Precond,
        "size_of({0}) == {1}";

    /// A live allocation [covers](Allocated::covers) the requested elements at `p`. A named allocator can be specified with `allocator = name`.
    Allocated(p: Target)
        | (p: Target, T: Ty)
        | (p: Target, T: Ty, n: Expr)
        | (p: Target, T: Ty, allocator: Ident) [Binding::DefaultCount(DEFAULT_COUNT)]
        | (p: Target, T: Ty, n: Expr, allocator: Ident) => Precond,
        "allocated({0}, size_of({1}) * {2})";

    /// The index selects a valid element or range for a slice of this length.
    IndexInBound(index: Target, len: Expr) => Precond,
        "index_in_bounds({0}, {1})";

    /// The two indices select disjoint elements.
    IndicesDisjoint(left: Target, right: Target) => Precond,
        "!index_overlap({0}, {1})";

    /// Every index selects a valid element or range for this length.
    IndicesInBound(indices: Target, len: Expr) => Precond,
        "forall i in {0}: index_in_bounds(i, {1})";

    /// A [pointer movement](InBound::within) stays within its allocation,
    /// or a slice [index](InBound::index) or [range](InBound::range) fits.
    InBound(p: Target)
        | (p: Target, T: Ty)
        | (slice: Target, index: Expr) [Binding::SliceIndex]
        | (p: Target, T: Ty, count: Expr) => Precond,
        "within_allocation({0}, size_of({1}) * {2})";

    /// The selected [memory ranges](NonOverlap::elements) or
    /// [index ranges](NonOverlap::index_overlap) are pairwise disjoint.
    NonOverlap(indices: Target)
        | (left: Target, right: Target)
        | (left: Target, right: Target, T: Ty)
        | (left: Target, right: Target, T: Ty, n: Expr) => Precond,
        "disjoint({0})";

    /// All supplied [numeric comparisons](crate::numeric::RelOp) hold, for example `ValidNum(i <= n)`.
    ValidNum(condition: Expr) [Binding::RepeatLast] => Precond,
        "{0}";

    /// Aliasing with another live place or a named second target. See [live reference conflicts](Alias::conflict).
    Alias(p: Target)
        | (left: Target, right: Target) => Hazard,
        "aliases({0}, {1})";

    /// The pointee [outlives the specified lifetime](Alive::covers).
    Alive(p: Target)
        | (p: Target, lifetime: Lifetime) => Precond,
        "outlives({0}, {1})";

    /// The pointee stays at its address for the required lifetime.
    Pinned(p: Target, lifetime: Lifetime) => Precond,
        "pinned({0}, {1})";

    /// Each destination-sized chunk of the source is a valid destination value.
    SubsliceTransmute(From: Ty, To: Ty) [Binding::SliceElement] => Precond,
        "forall w in windows(bytes([{0}]), size_of({1})): valid_bits(w, {1})";

    /// Placeholder for an unresolved contract.
    Unknown as "TobeSpecified" => Precond,
        "unresolved";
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
    /// Format report notation for native checks and compiled address predicates.
    pub fn render_meaning(self, args: &[String]) -> String {
        let template = match (self, args) {
            (Self::Size, [_, keyword]) if keyword == "sized" => "size_of({0}) != 0",
            (Self::Size, [_, keyword]) if keyword == "unsized" => "dynamically_sized({0})",
            (Self::Alive, [_]) => "outlives({0}, return)",
            (Self::Alive | Self::Pinned, [ptr, lt]) => {
                return render_template(
                    self.definition().1,
                    &[ptr.clone(), format!("'{}", lt.trim_start_matches('\''))],
                );
            }
            (Self::Allocated | Self::InBound, [ptr, ty, count, ..])
                if count.contains(" + ") || count.contains(" - ") || count.starts_with("if ") =>
            {
                return render_template(
                    self.definition().1,
                    &[ptr.clone(), ty.clone(), format!("({count})")],
                );
            }
            (Self::Allocated, [_]) => "allocated({0})",
            (Self::Allocated, [_, _]) => "allocated({0}, size_of({1}))",
            (Self::ValidString, [_]) => "valid_utf8({0})",
            (Self::Alias, [_]) => "aliases_live_place({0})",
            (Self::InBound, [_]) => "in_bounds({0})",
            (Self::Typed, [_]) => "type_invariant(mem({0}))",
            (Self::Typed, [_, _]) => "type_invariant(mem({0}), {1})",
            (Self::Init, [_]) => "initialized({0}) && Typed({0})",
            (Self::Init | Self::InBound, [ptr, ty]) => {
                return render_template(
                    self.definition().1,
                    &[ptr.clone(), ty.clone(), DEFAULT_COUNT.to_string()],
                );
            }
            (Self::NonOverlap, [_]) => "pairwise_disjoint({0})",
            (Self::NonOverlap, _) => {
                return render_template(self.definition().1, &[args.join(", ")]);
            }
            (Self::ValidNum, _) => return args.join(" && "),
            (Self::ContainNoType, [ty, excluded @ ..]) => {
                return excluded
                    .iter()
                    .map(|item| format!("!contains_type({ty}, {item})"))
                    .collect::<Vec<_>>()
                    .join(" && ");
            }
            (Self::WriteAccess, _) => "!writable({0})",
            (Self::NonOverlapPrefix, [_, _]) => "pairwise_disjoint({0}[..{1}])",
            (Self::NonOverlapPrefix, [_, _, _]) => "disjoint({0}[..{1}], {0}[{2}])",
            (Self::IndicesInBound, [_, _, _]) => "forall i in {0}[..{2}]: index_in_bounds(i, {1})",
            _ => self.definition().1,
        };
        render_template(template, args)
    }
}
