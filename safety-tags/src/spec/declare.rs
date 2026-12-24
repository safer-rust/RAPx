//! Generate the public tag registry and compile each tag's rules.

// Keep source names, accepted forms and the enum in sync. A source tag can
// have a different spelling from its internal kind (e.g. TobeSpecified).
macro_rules! define_properties {
    ($(
        $(#[$doc:meta])*
        $kind:ident $(as $tag:literal)?
        $(($($param:ident: $arg:ident),*) $([$binding:expr])?)|*
        $(-> bool $body:tt)?
        $(fn $rule:ident $inputs:tt -> bool $formula:tt)*
        $(evidence { $($method:item)* })?
        => $role:ident $(, $meaning:literal)?;
    )*) => {
        /// Safety predicates recognized by RAPx, including internal proof obligations.
        #[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
        pub enum PropertyKind {
            $(
                $(#[$doc])*
                $(#[doc = concat!("\n\n`", stringify!($kind($($param: $arg),*)), "`")])*
                $(#[doc = concat!("\n\n`", stringify!($body), "`")])?
                $(#[doc = concat!("\n\n`", stringify!($rule $inputs -> bool $formula), "`")])*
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

            /// The compiled address predicate, if the tag declares one.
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

        $(
            define_properties!(@marker $kind [$(#[$doc])*] [$($body)?] {
                $(define_properties!(@rule $rule $inputs $formula);)*
                $($($method)*)?
            });
        )*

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
    // Memory queries may lack provenance or a known extent.
    (@rule $name:ident ($ptr:ident: Ptr $(, $arg:ident: Expr)*) $body:tt) => {
        #[doc = concat!("`", stringify!($body), "`")]
        pub fn $name<D: crate::formula::MemoryLogic>(
            domain: &D, $ptr: &D::Ptr, $($arg: &D::Int),*
        ) -> Option<D::Bool>
        where
            D::Bool: std::ops::Not<Output = D::Bool>,
        {
            Some(safety_tags_macros::formula!(domain, $body))
        }
    };
    // Numeric rules operate on already resolved mathematical integers.
    (@rule $name:ident ($($arg:ident $(: $ty:ident<$inner:tt>)?),+) $body:tt) => {
        #[doc = concat!("`", stringify!($body), "`")]
        pub fn $name<D: crate::formula::Logic>(
            domain: &D, $($arg: define_properties!(@operand D $($ty<$inner>)?)),+
        ) -> D::Bool {
            safety_tags_macros::formula!(domain, $body)
        }
    };
    (@operand $d:ident) => { &$d::Int };
    (@operand $d:ident Option<Int>) => { Option<&$d::Int> };
    (@operand $d:ident Option<(Int, Int)>) => { Option<(&$d::Int, &$d::Int)> };
    (@marker Unknown $docs:tt [] {}) => {};
    (@marker $kind:ident $docs:tt [$body:tt] {}) => {};
    (@marker $kind:ident [$($docs:tt)*] [] $methods:tt) => {
        $($docs)*
        pub struct $kind;
        impl $kind $methods
    };
    (@binding) => { Binding::Direct };
    (@binding $binding:expr) => { $binding };
    (@arg $param:ident Bool) => { ArgKind::Bool(stringify!($param)) };
    (@arg $param:ident $arg:ident) => { ArgKind::$arg };
    (@name $kind:ident $tag:literal) => { $tag };
    (@name $kind:ident) => { stringify!($kind) };
}

pub(super) use define_properties;
