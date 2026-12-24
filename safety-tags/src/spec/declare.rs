//! Generate the public tag registry and compile each tag's rules.

// Keep source names, accepted forms and the enum in sync. A source tag can
// have a different spelling from its internal kind (e.g. TobeSpecified).
macro_rules! define_properties {
    ($(
        $(#[$doc:meta])*
        $kind:ident $(as $tag:literal)?
        $(($($param:ident: $arg:ident $(= $default:literal)?),*) $([$binding:expr])?)|*
        : $role:ident $(| $other:ident)* $({ $($body:tt)* })? $(;)?
    )*) => {
        /// Safety predicates recognized by RAPx, including internal proof obligations.
        #[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
        pub enum PropertyKind {
            $(
                $(#[$doc])*
                $(#[doc = concat!("\n\n`", stringify!($kind($($param: $arg $(= $default)?),*)), "`")])*
                #[doc = concat!("\n\nRoles: `", stringify!($role $(| $other)*), "`")]
                $(#[doc = define_properties!(@docs { $($body)* })])?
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
            /// Roles accepted when a contract explicitly selects one.
            pub const fn contract_roles(self) -> &'static [ContractKind] {
                match self {
                    $(Self::$kind => &[define_properties!(@role $role), $(define_properties!(@role $other)),*],)*
                    Self::LoopEntryRangeEq | Self::NonOverlapPrefix | Self::WriteAccess => &[],
                }
            }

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

            /// Position and value of the optional integer operand of this signature.
            pub(crate) fn default_expr(self, form: &[ArgKind]) -> Option<(usize, u64)> {
                match (self, form) {
                    $($(
                        (Self::$kind, [$(define_properties!(@arg $param $arg)),*]) =>
                            define_properties!(@default 0; $($arg $(= $default)?,)*),
                    )*)*
                    _ => None,
                }
            }

            /// The compiled address predicate, if the tag declares one.
            pub const fn predicate(self) -> Option<AddressPredicate> {
                match self {
                    $(Self::$kind => definition!([$(($($param: $arg),*))*] $({ $($body)* })?),)*
                    Self::LoopEntryRangeEq | Self::NonOverlapPrefix | Self::WriteAccess => None,
                }
            }
        }

        $(
            define_properties!(@marker $kind [$(#[$doc])*] $({ $($body)* })?);
        )*

        /// Positional property tags available to contract authors.
        pub static SPECS: &[PropertySpec] = &[
            $(PropertySpec {
                tag: define_properties!(@name $kind $($tag)?),
                kind: PropertyKind::$kind,
                forms: &[$(&[$(define_properties!(@arg $param $arg)),*]),*],
                contract_kind: define_properties!(@role $role),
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
    (@role Option) => { ContractKind::Option_ };
    (@role $role:ident) => { ContractKind::$role };
    (@docs { evidence $methods:tt }) => { "" };
    (@docs $body:tt) => { concat!("\n\n`", stringify!($body), "`") };
    (@marker Unknown $docs:tt) => {};
    (@marker $kind:ident $docs:tt { addr $($rest:tt)* }) => {};
    (@marker $kind:ident $docs:tt) => { define_properties!(@marker $kind $docs {}); };
    (@marker $kind:ident [$($docs:tt)*] {
        $(fn $rule:ident $inputs:tt -> bool $formula:tt)*
        $(evidence { $($method:item)* })?
    }) => {
        $($docs)*
        pub struct $kind;
        impl $kind {
            $(define_properties!(@rule $rule $inputs $formula);)*
            $($($method)*)?
        }
    };
    // Allow one default per signature, including before a named argument.
    (@default $i:expr;) => { None };
    (@default $i:expr; Expr = $n:literal, $($rest:ident,)*) => { Some(($i, $n)) };
    (@default $i:expr; $arg:ident, $($rest:tt)*) => {
        define_properties!(@default $i + 1; $($rest)*)
    };
    (@binding) => { Binding::Direct };
    (@binding $binding:expr) => { $binding };
    (@arg $param:ident Bool) => { ArgKind::Bool(stringify!($param)) };
    (@arg $param:ident $arg:ident) => { ArgKind::$arg };
    (@name $kind:ident $tag:literal) => { $tag };
    (@name $kind:ident) => { stringify!($kind) };
}

pub(super) use define_properties;
