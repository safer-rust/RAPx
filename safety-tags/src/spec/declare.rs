//! Generate the public tag registry and marker types.

macro_rules! define_properties {
    // A documented declaration starts a tag. Collect its additional
    // signatures before generating one enum variant and one registry entry.
    ($(
        $(#[$doc:meta])+
        $kind:ident ($($first:tt)*)
        : $role:ident $(| $other:ident)* $([$first_lowering:ident])? => check $(($evidence:ty))?;
        $(
            $name:ident ($($params:tt)*)
            : $next:ident $(| $more:ident)* $([$lowering:ident])? => check($form_ty:ty);
        )*
    )*) => {
        $(
            define_properties!(@validate [$kind: $role $(| $other)*] $([$name: $next $(| $more)*])*);
        )*
        define_properties!(@registry $(
            $(#[$doc])+
            $kind [
                ($($first)*) $([$first_lowering])? => check $(($evidence))?;
                $(($($params)*) $([$lowering])? => check($form_ty);)*
            ] : $role $(| $other)*;
        )*);
    };
    (@validate $expected:tt) => {};
    (@validate $expected:tt $($actual:tt)+) => {
        const _: () = {
            macro_rules! same_tag_and_roles {
                ($expected) => {};
                ($_other:tt) => { compile_error!(concat!("expected overload of ", stringify!($expected))); };
            }
            $(same_tag_and_roles!($actual);)+
        };
    };
    (@registry $(
        $(#[$doc:meta])+
        $kind:ident
        [$(($($params:tt)*) $([$lowering:ident])?
            => check $(($evidence:ty))?;)+]
        : $role:ident $(| $other:ident)*;
    )*) => {
        /// Safety predicates recognized by RAPx, including internal proof obligations.
        #[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
        pub enum PropertyKind {
            $(
                $(#[$doc])*
                $(#[doc = concat!("\n\n`", stringify!($kind($($params)*)), "`")])*
                #[doc = concat!("\n\nRoles: `", stringify!($role $(| $other)*), "`")]
                $kind,
            )*
            /// Internal placeholder for an unresolved or missing contract.
            Unknown,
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
                    Self::Unknown => &[ContractKind::Precond],
                    Self::LoopEntryRangeEq | Self::NonOverlapPrefix | Self::WriteAccess => &[],
                }
            }

            /// A trailing ellipsis repeats the last argument of this form.
            pub(crate) fn is_variadic(self, form: &[ArgKind]) -> bool {
                match (self, form) {
                    $($(
                        (Self::$kind, define_properties!(@form $($params)*)) =>
                            define_properties!(@variadic $($params)*),
                    )*)*
                    _ => false,
                }
            }

            /// Position and value of the optional operand of this signature.
            pub(crate) fn default_arg(self, form: &[ArgKind]) -> Option<(usize, signature::DefaultArg)> {
                match (self, form) {
                    $($(
                        (Self::$kind, define_properties!(@form $($params)*)) =>
                            define_properties!(@defaults $($params)*),
                    )*)*
                    _ => None,
                }
            }
        }

        $(
            $(#[$doc])*
            pub struct $kind;
        )*

        /// Positional property tags available to contract authors.
        pub static SPECS: &[PropertySpec] = &[
            $(PropertySpec {
                tag: stringify!($kind),
                kind: PropertyKind::$kind,
                forms: &[$(&define_properties!(@form $($params)*)),*],
                parameter_names: &[$(&define_properties!(@names $($params)*)),*],
                lowerings: &[ $(define_properties!(@lowering $($lowering)?)),* ],
                contract_kind: define_properties!(@role $role),
            }),*
        ];

        safety_tags_macros::define_check_requests! {
            concrete_checks [
                Alias, AtomicUpdate, ContainNoType, NoInternalMut, NoPadding, NoRawPtr,
                NonVolatile, Opened, Owning, Pinned, PtrFrom, RefSend, SubsliceTransmute,
                Trait, Typed, UniInternalMut, ValidTransmute,
            ];

            $($kind [$(($($params)*) $([$lowering])?
                => check $(($evidence))?;)*];)*
        }
    };
    (@role Option) => { ContractKind::Option_ };
    (@role $role:ident) => { ContractKind::$role };
    (@lowering index_access) => { Some(signature::FormLowering::IndexAccess) };
    (@lowering) => { None };
    (@names $($p:ident: $arg:ident),+, ...) => { [$(stringify!($p)),+] };
    (@names $($p:ident: $arg:ident $(= $n:literal)?),*) => { [$(stringify!($p)),*] };
    (@form $($p:ident: $arg:ident),+, ...) => {
        define_properties!(@form $($p: $arg),+)
    };
    (@form $($p:ident: $arg:ident $(= $n:literal)?),*) => {
        [$(define_properties!(@arg $p $arg)),*]
    };
    (@variadic $($p:ident: $arg:ident),+, ...) => { true };
    (@variadic $($args:tt)*) => { false };
    (@defaults $($p:ident: $arg:ident),+, ...) => { None };
    (@defaults $($p:ident: $arg:ident $(= $n:literal)?),*) => {
        define_properties!(@default 0; $($arg $(= $n)?,)*)
    };
    // Allow one default per signature, including before a named argument.
    (@default $i:expr;) => { None };
    (@default $i:expr; Expr = $n:literal, $($rest:ident,)*) => {
        Some(($i, signature::DefaultArg::Expr($n)))
    };
    (@default $i:expr; Bool = $b:literal, $($rest:ident,)*) => {
        Some(($i, signature::DefaultArg::Bool($b)))
    };
    (@default $i:expr; $arg:ident, $($rest:tt)*) => {
        define_properties!(@default $i + 1; $($rest)*)
    };
    (@arg $param:ident Bool) => { ArgKind::Bool(stringify!($param)) };
    (@arg $param:ident $arg:ident) => { ArgKind::$arg };
}

pub(super) use define_properties;
