//! RAPx safety predicates and source annotations, usable without compiler internals.
//!
//! [`spec`] declares the built-in properties. [`syntax`] and [`loops`] parse
//! source text. [`bind`] and [`expand`] produce the shared [`ir`] using a host's
//! name and type resolution. [`invariants`] instantiates type rules from [`json`].
//!
//! ```
//! use safety_tags::{PropertyKind, spec, syntax};
//!
//! let attr = syntax::parse_rapx_attr("#[rapx::requires(Align(p, T))]", "requires")
//!     .unwrap().unwrap();
//! let spec = spec::find_spec(&attr.tag).unwrap();
//! assert_eq!(spec.kind, PropertyKind::Align);
//! assert_eq!(spec.forms[0].len(), attr.args.len());
//! ```

pub mod bind;
pub mod ir;
pub mod json;
pub mod logic;
pub mod spec;
pub mod syntax;

// Preserve the public imports used by contract authors and verifier backends.
pub use bind::{expand, invariants};
pub use logic::{formula, layout, numeric, ownership, predicate, strings};
pub use syntax::{compound, expression};

/// Loop source forms and their binding operations.
pub mod loops {
    pub use crate::bind::loops::*;
    pub use crate::syntax::loops::*;
}

pub use safety_tags_macros::pred;
pub use spec::{ArgKind, ContractKind, PropertyKind, PropertySpec};

/// The `Ident` a contract uses for the `'static` lifetime. `'static` is a Rust
/// keyword, so after the leading `'` is stripped it cannot be a plain ident
/// token; the attribute and JSON parsers map it to this name.
pub const STATIC_LIFETIME_IDENT: &str = "static_lifetime";

/// Whether a contract lifetime ident is the keyword-safe `'static` placeholder.
pub fn is_static_lifetime_ident(name: &str) -> bool {
    name == STATIC_LIFETIME_IDENT
}
