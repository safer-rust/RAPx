//! Procedural macros for RAPx contract definitions.
//!
//! The `pred!` macro serializes a named compound contract into a
//! `#[rapx::def_property("...")]` tool attribute that the RAPx verifier reads
//! from the crate's MIR/HIR metadata.
//!
//! Import `pred!` through `safety_tags::pred` in an annotated crate.
//! Register the `rapx` tool on nightly Rust to use the generated attribute.
//!
//! The body is a boolean combination of the primitive safety properties
//! (`NonNull`, `Align`, `Allocated`, ...) and other compound properties.  The
//! expression is *not* compiled as Rust — it is serialized into a string that
//! the verifier expands at analysis time.

use proc_macro::TokenStream;
use quote::quote;

/// Check the syntax and serialize a `Name(params) { body }` contract block into a
/// `#[rapx::def_property]` tool attribute carrying the block's source text.
/// The RAPx verifier parses this text at analysis time.
///
/// An optional `-> bool` follows the parameter list. Trailing `Expr` parameters
/// can have unsuffixed nonnegative integer defaults. Immutable `let` bindings
/// before the final predicate expand in declaration order.
#[proc_macro]
pub fn pred(input: TokenStream) -> TokenStream {
    let def_str = input.to_string();
    if let Err(error) = compound::declarations(input.into()) {
        return error.into_compile_error().into();
    }
    quote! {
        #[rapx::def_property(#def_str)]
        const _: () = ();
    }
    .into()
}

mod compound;
mod formula;

/// Compile comparisons of bound integer terms using the host's Logic operations.
#[doc(hidden)]
#[proc_macro]
pub fn formula(input: TokenStream) -> TokenStream {
    use syn::parse::Parser;
    formula::parse
        .parse(input)
        .unwrap_or_else(syn::Error::into_compile_error)
        .into()
}

/// Compile the built-in safety-tags catalog. Crate authors use [`pred!`].
#[doc(hidden)]
#[proc_macro]
pub fn define_compounds(input: TokenStream) -> TokenStream {
    compound::catalog(input.into())
        .unwrap_or_else(syn::Error::into_compile_error)
        .into()
}

#[cfg(test)]
mod tests;
