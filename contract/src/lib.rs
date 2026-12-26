//! Compile expression contracts as private Rust predicates for RAPx.
//! The target function never calls the generated predicates.

use proc_macro::TokenStream;
use quote::{format_ident, quote};
use syn::{
    Error, Expr, FnArg, Ident, ItemFn, Pat, ReturnType, Token,
    parse::{Parse, ParseStream},
    parse_macro_input, parse_quote,
};

/// Assume a boolean Rust expression on entry and check it at direct calls.
#[proc_macro_attribute]
pub fn requires(attr: TokenStream, item: TokenStream) -> TokenStream {
    let expr = parse_macro_input!(attr as Expr);
    expand(parse_macro_input!(item as ItemFn), None, expr)
        .unwrap_or_else(|e| e.into_compile_error().into())
}

struct Postcondition {
    result: Ident,
    expr: Expr,
}

impl Parse for Postcondition {
    fn parse(input: ParseStream<'_>) -> syn::Result<Self> {
        input.parse::<Token![|]>()?;
        let result = input.parse()?;
        input.parse::<Token![|]>()?;
        Ok(Self {
            result,
            expr: input.parse()?,
        })
    }
}

/// Check `|result| expression` on return. The binding borrows the return value.
#[proc_macro_attribute]
pub fn ensures(attr: TokenStream, item: TokenStream) -> TokenStream {
    let Postcondition { result, expr } = parse_macro_input!(attr as Postcondition);
    expand(parse_macro_input!(item as ItemFn), Some(result), expr)
        .unwrap_or_else(|e| e.into_compile_error().into())
}

fn expand(mut target: ItemFn, result: Option<Ident>, expr: Expr) -> syn::Result<TokenStream> {
    let sig = &target.sig;
    if !sig.generics.params.is_empty() || sig.asyncness.is_some() || sig.variadic.is_some() {
        return Err(Error::new_spanned(
            sig,
            "expected a non-generic, synchronous free function",
        ));
    }
    let mut inputs = sig.inputs.clone();
    for input in &mut inputs {
        let FnArg::Typed(arg) = input else {
            return Err(Error::new_spanned(input, "expected a free function"));
        };
        match arg.pat.as_mut() {
            Pat::Ident(pat) if pat.by_ref.is_none() && pat.subpat.is_none() => {
                pat.mutability = None;
            }
            Pat::Wild(_) => {}
            pat => return Err(Error::new_spanned(pat, "expected a simple parameter name")),
        }
    }
    let kind = if let Some(binding) = result {
        let ReturnType::Type(_, ty) = &sig.output else {
            return Err(Error::new_spanned(sig, "expected an explicit return type"));
        };
        inputs.push(parse_quote!(#binding: &#ty));
        format_ident!("rust_ensures")
    } else {
        if inputs.is_empty() {
            return Err(Error::new_spanned(
                sig,
                "a precondition needs at least one argument",
            ));
        }
        format_ident!("rust_requires")
    };
    // Earlier attributes on the same target have already expanded into tool attributes.
    let index = target
        .attrs
        .iter()
        .filter(|attr| attr.path().segments.last().is_some_and(|s| s.ident == kind))
        .count();
    let predicate = format_ident!("__rapx_{}_{}_{}", kind, sig.ident, index);
    target.attrs.push(parse_quote!(#[rapx::#kind(#predicate)]));
    Ok(quote! {
        #[allow(dead_code, unused_variables, non_snake_case)]
        fn #predicate(#inputs) -> bool { #expr }

        #target
    }
    .into())
}
