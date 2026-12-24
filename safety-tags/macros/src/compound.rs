//! Emit registry entries from the shared contract grammar.
use proc_macro2::TokenStream;
use quote::quote;
use safety_tags_syntax::{CompoundArg, CompoundBody, Declaration, Head};
use syn::{
    Result,
    parse::{ParseStream, Parser},
};

pub fn declarations(source: TokenStream) -> Result<Vec<Declaration<Head>>> {
    (|input: ParseStream| safety_tags_syntax::parse(input, Ok)).parse2(source)
}

pub fn catalog(source: TokenStream) -> Result<TokenStream> {
    let text = source.to_string();
    let specs = declarations(source)?.into_iter().map(|d| {
        let Declaration {
            name,
            params,
            param_tys,
            required,
            doc,
            body,
        } = d;
        let body = emit(body);
        quote! {
            CompoundSpec {
                name: #name.into(),
                params: vec![#(#params.into()),*],
                param_tys: vec![#(#param_tys.into()),*],
                required: #required,
                doc: vec![#(#doc.into()),*],
                body: #body,
            }
        }
    });
    Ok(quote! {
        /// Built-in source for tools that inspect the contract language.
        pub const STD_PROPERTIES: &str = #text;
        pub(crate) fn definitions() -> Vec<crate::compound::CompoundSpec> {
            use crate::compound::{CompoundSpec, CompoundBody, CompoundArg};
            vec![#(#specs),*]
        }
    })
}

fn emit(body: CompoundBody<Head>) -> TokenStream {
    match body {
        CompoundBody::And(parts) => {
            let parts = parts.into_iter().map(emit);
            quote!(CompoundBody::And(vec![#(#parts),*]))
        }
        CompoundBody::Or(parts) => {
            let parts = parts.into_iter().map(emit);
            quote!(CompoundBody::Or(vec![#(#parts),*]))
        }
        CompoundBody::Call { tag, args } => {
            let tag = match tag {
                Head::Tag(tag) => quote!(#tag),
                Head::Address {
                    aligned,
                    equal,
                    value,
                    ..
                } => quote!(
                    const {
                        match crate::syntax::address_tag(#aligned, #equal, #value) {
                            Ok(tag) => tag,
                            Err(message) => panic!("{}", message),
                        }
                    }
                ),
            };
            let args = args.into_iter().map(|arg| match arg {
                CompoundArg::Param(i) => quote!(CompoundArg::Param(#i)),
                CompoundArg::Lit(text) => quote!(CompoundArg::Lit(#text.into())),
            });
            quote!(CompoundBody::Call { tag: #tag.into(), args: vec![#(#args),*] })
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn rejects_invalid_declarations() {
        for (input, diagnostic) in [
            (
                quote!(A(p: Ptr) { Null(p) } A(p: Ptr) { NonNull(p) }),
                "duplicate compound tag",
            ),
            (quote!(A(p: Ptr, p: Ty) { Null(p) }), "duplicate parameter"),
            (
                quote!(A(p: Unknown) { Null(p) }),
                "unknown compound argument role",
            ),
            (
                quote!(A(p: Ptr?, t: Ty) { Typed(p, t) }),
                "required parameter after optional parameter",
            ),
            (
                quote!(A(p: Ptr) { mem(p) }),
                "expected a predicate, found a value operation",
            ),
            (
                quote!(A(p: Ptr) { Null(p) + NonNull(p) }),
                "expected a tag or comparison",
            ),
        ] {
            assert_eq!(catalog(input).unwrap_err().to_string(), diagnostic);
        }
    }
}
