//! Lower the built-in catalog to the same IR used for user compounds.
use proc_macro2::TokenStream;
use quote::{ToTokens, quote};
use syn::{
    Expr, Ident, Result, Token,
    parse::{ParseStream, Parser},
};

pub fn catalog(source: TokenStream) -> Result<TokenStream> {
    let text = source.to_string();
    let specs = (|input: ParseStream| {
        let mut specs = Vec::new();
        let mut names = std::collections::HashSet::new();
        while !input.is_empty() {
            let attrs = input.call(syn::Attribute::parse_outer)?;
            let mut docs = Vec::new();
            for attr in &attrs {
                if attr.path().is_ident("doc")
                    && let syn::Meta::NameValue(meta) = &attr.meta
                    && let Expr::Lit(lit) = &meta.value
                    && let syn::Lit::Str(s) = &lit.lit
                {
                    docs.push(s.value().trim().to_owned());
                } else {
                    return Err(syn::Error::new_spanned(attr, "expected documentation"));
                }
            }
            let name: Ident = input.parse()?;
            if !names.insert(name.to_string()) {
                return Err(syn::Error::new(name.span(), "duplicate compound tag"));
            }
            let args;
            syn::parenthesized!(args in input);
            let mut params = Vec::new();
            let mut roles = Vec::new();
            let mut required = 0;
            while !args.is_empty() {
                let param: Ident = args.parse()?;
                if params.contains(&param) {
                    return Err(syn::Error::new(param.span(), "duplicate parameter"));
                }
                args.parse::<Token![:]>()?;
                let role: Ident = args.parse()?;
                if !matches!(role.to_string().as_str(), "Ptr" | "Ty" | "Expr" | "Ident") {
                    return Err(syn::Error::new(
                        role.span(),
                        "unknown compound argument role",
                    ));
                }
                if args.parse::<Option<Token![?]>>()?.is_none() {
                    if required != params.len() {
                        return Err(syn::Error::new(
                            param.span(),
                            "required parameter after optional parameter",
                        ));
                    }
                    required += 1;
                }
                params.push(param);
                roles.push(role);
                if !args.is_empty() {
                    args.parse::<Token![,]>()?;
                }
            }
            let block;
            syn::braced!(block in input);
            let body = compile(&block.parse::<Expr>()?, &params)?;
            if !block.is_empty() {
                return Err(block.error("expected a single predicate"));
            }
            specs.push(quote! {
                CompoundSpec {
                    name: stringify!(#name).into(),
                    params: vec![#(stringify!(#params).into()),*],
                    param_tys: vec![#(stringify!(#roles).into()),*],
                    required: #required,
                    doc: vec![#(#docs.into()),*],
                    body: #body,
                }
            });
        }
        Ok(specs)
    })
    .parse2(source)?;
    Ok(quote! {
        /// Built-in source for tools that inspect the contract language.
        pub const STD_PROPERTIES: &str = #text;
        pub(crate) fn definitions() -> Vec<crate::compound::CompoundSpec> {
            use crate::compound::{CompoundSpec, CompoundBody, CompoundArg};
            vec![#(#specs),*]
        }
    })
}

fn compile(expr: &Expr, params: &[Ident]) -> Result<TokenStream> {
    match expr {
        Expr::Paren(p) => compile(&p.expr, params),
        Expr::Binary(b) if matches!(b.op, syn::BinOp::And(_) | syn::BinOp::Or(_)) => {
            let and = matches!(b.op, syn::BinOp::And(_));
            let left = compile(&b.left, params)?;
            let right = compile(&b.right, params)?;
            Ok(quote!(CompoundBody::binary(#and, #left, #right)))
        }
        Expr::Call(call) => {
            let Expr::Path(path) = &*call.func else {
                return Err(syn::Error::new_spanned(expr, "expected a tag name"));
            };
            let tag = path.path.require_ident()?;
            let args = call.args.iter().map(|arg| {
                if let Expr::Path(p) = arg
                    && let Some(i) = params.iter().position(|id| p.path.is_ident(id))
                {
                    return quote!(CompoundArg::Param(#i));
                }
                let text = arg.to_token_stream().to_string();
                quote!(CompoundArg::Lit(#text.into()))
            });
            Ok(quote!(CompoundBody::Call {
                tag: stringify!(#tag).into(),
                args: vec![#(#args),*]
            }))
        }
        _ => Err(syn::Error::new_spanned(
            expr,
            "expected tag calls joined by && or ||",
        )),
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
                quote!(A(p: Ptr) { Null(p) + NonNull(p) }),
                "expected tag calls joined by && or ||",
            ),
        ] {
            assert_eq!(catalog(input).unwrap_err().to_string(), diagnostic);
        }
    }
}
