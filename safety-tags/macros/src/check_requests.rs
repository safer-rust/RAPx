//! Typed views for the property forms marked with `=> check` in the catalog.

use std::collections::BTreeMap;

use proc_macro2::TokenStream;
use quote::{format_ident, quote};
use syn::{
    Ident, LitInt, Result, Token, bracketed, parenthesized,
    parse::{Parse, ParseStream},
};

struct Parameter {
    name: Ident,
    role: Ident,
    default: Option<u64>,
    variadic: bool,
}

struct Form(Vec<Parameter>, Option<Ident>, Option<Ident>);

impl Parse for Form {
    fn parse(input: ParseStream<'_>) -> Result<Self> {
        let mut params = Vec::new();
        while !input.is_empty() {
            let name = input.parse()?;
            input.parse::<Token![:]>()?;
            let role = input.parse()?;
            let default = if input.peek(Token![=]) {
                input.parse::<Token![=]>()?;
                Some(input.parse::<LitInt>()?.base10_parse()?)
            } else {
                None
            };
            if !input.is_empty() {
                input.parse::<Token![,]>()?;
            }
            let variadic = input.peek(Token![...]);
            if variadic {
                input.parse::<Token![...]>()?;
                if !input.is_empty() || default.is_some() {
                    return Err(input.error("a variadic operand must be last and required"));
                }
            }
            params.push(Parameter {
                name,
                role,
                default,
                variadic,
            });
        }
        Ok(Self(params, None, None))
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum CheckMode {
    Basic,
    Forms,
    Extended,
}

struct Declaration {
    kind: Ident,
    forms: Vec<(TokenStream, Option<Ident>, Option<Ident>)>,
    mode: Option<CheckMode>,
    facts: Option<syn::Type>,
}

struct Catalog(Vec<Declaration>);

fn operand_binding(
    parameter: &Parameter,
    lowered: bool,
) -> Result<(Ident, TokenStream, TokenStream)> {
    let source_name = parameter.name.to_string();
    let field = format_ident!("{}", source_name.to_lowercase());
    let (field_type, getter) = match parameter.role.to_string().as_str() {
        "Target" if lowered => (
            quote!(&'a crate::ir::ContractExpr<T, D>),
            quote!(named.expr(#source_name)),
        ),
        "Target" => (
            quote!(&'a crate::ir::PropertyArg<T, D, R>),
            quote!(named.get(#source_name)),
        ),
        "Expr" if parameter.variadic => (
            quote!(&'a [crate::ir::NumericPredicate<T, D>]),
            quote!(named.predicates(#source_name)),
        ),
        "Expr" => (
            quote!(&'a crate::ir::ContractExpr<T, D>),
            quote!(named.expr(#source_name)),
        ),
        "Lifetime" => (
            quote!(LifetimeArg<'a, R>),
            quote!(named.lifetime(#source_name)),
        ),
        "Ty" => (quote!(T), quote!(named.ty(#source_name).copied())),
        "Bool" => (quote!(bool), quote!(named.boolean(#source_name))),
        "Ident" if parameter.variadic => (quote!(Vec<&'a str>), quote!(named.idents(#source_name))),
        "Ident" => (quote!(&'a str), quote!(named.ident(#source_name))),
        _ => {
            return Err(syn::Error::new(
                parameter.role.span(),
                "no typed check operand for this role",
            ));
        }
    };
    Ok((field, field_type, getter))
}

impl Parse for Catalog {
    fn parse(input: ParseStream<'_>) -> Result<Self> {
        let mut declarations = Vec::new();
        while !input.is_empty() {
            let kind = input.parse()?;
            let forms_input;
            bracketed!(forms_input in input);
            let mut forms = Vec::new();
            while !forms_input.is_empty() {
                let form_input;
                parenthesized!(form_input in forms_input);
                let tokens: TokenStream = form_input.parse()?;
                let lowering = if forms_input.peek(Token![=>]) {
                    forms_input.parse::<Token![=>]>()?;
                    Some(forms_input.parse::<Ident>()?)
                } else {
                    None
                };
                let view = if forms_input.peek(Token![as]) {
                    forms_input.parse::<Token![as]>()?;
                    Some(forms_input.parse::<Ident>()?)
                } else {
                    None
                };
                forms_input.parse::<Token![;]>()?;
                forms.push((tokens, lowering, view));
            }
            let mode = if input.peek(Token![=>]) {
                input.parse::<Token![=>]>()?;
                let mode: Ident = input.parse()?;
                Some(match mode.to_string().as_str() {
                    "check" => CheckMode::Basic,
                    "check_forms" => CheckMode::Forms,
                    "check_extended" => CheckMode::Extended,
                    _ => {
                        return Err(syn::Error::new(
                            mode.span(),
                            "expected `check`, `check_forms` or `check_extended`",
                        ));
                    }
                })
            } else {
                None
            };
            let facts = if mode == Some(CheckMode::Basic) && input.peek(syn::token::Paren) {
                let ty;
                parenthesized!(ty in input);
                Some(ty.parse()?)
            } else {
                None
            };
            input.parse::<Token![;]>()?;
            declarations.push(Declaration {
                kind,
                forms,
                mode,
                facts,
            });
        }
        Ok(Self(declarations))
    }
}

pub(super) fn expand(input: TokenStream) -> Result<TokenStream> {
    let catalog: Catalog = syn::parse2(input)?;
    let mut views = Vec::new();
    let mut variants = Vec::new();
    let mut routes = Vec::new();
    let mut host_methods = Vec::new();
    let mut basic_checks = Vec::new();
    let mut extended_checks = Vec::new();

    for declaration in catalog.0 {
        let Some(mode) = declaration.mode else {
            continue;
        };
        let kind = declaration.kind;
        let check_forms = mode == CheckMode::Forms;
        let forms: Vec<Form> = declaration
            .forms
            .into_iter()
            .map(|(tokens, lowering, view)| {
                let mut form: Form = syn::parse2(tokens)?;
                if let Some(name) = &lowering
                    && name != "index_access"
                {
                    return Err(syn::Error::new(name.span(), "unknown form lowering"));
                }
                if lowering.is_some()
                    && !matches!(form.0.as_slice(), [first, second]
                        if first.role == "Target" && second.role == "Expr")
                {
                    return Err(syn::Error::new(
                        form.0.first().map_or(kind.span(), |p| p.name.span()),
                        "index_access requires (slice: Target, index: Expr)",
                    ));
                }
                form.1 = lowering;
                form.2 = view;
                Ok(form)
            })
            .collect::<Result<_>>()?;
        let args_type = format_ident!("{}Args", kind);
        let evidence_type = format_ident!("{}Evidence", kind);
        let mut method_name = String::from("resolve");
        for ch in kind.to_string().chars() {
            if ch.is_uppercase() {
                method_name.push('_');
            }
            method_name.extend(ch.to_lowercase());
        }
        let method = format_ident!("{method_name}");
        let canonical = forms
            .iter()
            .max_by_key(|form| form.0.len())
            .ok_or_else(|| syn::Error::new(kind.span(), "checked property needs a form"))?;
        let divergent = forms.iter().any(|form| {
            form.0
                .iter()
                .any(|parameter| !canonical.0.iter().any(|known| known.name == parameter.name))
        });
        if check_forms && !divergent {
            return Err(syn::Error::new(
                kind.span(),
                "check_forms requires distinct parameter forms",
            ));
        }
        if divergent {
            let mut form_variants = Vec::new();
            let mut form_routes = Vec::new();
            for (index, form) in forms.iter().enumerate() {
                let unique_name = form.0.iter().find(|parameter| {
                    forms
                        .iter()
                        .filter(|other| other.0.iter().any(|p| p.name == parameter.name))
                        .count()
                        == 1
                });
                let variant_name = unique_name.map_or_else(
                    || {
                        if matches!(form.0.as_slice(), [only] if only.role == "Target") {
                            "Pointer".to_owned()
                        } else {
                            format!("Form{index}")
                        }
                    },
                    |parameter| {
                        parameter
                            .name
                            .to_string()
                            .split('_')
                            .map(|part| {
                                let mut chars = part.chars();
                                chars
                                    .next()
                                    .map(|first| {
                                        first.to_uppercase().collect::<String>() + chars.as_str()
                                    })
                                    .unwrap_or_default()
                            })
                            .collect()
                    },
                );
                let variant = form
                    .2
                    .clone()
                    .unwrap_or_else(|| format_ident!("{variant_name}"));
                if check_forms {
                    let mut suffix = String::new();
                    for ch in variant.to_string().chars() {
                        if ch.is_uppercase() {
                            suffix.push('_');
                        }
                        suffix.extend(ch.to_lowercase());
                    }
                    let form_method = format_ident!("{method_name}{suffix}");
                    let form_evidence = format_ident!("{}{}Evidence", kind, variant);
                    host_methods.push(quote! {
                        fn #form_method(&self, _args: &#args_type<'_, T, D, R>)
                            -> Option<#form_evidence<I>> {
                            None
                        }
                    });
                }
                let mut form_fields = Vec::new();
                let mut form_bindings = Vec::new();
                let mut form_initializers = Vec::new();
                for parameter in &form.0 {
                    let source_name = parameter.name.to_string();
                    let (field, field_type, getter) = operand_binding(parameter, form.1.is_some())?;
                    if parameter.default.is_some() {
                        form_fields.push(quote!(#field: Option<#field_type>));
                        form_bindings.push(quote!(let #field = #getter;));
                        let default_field = format_ident!("{}_default", field);
                        form_fields.push(quote!(#default_field: u64));
                        form_bindings
                            .push(quote!(let #default_field = named.default_expr(#source_name)?;));
                        form_initializers.push(quote!(#default_field));
                    } else {
                        form_fields.push(quote!(#field: #field_type));
                        form_bindings.push(quote!(let #field = #getter?;));
                    }
                    form_initializers.push(quote!(#field));
                }
                form_fields.push(quote!(__types: std::marker::PhantomData<(&'a T, &'a D, &'a R)>));
                form_initializers.push(quote!(__types: std::marker::PhantomData));
                form_variants.push(quote!(#variant { #(#form_fields,)* }));
                form_routes.push(quote! {
                    #index => {
                        #(#form_bindings)*
                        Some(Self::#variant { #(#form_initializers,)* })
                    }
                });
            }
            views.push(quote! {
                pub enum #args_type<'a, T, D, R> {
                    #(#form_variants,)*
                }

                impl<'a, T: Copy, D, R> #args_type<'a, T, D, R> {
                    pub fn from_property(property: &'a crate::ir::Property<T, D, R>) -> Option<Self> {
                        let spec = SPECS.iter().find(|spec| spec.kind == PropertyKind::#kind)?;
                        let named = spec.bind_args(property)?;
                        match named.form_index() {
                            #(#form_routes,)*
                            _ => None,
                        }
                    }
                }
            });
        } else {
            let mut fields = Vec::new();
            let mut bindings = Vec::new();
            let mut initializers = Vec::new();
            let mut names = BTreeMap::new();
            if !canonical.0.iter().any(|p| p.role == "Target") {
                fields.push(quote!(__types: std::marker::PhantomData<(&'a T, &'a D, &'a R)>));
                initializers.push(quote!(__types: std::marker::PhantomData));
            }

            for parameter in &canonical.0 {
                let source_name = parameter.name.to_string();
                if names.insert(source_name.clone(), ()).is_some() {
                    return Err(syn::Error::new(
                        parameter.name.span(),
                        "duplicate parameter",
                    ));
                }
                let (field, field_type, getter) = operand_binding(parameter, false)?;
                let mut optional = false;
                let mut declared_default = None;
                for form in &forms {
                    match form.0.iter().find(|p| p.name == parameter.name) {
                        Some(p) if p.role == parameter.role => {
                            if let Some(default) = p.default {
                                if declared_default.is_some_and(|old| old != default) {
                                    return Err(syn::Error::new(
                                        p.name.span(),
                                        "conflicting defaults",
                                    ));
                                }
                                declared_default = Some(default);
                                optional = true;
                            }
                        }
                        Some(p) => {
                            return Err(syn::Error::new(p.role.span(), "parameter changes role"));
                        }
                        None => optional = true,
                    }
                }
                if optional {
                    fields.push(quote!(pub #field: Option<#field_type>));
                    bindings.push(quote!(let #field = #getter;));
                } else {
                    fields.push(quote!(pub #field: #field_type));
                    bindings.push(quote!(let #field = #getter?;));
                }
                initializers.push(quote!(#field));
                if declared_default.is_some() {
                    let default_field = format_ident!("{}_default", field);
                    fields.push(quote!(pub #default_field: u64));
                    bindings.push(quote!(let #default_field = named.default_expr(#source_name)?;));
                    initializers.push(quote!(#default_field));
                }
            }
            for form in &forms {
                for parameter in &form.0 {
                    if !names.contains_key(&parameter.name.to_string()) {
                        return Err(syn::Error::new(
                            parameter.name.span(),
                            "parameter missing from longest form",
                        ));
                    }
                }
            }
            views.push(quote! {
            pub struct #args_type<'a, T, D, R> {
                #(#fields,)*
            }

            impl<'a, T: Copy, D, R> #args_type<'a, T, D, R> {
                pub fn from_property(property: &'a crate::ir::Property<T, D, R>) -> Option<Self> {
                    let spec = SPECS.iter().find(|spec| spec.kind == PropertyKind::#kind)?;
                    let named = spec.bind_args(property)?;
                    let _ = &named;
                    #(#bindings)*
                    Some(Self { #(#initializers,)* })
                }
            }
        });
        }
        variants.push(quote!(#kind(#args_type<'a, T, D, R>)));
        routes.push(quote! {
            PropertyKind::#kind => Some(Self::#kind(#args_type::from_property(property)?))
        });
        if let Some(facts) = declaration.facts {
            host_methods.push(quote! {
                fn #method(&self, _args: &#args_type<'_, T, D, R>) -> Option<#facts> {
                    None
                }
            });
            views.push(quote! {
                impl #kind {
                    /// Checked when the host has resolved the declared operands to facts.
                    pub fn check_with<L: crate::formula::Logic, T: Copy + Eq, D, R, H: CheckHost<T, D, R, L::Int>>(
                        logic: &L, host: &H, args: &#args_type<'_, T, D, R>,
                    ) -> Option<L::Bool>
                    where L::Bool: std::ops::Not<Output = L::Bool> {
                        let holds = args.check_facts(host.#method(args)?)?;
                        Some(if holds { logic.truth() } else { !logic.truth() })
                    }
                }
            });
        } else if !check_forms && !canonical.0.is_empty() {
            host_methods.push(quote! {
                fn #method(&self, _args: &#args_type<'_, T, D, R>) -> Option<#evidence_type<I>> {
                    None
                }
            });
        }
        let arm = quote!(Self::#kind(args) => #kind::check_with(logic, host, args));
        if mode == CheckMode::Extended {
            extended_checks.push(arm);
            basic_checks.push(quote!(Self::#kind(_) => None));
        } else {
            basic_checks.push(arm);
        }
    }

    Ok(quote! {
        #(#views)*

        /// Typed entry point for declared properties with a check protocol.
        pub enum CheckRequest<'a, T, D, R> {
            #(#variants,)*
        }

        /// Resolve source operands into the evidence required by each checked property.
        /// Unimplemented methods leave that property unknown.
        pub trait CheckHost<T, D, R, I> {
            #(#host_methods)*
        }

        impl<'a, T: Copy, D, R> CheckRequest<'a, T, D, R> {
            pub fn from_property(property: &'a crate::ir::Property<T, D, R>) -> Option<Self> {
                let crate::ir::Property::Atom(atom) = property else { return None };
                match atom.kind {
                    #(#routes,)*
                    _ => None,
                }
            }

            /// Evaluate with basic arithmetic. Checks marked `check_extended`
            /// return `None` without requesting evidence from the host.
            pub fn check_basic<L: crate::formula::Logic, H>(
                &self,
                logic: &L,
                host: &H,
            ) -> Option<L::Bool>
            where
                H: CheckHost<T, D, R, L::Int>,
                T: Eq,
                L::Bool: std::ops::Not<Output = L::Bool>,
            {
                match self {
                    #(#basic_checks,)*
                }
            }

            /// Evaluate all checks, including alignment and UTF-8 validity.
            pub fn check_with<L: crate::predicate::AddressLogic + crate::strings::ByteLogic, H>(
                &self,
                logic: &L,
                host: &H,
            ) -> Option<L::Bool>
            where
                H: CheckHost<T, D, R, L::Int>,
                T: Eq,
                L::Bool: Clone + std::ops::Not<Output = L::Bool>,
            {
                match self {
                    #(#extended_checks,)*
                    _ => self.check_basic(logic, host),
                }
            }
        }
    })
}
