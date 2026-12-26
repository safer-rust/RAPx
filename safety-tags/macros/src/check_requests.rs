//! Typed views for the property forms marked with `=> check` in the catalog.

use std::collections::BTreeMap;

use proc_macro2::TokenStream;
use quote::{format_ident, quote};
use syn::{
    Ident, Lit, Result, Token, bracketed, parenthesized,
    parse::{Parse, ParseStream},
};

struct Parameter {
    name: Ident,
    role: Ident,
    default: Option<Lit>,
    variadic: bool,
}

struct Form {
    params: Vec<Parameter>,
    lowered: bool,
    evidence: Option<syn::Type>,
}

impl Parse for Form {
    fn parse(input: ParseStream<'_>) -> Result<Self> {
        let operands;
        parenthesized!(operands in input);
        let mut params = Vec::new();
        while !operands.is_empty() {
            let name = operands.parse()?;
            operands.parse::<Token![:]>()?;
            let role = operands.parse()?;
            let default = if operands.peek(Token![=]) {
                operands.parse::<Token![=]>()?;
                Some(operands.parse::<Lit>()?)
            } else {
                None
            };
            if !operands.is_empty() {
                operands.parse::<Token![,]>()?;
            }
            let variadic = operands.peek(Token![...]);
            if variadic {
                operands.parse::<Token![...]>()?;
                if !operands.is_empty() || default.is_some() {
                    return Err(operands.error("a variadic operand must be last and required"));
                }
            }
            params.push(Parameter {
                name,
                role,
                default,
                variadic,
            });
        }
        let lowered = input.peek(syn::token::Bracket);
        if lowered {
            let lowering;
            bracketed!(lowering in input);
            let name: Ident = lowering.parse()?;
            if name != "index_access" || !lowering.is_empty() {
                return Err(lowering.error("expected index_access"));
            }
            if !matches!(params.as_slice(), [first, second]
                if first.role == "Target" && second.role == "Expr")
            {
                return Err(syn::Error::new(
                    name.span(),
                    "index_access requires (slice: Target, index: Expr)",
                ));
            }
        }
        parse_check(input)?;
        let evidence = if input.peek(syn::token::Paren) {
            let args;
            parenthesized!(args in input);
            let ty = args.parse()?;
            if !args.is_empty() {
                return Err(args.error("unexpected check argument"));
            }
            Some(ty)
        } else if params.is_empty() {
            None
        } else {
            return Err(input.error("check requires an explicit evidence type"));
        };
        input.parse::<Token![;]>()?;
        Ok(Self {
            params,
            lowered,
            evidence,
        })
    }
}

mod keyword {
    syn::custom_keyword!(concrete_checks);
}

struct Declaration {
    kind: Ident,
    forms: Vec<Form>,
}

struct Catalog {
    concrete_checks: std::collections::BTreeSet<Ident>,
    declarations: Vec<Declaration>,
}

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

fn evidence_variant(kind: &Ident, evidence: &syn::Type) -> Result<Option<Ident>> {
    let mut ty = evidence;
    while let syn::Type::Group(group) = ty {
        ty = &group.elem;
    }
    let syn::Type::Path(path) = ty else {
        return Err(syn::Error::new_spanned(
            ty,
            "expected a named evidence type",
        ));
    };
    let ident = &path.path.segments.last().unwrap().ident;
    let name = ident.to_string();
    let variant = name
        .strip_prefix(&kind.to_string())
        .and_then(|s| s.strip_suffix("Evidence"))
        .ok_or_else(|| {
            syn::Error::new(ident.span(), format!("expected {kind}<Variant>Evidence"))
        })?;
    if variant.is_empty() {
        return Ok(None);
    }
    syn::parse_str(variant)
        .map(Some)
        .map_err(|_| syn::Error::new(ident.span(), "invalid variant name in evidence type"))
}

fn parse_check(input: ParseStream<'_>) -> Result<()> {
    input.parse::<Token![=>]>()?;
    let name: Ident = input.parse()?;
    if name != "check" {
        return Err(syn::Error::new(name.span(), "expected check"));
    }
    Ok(())
}

impl Parse for Catalog {
    fn parse(input: ParseStream<'_>) -> Result<Self> {
        input.parse::<keyword::concrete_checks>()?;
        let checks;
        bracketed!(checks in input);
        let concrete_checks = checks
            .parse_terminated(Ident::parse, Token![,])?
            .into_iter()
            .collect();
        input.parse::<Token![;]>()?;
        let mut declarations = Vec::new();
        while !input.is_empty() {
            let kind: Ident = input.parse()?;
            let forms_input;
            bracketed!(forms_input in input);
            let mut forms = Vec::new();
            while !forms_input.is_empty() {
                forms.push(forms_input.parse::<Form>()?);
            }
            input.parse::<Token![;]>()?;
            if !forms.is_empty() {
                declarations.push(Declaration { kind, forms });
            }
        }
        Ok(Self {
            concrete_checks,
            declarations,
        })
    }
}

fn resolver(name: &Ident) -> Ident {
    let mut method = String::from("resolve");
    for ch in name.to_string().chars() {
        if ch.is_uppercase() {
            method.push('_');
        }
        method.extend(ch.to_lowercase());
    }
    format_ident!("{method}")
}

pub(super) fn expand(input: TokenStream) -> Result<TokenStream> {
    let mut catalog: Catalog = syn::parse2(input)?;
    let mut views = Vec::new();
    let mut variants = Vec::new();
    let mut routes = Vec::new();
    let mut host_methods = Vec::new();
    let mut checks = Vec::new();

    for Declaration { kind, forms } in catalog.declarations {
        let concrete_checks = catalog.concrete_checks.remove(&kind);
        let args_type = format_ident!("{}Args", kind);
        let mut groups = BTreeMap::<_, Vec<_>>::new();
        for (index, form) in forms.iter().enumerate() {
            let variant = match &form.evidence {
                Some(ty) => evidence_variant(&kind, ty)?,
                None => None,
            };
            groups.entry(variant).or_default().push((index, form));
        }
        let named_views = !groups.contains_key(&None);
        if !named_views && groups.len() > 1 {
            return Err(syn::Error::new(
                kind.span(),
                "each overload needs a variant in its evidence name",
            ));
        }
        let mut form_variants = Vec::new();
        let mut form_routes = Vec::new();
        let mut concrete_routes = Vec::new();
        for (view, group) in groups {
            let view = view.as_ref();
            let name = match view {
                Some(view) => format_ident!("{kind}{view}"),
                None => kind.clone(),
            };
            let view_type = format_ident!("{name}Args");
            let method = resolver(&name);
            let forms: Vec<_> = group.iter().map(|(_, form)| *form).collect();
            let canonical = forms.iter().max_by_key(|form| form.params.len()).unwrap();
            let evidence = &canonical.evidence;
            if forms
                .iter()
                .any(|form| form.evidence != *evidence || form.lowered != canonical.lowered)
            {
                return Err(syn::Error::new(
                    name.span(),
                    "a shared view requires the same evidence and lowering",
                ));
            }
            if let Some(evidence) = evidence {
                host_methods.push(quote! {
                    fn #method(&self, _args: &#view_type<'_, T, D, R>) -> Option<#evidence> {
                        None
                    }
                });
            }
            if let Some(view) = view {
                form_variants.push(quote!(#view(#view_type<'a, T, D, R>)));
                concrete_routes.push(quote!(#args_type::#view(form) => host.#method(form)?));
            }
            let mut fields = Vec::new();
            let mut bindings = Vec::new();
            let mut initializers = Vec::new();
            let mut names = BTreeMap::new();
            if canonical.lowered || !canonical.params.iter().any(|p| p.role == "Target") {
                fields.push(quote!(__types: std::marker::PhantomData<(&'a T, &'a D, &'a R)>));
                initializers.push(quote!(__types: std::marker::PhantomData));
            }

            for parameter in &canonical.params {
                let source_name = parameter.name.to_string();
                if names.insert(source_name.clone(), ()).is_some() {
                    return Err(syn::Error::new(
                        parameter.name.span(),
                        "duplicate parameter",
                    ));
                }
                let (field, field_type, getter) = operand_binding(parameter, canonical.lowered)?;
                let mut optional = false;
                let mut declared_default = None;
                for form in &forms {
                    match form.params.iter().find(|p| p.name == parameter.name) {
                        Some(p) if p.role == parameter.role => {
                            if let Some(default) = &p.default {
                                if declared_default.is_some_and(|old| old != default) {
                                    return Err(syn::Error::new(
                                        p.name.span(),
                                        "conflicting defaults",
                                    ));
                                }
                                declared_default = Some(default);
                                optional |= matches!(default, Lit::Int(_));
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
                if matches!(declared_default, Some(Lit::Int(_))) {
                    let default_field = format_ident!("{}_default", field);
                    fields.push(quote!(pub #default_field: u64));
                    bindings.push(quote!(let #default_field = named.default_expr(#source_name)?;));
                    initializers.push(quote!(#default_field));
                }
            }
            for form in &forms {
                for parameter in &form.params {
                    if !names.contains_key(&parameter.name.to_string()) {
                        return Err(syn::Error::new(
                            parameter.name.span(),
                            "parameter missing from longest form",
                        ));
                    }
                }
            }
            views.push(quote! {
                pub struct #view_type<'a, T, D, R> {
                    #(#fields,)*
                }
            });
            let indexes = group.iter().map(|(index, _)| index);
            let value = quote!(#view_type { #(#initializers,)* });
            let result = match view {
                Some(view) => quote!(Self::#view(#value)),
                None => value,
            };
            form_routes.push(quote! {
                #(#indexes)|* => {
                    #(#bindings)*
                    Some(#result)
                }
            });
        }
        if named_views {
            views.push(quote! {
                pub enum #args_type<'a, T, D, R> {
                    #(#form_variants,)*
                }
            });
        }
        views.push(quote! {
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
        variants.push(quote!(#kind(#args_type<'a, T, D, R>)));
        routes.push(quote! {
            PropertyKind::#kind => Some(Self::#kind(#args_type::from_property(property)?))
        });
        if concrete_checks {
            let resolve = if named_views {
                quote!(match args { #(#concrete_routes,)* })
            } else {
                let method = resolver(&kind);
                quote!(host.#method(args)?)
            };
            views.push(quote! {
                impl #kind {
                    /// Checked when the host has resolved the declared operands to evidence.
                    pub fn check_with<L: crate::formula::Logic, T: Copy + Eq, D, R, H: CheckHost<T, D, R, L::Int>>(
                        logic: &L, host: &H, args: &#args_type<'_, T, D, R>,
                    ) -> Option<L::Bool>
                    where L::Bool: std::ops::Not<Output = L::Bool> {
                        let holds = args.check_evidence(#resolve)?;
                        Some(if holds { logic.truth() } else { !logic.truth() })
                    }
                }
            });
        }
        checks.push(quote!(Self::#kind(args) => #kind::check_with(logic, host, args)));
    }

    if let Some(tag) = catalog.concrete_checks.first() {
        return Err(syn::Error::new(tag.span(), "unknown checked property"));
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

            /// Returns `None` if evidence or a required logic operation is unavailable.
            pub fn check_with<L: crate::formula::Logic, H>(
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
                    #(#checks,)*
                }
            }
        }
    })
}
