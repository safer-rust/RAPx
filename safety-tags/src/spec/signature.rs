//! Resolve positional signatures before the verifier binds operands.
use super::{PropertyKind, SPECS};
use crate::ir::{ContractExpr, Property, PropertyArg};

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum ContractKind {
    Precond,
    Hazard,
    Option_,
    Postcond,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ArgKind {
    Target,
    Ty,
    Expr,
    Ident,
    Lifetime,
    Bool(&'static str),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum FormLowering {
    IndexAccess,
}

/// Accept a boolean literal or a named flag matching the declared parameter.
pub fn bool_arg(name: &str, expr: &syn::Expr) -> Option<bool> {
    let value = match expr {
        syn::Expr::Assign(a) if matches!(&*a.left, syn::Expr::Path(p) if p.path.is_ident(name)) => {
            &*a.right
        }
        _ => expr,
    };
    match value {
        syn::Expr::Lit(syn::ExprLit {
            lit: syn::Lit::Bool(b),
            ..
        }) => Some(b.value),
        _ => None,
    }
}

#[derive(Clone, Copy)]
pub(crate) enum DefaultArg {
    Expr(u64),
    Bool(bool),
}

impl PropertyKind {
    pub(crate) fn default_expr(self, form: &[ArgKind]) -> Option<(usize, u64)> {
        let (index, DefaultArg::Expr(value)) = self.default_arg(form)? else {
            return None;
        };
        Some((index, value))
    }
}

pub struct PropertySpec {
    /// Tag name as written in contracts (e.g. `"Allocated"`).
    pub tag: &'static str,
    /// The `PropertyKind` this tag resolves to.
    pub kind: PropertyKind,
    /// Accepted argument shapes (authoritative for positional builds only).
    pub forms: &'static [&'static [ArgKind]],
    /// Source names for each argument in the corresponding form.
    pub parameter_names: &'static [&'static [&'static str]],
    /// IR encoding used by a form that combines source operands.
    pub lowerings: &'static [Option<FormLowering>],
    /// Default contract kind for all overloads.
    pub contract_kind: ContractKind,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum FormError {
    NoMatch,
    Ambiguous,
}

impl PropertySpec {
    /// Default for a named operand, shared across overloads that declare it.
    pub fn default_for(&self, name: &str) -> Option<u64> {
        self.forms.iter().enumerate().find_map(|(i, form)| {
            let (index, value) = self.kind.default_expr(form)?;
            (self.parameter_names[i].get(index).copied() == Some(name)).then_some(value)
        })
    }

    /// Boolean default declared for a named flag.
    pub fn default_bool(&self, name: &str) -> Option<bool> {
        self.forms
            .iter()
            .find_map(|form| self.bool_default_for_form(form, name))
    }

    fn bool_default_for_form(&self, form: &[ArgKind], name: &str) -> Option<bool> {
        let (index, DefaultArg::Bool(value)) = self.kind.default_arg(form)? else {
            return None;
        };
        matches!(form[index], ArgKind::Bool(flag) if flag == name).then_some(value)
    }

    /// Bind an atomic IR property to the parameter names in its declaration.
    pub fn bind_args<'a, T, D, R>(
        &'static self,
        property: &'a Property<T, D, R>,
    ) -> Option<NamedPropertyArgs<'a, T, D, R>> {
        let Property::Atom(atom) = property else {
            return None;
        };
        if atom.kind != self.kind {
            return None;
        }
        let accepts_form = |index: usize, form: &&'static [ArgKind]| {
            if self.lowerings[index] == Some(FormLowering::IndexAccess) {
                return matches!(atom.args.as_slice(), [arg]
                    if matches!(arg.expr(), Some(ContractExpr::IndexAccess { .. })));
            }
            if self.kind == PropertyKind::ValidNum {
                return matches!(atom.args.as_slice(), [PropertyArg::Predicates(items)] if !items.is_empty());
            }
            self.roles(form, atom.args.len())
                .is_some_and(|roles| roles.zip(&atom.args).all(|(role, arg)| role.accepts(arg)))
        };
        let form_index = match atom.declared_form {
            Some(index)
                if self
                    .forms
                    .get(index)
                    .is_some_and(|form| accepts_form(index, form)) =>
            {
                index
            }
            Some(_) => return None,
            None => {
                let mut matches = self
                    .forms
                    .iter()
                    .enumerate()
                    .filter(|(i, form)| accepts_form(*i, form));
                let (index, _) = matches.next()?;
                if matches.next().is_some() {
                    return None;
                }
                index
            }
        };
        Some(NamedPropertyArgs {
            spec: self,
            form_index,
            args: &atom.args,
        })
    }

    /// Expand a declaration to the actual argument roles without allocating.
    /// A variadic signature includes its first required occurrence.
    pub fn roles(
        &self,
        form: &'static [ArgKind],
        arity: usize,
    ) -> Option<impl Iterator<Item = ArgKind>> {
        if arity > form.len() && !self.kind.is_variadic(form) {
            return None;
        }
        let skip = if arity < form.len() {
            if arity + 1 != form.len() {
                return None;
            }
            self.kind.default_arg(form)?.0
        } else {
            arity
        };
        let last = form.len().saturating_sub(1);
        Some((0..arity).map(move |i| form[(i + usize::from(i >= skip)).min(last)]))
    }

    pub fn accepts_arity(&self, arity: usize) -> bool {
        self.forms.iter().any(|f| self.roles(f, arity).is_some())
    }

    /// Disambiguate positional calls before binding operands. Fixed roles are
    /// validated by the binder. The host supplies type and value name resolution.
    pub fn select_call(
        &self,
        args: &[syn::Expr],
        mut accepts: impl FnMut(&syn::Expr, ArgKind) -> bool,
    ) -> Result<&'static [ArgKind], FormError> {
        use ArgKind::{Expr, Ident};
        self.select_form(args.len(), |i, role| {
            if role == ArgKind::Lifetime {
                return matches!(&args[i], syn::Expr::Path(p) if p.qself.is_none() && p.path.get_ident().is_some());
            }
            if let ArgKind::Bool(name) = role {
                return bool_arg(name, &args[i]).is_some();
            }
            if let syn::Expr::Assign(a) = &args[i] {
                return self.kind == PropertyKind::Allocated && role == Ident
                    && matches!(&*a.left, syn::Expr::Path(p) if p.path.is_ident("allocator"))
                    && matches!(&*a.right, syn::Expr::Path(p) if p.path.get_ident().is_some());
            }
            if !self.forms.iter().any(|f| {
                self.roles(f, args.len()).is_some_and(|mut roles| roles.nth(i) != Some(role))
            }) {
                return true;
            }
            let arg = &args[i];
            match self.kind {
                PropertyKind::Size => {
                    let keyword = matches!(arg, syn::Expr::Path(path)
                        if path.path.is_ident("sized") || path.path.is_ident("unsized"));
                    role == if keyword { Ident } else { Expr }
                }
                PropertyKind::Allocated => role == Expr,
                _ => accepts(arg, role),
            }
        })
    }

    /// Select a unique signature using the roles accepted by each actual argument.
    /// The order of declarations never breaks a tie. The result is the declared
    /// signature. Use [Self::roles] to bind every argument of a call with defaults or variadic operands.
    pub fn select_form(
        &self,
        arity: usize,
        mut accepts: impl FnMut(usize, ArgKind) -> bool,
    ) -> Result<&'static [ArgKind], FormError> {
        let mut matches = self.forms.iter().copied().filter(|form| {
            self.roles(form, arity)
                .is_some_and(|roles| roles.enumerate().all(|(i, role)| accepts(i, role)))
        });
        let form = matches.next().ok_or(FormError::NoMatch)?;
        if matches.next().is_some() {
            return Err(FormError::Ambiguous);
        }
        Ok(form)
    }
}

impl ArgKind {
    fn accepts<T, D, R>(self, arg: &PropertyArg<T, D, R>) -> bool {
        match self {
            Self::Target | Self::Expr => arg.expr().is_some(),
            Self::Ty => matches!(arg, PropertyArg::Ty(_)),
            Self::Ident => matches!(arg, PropertyArg::Ident(_)),
            Self::Lifetime => matches!(arg, PropertyArg::Region(_) | PropertyArg::Ident(_)),
            Self::Bool(name) => matches!(arg, PropertyArg::Bool(actual, _) if *actual == name),
        }
    }
}

/// A lifetime name may remain unresolved until the host binds the call.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum LifetimeArg<'a, R> {
    Region(&'a R),
    Named(&'a str),
}

/// Declaration names paired with the resolved operands of one atomic property.
pub struct NamedPropertyArgs<'a, T, D, R> {
    spec: &'static PropertySpec,
    form_index: usize,
    args: &'a [PropertyArg<T, D, R>],
}

impl<'a, T, D, R> NamedPropertyArgs<'a, T, D, R> {
    pub fn form_index(&self) -> usize {
        self.form_index
    }

    pub fn get(&self, name: &str) -> Option<&'a PropertyArg<T, D, R>> {
        if self.spec.lowerings[self.form_index].is_some() {
            return None;
        }
        let form = self.spec.forms[self.form_index];
        let names = self.spec.parameter_names[self.form_index];
        let index = names.iter().position(|candidate| *candidate == name)?;
        let index = if self.args.len() < form.len() {
            let (omitted, _) = self.spec.kind.default_arg(form)?;
            if index == omitted {
                return None;
            }
            index - usize::from(index > omitted)
        } else {
            index
        };
        self.args.get(index)
    }

    pub fn expr(&self, name: &str) -> Option<&'a ContractExpr<T, D>> {
        if self.spec.lowerings[self.form_index] == Some(FormLowering::IndexAccess) {
            let [arg] = self.args else { return None };
            let ContractExpr::IndexAccess { slice, index } = arg.expr()? else {
                return None;
            };
            let names = self.spec.parameter_names[self.form_index];
            return match names.iter().position(|candidate| *candidate == name)? {
                0 => Some(slice),
                1 => Some(index),
                _ => None,
            };
        }
        self.get(name)?.expr()
    }

    pub fn ty(&self, name: &str) -> Option<&'a T> {
        match self.get(name)? {
            PropertyArg::Ty(ty) => Some(ty),
            _ => None,
        }
    }

    pub fn boolean(&self, name: &str) -> Option<bool> {
        match self.get(name) {
            Some(PropertyArg::Bool(_, value)) => Some(*value),
            None => self
                .spec
                .bool_default_for_form(self.spec.forms[self.form_index], name),
            _ => None,
        }
    }

    pub fn predicates(&self, name: &str) -> Option<&'a [crate::ir::NumericPredicate<T, D>]> {
        match self.get(name)? {
            PropertyArg::Predicates(items) => Some(items),
            _ => None,
        }
    }

    pub fn idents(&self, name: &str) -> Option<Vec<&'a str>> {
        let form = self.spec.forms[self.form_index];
        if !self.spec.kind.is_variadic(form)
            || self.spec.parameter_names[self.form_index].last().copied()? != name
        {
            return None;
        }
        self.args
            .get(form.len().checked_sub(1)?..)?
            .iter()
            .map(|arg| match arg {
                PropertyArg::Ident(value) => Some(value.as_str()),
                _ => None,
            })
            .collect()
    }

    pub fn lifetime(&self, name: &str) -> Option<LifetimeArg<'a, R>> {
        match self.get(name)? {
            PropertyArg::Region(region) => Some(LifetimeArg::Region(region)),
            PropertyArg::Ident(name) => Some(LifetimeArg::Named(name)),
            _ => None,
        }
    }

    pub fn ident(&self, name: &str) -> Option<&'a str> {
        match self.get(name)? {
            PropertyArg::Ident(value) => Some(value),
            _ => None,
        }
    }

    pub fn default_expr(&self, name: &str) -> Option<u64> {
        self.spec.default_for(name)
    }
}

// Standard library JSON still names missing contracts explicitly.
static UNRESOLVED: PropertySpec = PropertySpec {
    tag: "TobeSpecified",
    kind: PropertyKind::Unknown,
    forms: &[],
    parameter_names: &[],
    lowerings: &[],
    contract_kind: ContractKind::Precond,
};

fn lookup_specs() -> impl Iterator<Item = &'static PropertySpec> {
    SPECS.iter().chain(std::iter::once(&UNRESOLVED))
}

pub fn find_spec(name: &str) -> Option<&'static PropertySpec> {
    lookup_specs().find(|s| s.tag == name)
}

/// The first tag name that maps to `kind` (the inverse of [`find_spec`]).
pub fn tag_name_for_kind(kind: PropertyKind) -> Option<&'static str> {
    lookup_specs().find(|s| s.kind == kind).map(|s| s.tag)
}
