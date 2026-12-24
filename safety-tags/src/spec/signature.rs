//! Resolve positional signatures before the verifier binds operands.
use super::{PropertyKind, SPECS};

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

/// How the host binds the operands of a selected signature.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Binding {
    Direct,
    SliceIndex,
    /// Resolve each type operand as a slice element.
    SliceElement,
    /// The final parameter occurs one or more times.
    RepeatLast,
    /// Insert the element count before the named allocator.
    DefaultCount(u64),
}

pub struct PropertySpec {
    /// Tag name as written in contracts (e.g. `"Allocated"`).
    pub tag: &'static str,
    /// The `PropertyKind` this tag resolves to.
    pub kind: PropertyKind,
    /// Accepted argument shapes (authoritative for positional builds only).
    pub forms: &'static [&'static [ArgKind]],
    /// Default contract kind (`Precond` / `Hazard` / `Option_`).
    pub contract_kind: ContractKind,
    /// Explanation template with `{0}`, `{1}`, `{2}` placeholders.
    pub meaning: &'static str,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum FormError {
    NoMatch,
    Ambiguous,
}

impl PropertySpec {
    /// Expand a declaration to the actual argument roles without allocating.
    /// A variadic signature includes its first required occurrence.
    pub fn roles(
        &self,
        form: &'static [ArgKind],
        arity: usize,
    ) -> Option<impl Iterator<Item = ArgKind>> {
        let extra = arity.checked_sub(form.len())?;
        if extra != 0 && (form.is_empty() || self.kind.binding(form) != Binding::RepeatLast) {
            return None;
        }
        // Zero-argument calls have an empty iterator.
        let last = form.len().saturating_sub(1);
        Some((0..arity).map(move |index| form[index.min(last)]))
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
            if role == Expr && matches!(&args[i], syn::Expr::Assign(_)) {
                return false;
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
                PropertyKind::Allocated => match arg {
                    syn::Expr::Assign(a) => role == Ident
                        && matches!(&*a.left, syn::Expr::Path(p) if p.path.is_ident("allocator"))
                        && matches!(&*a.right, syn::Expr::Path(p) if p.path.get_ident().is_some()),
                    _ => role == Expr,
                },
                _ => accepts(arg, role),
            }
        })
    }

    /// Select a unique signature using the roles accepted by each actual argument.
    /// The order of declarations never breaks a tie. The result is the declared
    /// signature. Use [Self::roles] to bind every argument of a variadic call.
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

pub fn find_spec(name: &str) -> Option<&'static PropertySpec> {
    SPECS.iter().find(|s| s.tag == name)
}

/// The first tag name that maps to `kind` (the inverse of [`find_spec`]).
pub fn tag_name_for_kind(kind: PropertyKind) -> Option<&'static str> {
    SPECS.iter().find(|s| s.kind == kind).map(|s| s.tag)
}
