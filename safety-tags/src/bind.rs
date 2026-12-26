//! Bind expressions and calls with type and name resolution supplied by a host.
pub mod expand;
pub mod invariants;
pub mod loops;

use crate::{
    PropertyKind,
    expression::{self, Term},
    ir::{ContractExpr, ContractPlace, NumericPredicate, PlaceBase, Property, PropertyArg},
    numeric::RelOp,
    spec, syntax,
};
use syn::Expr;

pub use crate::expression::index_array_prefix;

/// Bind the selected signature in either a function or a type invariant.
/// The caller resolves names and types in its own scope.
pub fn bind_positional<T, D, R>(
    spec: &spec::PropertySpec,
    form: &'static [spec::ArgKind],
    exprs: &[Expr],
    resolve: impl Fn(spec::ArgKind, &Expr) -> Option<PropertyArg<T, D, R>>,
) -> Option<Vec<PropertyArg<T, D, R>>> {
    use spec::ArgKind::{Bool, Ident, Lifetime};
    let mut args = Vec::with_capacity(form.len().max(exprs.len()));
    for (expr, role) in exprs.iter().zip(spec.roles(form, exprs.len())?) {
        let arg = match (role, expr) {
            (Bool(name), _) => PropertyArg::Bool(name, spec::bool_arg(name, expr)?),
            (Lifetime, Expr::Path(path)) => PropertyArg::Ident(path.path.get_ident()?.to_string()),
            (Ident, Expr::Assign(assign)) => resolve(role, &assign.right)?,
            _ => resolve(role, expr)?,
        };
        args.push(arg);
    }
    // Keep trailing defaults implicit in the IR. Fill gaps before named arguments.
    if args.len() < form.len() {
        let (index, value) = spec.kind.default_arg(form)?;
        if index < args.len() {
            let arg = match (form[index], value) {
                (_, spec::DefaultArg::Expr(n)) => PropertyArg::Expr(ContractExpr::Const(n.into())),
                (Bool(name), spec::DefaultArg::Bool(b)) => PropertyArg::Bool(name, b),
                _ => return None,
            };
            args.insert(index, arg);
        }
    }
    Some(args)
}

/// The comparison grammar is common. Only operand lookup depends on the
/// scope (signature parameters versus locals visible at a loop header).
pub fn bind_comparison<T, D>(
    expr: &Expr,
    bind: impl Fn(&Expr) -> Result<ContractExpr<T, D>, String>,
) -> Result<NumericPredicate<T, D>, String> {
    let (lhs, op, rhs) = expression::comparison(expr).ok_or("expected an integer comparison")?;
    Ok(NumericPredicate::new(bind(lhs)?, op, bind(rhs)?))
}

/// Numeric terms share one grammar across signatures and type invariants.
/// A scope resolves places, types, associated constants and method identities.
pub trait Numbers<T: Copy, D: Copy> {
    fn place(&self, expr: &Expr) -> Option<ContractExpr<T, D>>;
    fn ty(&self, id: &syn::Ident) -> Option<T>;
    fn limit(&self, id: &syn::Ident, which: &syn::Ident) -> Option<ContractExpr<T, D>>;
    fn method(&self, _receiver: &Expr, _name: &str) -> Option<D> {
        None
    }
    fn owner(&self, _id: &syn::Ident) -> Option<D> {
        None
    }

    fn number(&self, expr: &Expr) -> Option<ContractExpr<T, D>> {
        use ContractExpr as C;
        let bind = |e: &Expr| self.number(e).map(Box::new);
        Some(match expression::term(expr)? {
            Term::Place(p) => self.place(p)?,
            Term::Const(n) => C::Const(n),
            Term::Unary(op, arg) => C::Unary {
                op,
                expr: bind(arg)?,
            },
            Term::Binary(op, lhs, rhs) => C::Binary {
                op,
                lhs: bind(lhs)?,
                rhs: bind(rhs)?,
            },
            Term::If(cond, t, f) => C::If {
                cond: Box::new(self.predicate(cond)?),
                then_expr: bind(t)?,
                else_expr: bind(f)?,
            },
            Term::SizeOf(id) => C::SizeOf(self.ty(id)?),
            Term::AlignOf(id) => C::AlignOf(self.ty(id)?),
            Term::Len(e) => C::Len(bind(e)?, self.method(e, "len")),
            Term::Memory(op, ptr) => C::Memory {
                op,
                ptr: Box::new(self.place(ptr)?),
            },
            Term::StrongRefCount(ptr, field_path) => C::StrongRefCount {
                ptr: bind(ptr)?,
                field_path,
            },
            Term::RcOwnerCount(ptr, id) => C::RcOwnerCount {
                ptr: bind(ptr)?,
                owner: self.owner(id)?,
            },
            Term::Limit(id, which) => self.limit(id, which)?,
        })
    }

    fn predicate(&self, expr: &Expr) -> Option<NumericPredicate<T, D>> {
        if let Some(receiver) = expression::not_empty(expr) {
            let inner = self.number(receiver)?;
            return Some(NumericPredicate::new(
                ContractExpr::IsEmpty(Box::new(inner), self.method(receiver, "is_empty")),
                RelOp::Eq,
                ContractExpr::Const(0),
            ));
        }
        let (lhs, op, rhs) = expression::comparison(expr)?;
        Some(NumericPredicate::new(
            self.number(lhs)?,
            op,
            self.number(rhs)?,
        ))
    }

    fn predicates(&self, exprs: &[Expr]) -> Option<Vec<NumericPredicate<T, D>>> {
        if let [value, range] = exprs
            && let Some(interval) = expression::interval(range)
        {
            // Preserve unresolved bounds such as Int::MIN as obligations.
            let bind = |e: &Expr| self.number(e).unwrap_or(ContractExpr::Unknown);
            let value = bind(value);
            let mut result = Vec::new();
            if let Some((lo, op)) = interval.lower {
                result.push(NumericPredicate::new(bind(&lo), op, value.clone()));
            }
            if let Some((hi, op)) = interval.upper {
                result.push(NumericPredicate::new(value, op, bind(&hi)));
            }
            return Some(result);
        }
        exprs.iter().map(|expr| self.predicate(expr)).collect()
    }
}

/// Resolve a signature and assemble its primitive, preserving defaults and
/// argument roles for each overload.
pub fn primitive<T: Copy, D: Copy, R: Copy>(
    spec: &spec::PropertySpec,
    exprs: &[Expr],
    scope: &(impl Numbers<T, D> + ?Sized),
    accepts: impl FnMut(&Expr, spec::ArgKind) -> bool,
    resolve: impl Fn(spec::ArgKind, &Expr) -> Option<PropertyArg<T, D, R>>,
    slice_index: impl FnOnce(&Expr, &Expr) -> Option<PropertyArg<T, D, R>>,
) -> Result<Property<T, D, R>, spec::FormError> {
    let form = spec.select_call(exprs, accepts)?;
    let form_index = spec
        .forms
        .iter()
        .position(|candidate| std::ptr::eq(*candidate, form))
        .ok_or(spec::FormError::NoMatch)?;
    let args = if spec.kind == PropertyKind::ValidNum {
        let predicates = scope
            .predicates(exprs)
            .filter(|p| !p.is_empty())
            .ok_or(spec::FormError::NoMatch)?;
        vec![PropertyArg::Predicates(predicates)]
    } else if spec.lowerings[form_index] == Some(spec::FormLowering::IndexAccess) {
        let [slice, index] = exprs else {
            return Err(spec::FormError::NoMatch);
        };
        vec![slice_index(slice, index).ok_or(spec::FormError::NoMatch)?]
    } else {
        bind_positional(spec, form, exprs, resolve).ok_or(spec::FormError::NoMatch)?
    };
    let mut property = tagged_atom(spec, spec.kind, args);
    if let Property::Atom(atom) = &mut property {
        atom.declared_form = Some(form_index);
    }
    Ok(property)
}

fn tagged_atom<T: Copy, D: Copy, R: Copy>(
    spec: &spec::PropertySpec,
    kind: PropertyKind,
    args: Vec<PropertyArg<T, D, R>>,
) -> Property<T, D, R> {
    let mut property = Property::new_atom(kind, args);
    property.set_contract_kind(spec.contract_kind);
    property
}

/// Each argument of any(...) is an alternative. Tuples group conjunctions.
pub fn any<T: Copy, D: Copy, R: Copy>(
    exprs: &[Expr],
    bind: impl Fn(&str, &[Expr]) -> Result<Vec<Property<T, D, R>>, String>,
) -> Result<Property<T, D, R>, String> {
    if exprs.len() < 2 {
        return Err(format!(
            "any(...) requires at least 2 disjuncts, got {}",
            exprs.len()
        ));
    }
    let mut groups = Vec::new();
    for expr in exprs {
        let (branch, role) = syntax::alternative(expr).map_err(|err| err.to_string())?;
        let mut group = Vec::new();
        let mut add = |term: &Expr| -> Result<(), String> {
            let (name, args) = syntax::predicate_parts(term)
                .map_err(|_| "any(...) expects tags, comparisons or (P1, P2, ...) groups")?;
            group.extend(bind(&name, &args)?);
            Ok(())
        };
        match syntax::unparen(&branch) {
            Expr::Tuple(tuple) => {
                for term in &tuple.elems {
                    add(term)?;
                }
            }
            term => add(term)?,
        }
        if group.is_empty() {
            return Err("empty alternative in any(...)".into());
        }
        let mut property = Property::conjunction(group);
        property.apply_alternative_kind(role)?;
        groups.push(property);
    }
    Property::alternatives(groups)
}

/// Projection operators are unqualified unary calls. Dot calls are reserved
/// for method resolution, even if the method has the same name as a projection.
pub fn projection_arg<'a>(expr: &'a Expr, name: &str) -> Option<&'a Expr> {
    let Expr::Call(call) = expr else { return None };
    if !matches!(&*call.func, Expr::Path(p) if p.qself.is_none() && p.path.is_ident(name))
        || call.args.len() != 1
    {
        return None;
    }
    call.args.first()
}

pub fn parse_named_place(expr: &Expr) -> Option<ContractPlace> {
    // A bare `return` parses as `syn::Expr::Return { expr: None }` (a keyword,
    // not an `Expr::Path`), so `parse_named_place`'s `Expr::Path` arm below
    // never sees it.  Resolve it to the return-value place here so it works
    // inside nested numeric expressions (e.g. the slice invariant's
    // `Allocated($self, $elem, $self.len())` for the return type, whose `$self`
    // is substituted with the `return` placeholder).
    if let Expr::Return(expr_return) = expr
        && expr_return.expr.is_none()
    {
        return Some(ContractPlace {
            base: PlaceBase::Return,
            projections: Vec::new(),
        });
    }
    if let Expr::Path(expr_path) = expr
        && let Some(ident) = expr_path.path.get_ident()
    {
        let s = ident.to_string();
        if let Some(num_str) = s.strip_prefix("Arg_")
            && let Ok(idx) = num_str.parse::<usize>()
        {
            return Some(ContractPlace::arg(idx));
        }
    }
    None
}

/// Host operations specific to the signature containing a contract.
/// Tags, overload selection and desugaring live here. The host only resolves
/// names, checks the actual pointer types and supplies per-crate compounds.
pub trait Signature<T: Copy + Eq, D: Copy + Eq, R: Copy + Eq>: Numbers<T, D> {
    fn accepts(&self, spec: &spec::PropertySpec, expr: &Expr, role: spec::ArgKind) -> bool;
    fn argument(
        &self,
        spec: &spec::PropertySpec,
        role: spec::ArgKind,
        expr: &Expr,
    ) -> Option<PropertyArg<T, D, R>>;
    fn target(&self, expr: &Expr) -> PropertyArg<T, D, R>;
    fn pointee(&self, expr: &Expr) -> Option<T>;
    fn slice_index(&self, slice: &Expr, index: &Expr) -> Option<PropertyArg<T, D, R>>;
    fn compound(&self, name: &str, exprs: &[Expr]) -> Option<Vec<Property<T, D, R>>>;

    fn call(&self, name: &str, exprs: &[Expr]) -> Result<Vec<Property<T, D, R>>, String> {
        if let Some(props) = self.compound(name, exprs) {
            return Ok(props);
        }
        if name == "any" {
            return any(exprs, |tag, args| self.call(tag, args)).map(|prop| vec![prop]);
        }
        let Some(spec) = spec::find_spec(name) else {
            return Ok(vec![Property::new_simple(PropertyKind::Unknown)]);
        };
        let mut property = self.atom(spec, exprs)?;
        crate::ir::normalize_iteration(std::slice::from_mut(&mut property));
        Ok(vec![property])
    }

    fn atom(&self, spec: &spec::PropertySpec, exprs: &[Expr]) -> Result<Property<T, D, R>, String> {
        let number =
            |expr: &Expr| PropertyArg::Expr(self.number(expr).unwrap_or(ContractExpr::Unknown));
        match (spec.kind, exprs) {
            (PropertyKind::IndicesInBound, [indices, len]) => {
                let (array, prefix) = index_array_prefix(indices)
                    .ok_or("expected an index array or a half-open prefix")?;
                let mut args = vec![self.target(array), number(len)];
                args.extend(prefix.map(number));
                return Ok(tagged_atom(spec, spec.kind, args));
            }
            (PropertyKind::IndicesInBound, _) => {
                return Err("expected IndicesInBound(indices, len)".into());
            }
            (PropertyKind::NonOverlap, [indices, tail @ ..]) => {
                if let Some((array, Some(prefix))) = index_array_prefix(indices) {
                    let target = self.target(array);
                    let mut args = vec![target.clone(), number(prefix)];
                    match tail {
                        [] => {}
                        [Expr::Index(element)] if self.target(&element.expr) == target => {
                            args.push(number(&element.index))
                        }
                        _ => return Err("expected an element of the same index array".into()),
                    }
                    return Ok(tagged_atom(spec, PropertyKind::NonOverlapPrefix, args));
                }
                if let [other] = tail {
                    let mut args = vec![self.target(indices), self.target(other)];
                    if let (Some(a), Some(b)) = (self.pointee(indices), self.pointee(other)) {
                        if a != b {
                            return Err("NonOverlap(a, b): `a` and `b` have different pointee types; specify `T` explicitly".into());
                        }
                        args.push(PropertyArg::Ty(a));
                    }
                    return Ok(tagged_atom(spec, spec.kind, args));
                }
            }
            _ => {}
        }
        primitive(
            spec,
            exprs,
            self,
            |expr, role| self.accepts(spec, expr, role),
            |role, expr| self.argument(spec, role, expr),
            |slice, index| self.slice_index(slice, index),
        )
        .map_err(|err| {
            format!(
                "Cannot resolve {} with {} arguments ({err:?}), expected one of {:?}",
                spec.tag,
                exprs.len(),
                spec.forms
            )
        })
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum DeclarationError {
    ConditionalRequirement,
    ReturnInPremise,
    UnresolvedPremise,
    UnresolvedProperty,
    NonBooleanReturn,
}

/// Retain unresolved requirements for diagnostics. Discard any guarantee
/// whose premise or conclusion cannot be bound.
pub fn declaration<T: Copy, D: Copy, R: Copy, S>(
    property: &syntax::AttrProperty,
    span: Option<S>,
    ensures: bool,
    resolve: impl Fn(&str, &[Expr]) -> Vec<Property<T, D, R>>,
    returns_bool: impl FnOnce() -> bool,
    mut report: impl FnMut(DeclarationError),
) -> Option<crate::ir::DeclarationClause<T, D, R, S>> {
    use DeclarationError::*;
    use quote::ToTokens;
    use syntax::Condition;
    let bind = |entry: &syntax::AttrProperty| {
        let mut props = resolve(&entry.tag, &entry.args);
        for p in &mut props {
            if p.apply_kind(entry.kind.as_deref()).is_err() {
                return vec![Property::new_simple(PropertyKind::Unknown)];
            }
        }
        props
    };
    if !ensures {
        if property.condition.is_some() {
            report(ConditionalRequirement);
            return None;
        }
        let properties = bind(property);
        if properties.is_empty() || (property.tag != "Unknown" && unresolved(&properties)) {
            report(UnresolvedProperty);
        }
        return Some(crate::ir::ContractClause {
            site: crate::ir::Declaration {
                span,
                premise: vec![],
            },
            properties,
        });
    }
    let condition = match &property.condition {
        Some(Condition::Entry(input)) => {
            if input
                .args
                .iter()
                .any(|arg| syntax::mentions_return(&arg.to_token_stream().to_string()))
            {
                report(ReturnInPremise);
                return None;
            }
            Some(Condition::Entry(input.as_ref()))
        }
        Some(Condition::Return(value)) => Some(Condition::Return(*value)),
        None => None,
    };
    bind_ensures(property, condition, span, bind, returns_bool)
        .map_err(report)
        .ok()
}

fn unresolved<T: Copy, D: Copy, R: Copy>(props: &[Property<T, D, R>]) -> bool {
    props.is_empty() || props.iter().any(|p| p.contains_kind(PropertyKind::Unknown))
}

/// Bind a conditional promise from either source attributes or JSON.
/// Check the premise first so a failed condition can never become a fact.
pub fn bind_ensures<P, T: Copy, D: Copy, R: Copy, S>(
    property: &P,
    condition: Option<syntax::Condition<&P>>,
    span: Option<S>,
    bind: impl Fn(&P) -> Vec<Property<T, D, R>>,
    returns_bool: impl FnOnce() -> bool,
) -> Result<crate::ir::DeclarationClause<T, D, R, S>, DeclarationError> {
    use DeclarationError::*;
    use syntax::Condition;
    let mut premise = Vec::new();
    if let Some(Condition::Entry(input)) = condition {
        premise = bind(input);
        if unresolved(&premise) {
            return Err(UnresolvedPremise);
        }
    }
    let mut properties = bind(property);
    if unresolved(&properties) {
        return Err(UnresolvedProperty);
    }
    if let Some(Condition::Return(expected)) = condition {
        if !returns_bool() {
            return Err(NonBooleanReturn);
        }
        crate::ir::guard_return(expected, &mut properties);
    }
    Ok(crate::ir::ContractClause {
        site: crate::ir::Declaration { span, premise },
        properties,
    })
}
