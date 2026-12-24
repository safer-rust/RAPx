//! Assemble loop contracts after resolving operands at a loop head or break.
use crate::expression::BinOp;
use crate::ir::{ContractExpr, ContractPlace, ContractProjection, Property, PropertyArg};
use crate::{
    PropertyKind,
    syntax::{
        loops::{LoopAnnotationKind, LoopTerm, Predicate, predicate},
        unparen,
    },
};
use syn::{Expr, Lit};

pub fn integer_literal<T, D>(expr: &Expr) -> Result<ContractExpr<T, D>, String> {
    let (literal, negative) = match expr {
        Expr::Unary(u) if matches!(u.op, syn::UnOp::Neg(_)) => (unparen(&u.expr), true),
        _ => (expr, false),
    };
    let Expr::Lit(syn::ExprLit {
        lit: Lit::Int(n), ..
    }) = literal
    else {
        return Err("expected a name or an unsuffixed integer literal".into());
    };
    if !n.suffix().is_empty() {
        return Err("expected an unsuffixed integer literal".into());
    }
    let value = ContractExpr::Const(n.base10_parse().map_err(|e| e.to_string())?);
    Ok(if negative {
        ContractExpr::Unary {
            op: crate::expression::UnaryOp::Neg,
            expr: Box::new(value),
        }
    } else {
        value
    })
}

pub fn bind_comparison_operand<T, D>(
    expr: &Expr,
    bind_integer: &impl Fn(&Expr) -> Result<ContractExpr<T, D>, String>,
) -> Result<ContractExpr<T, D>, String> {
    let expr = unparen(expr);
    if let Expr::Binary(binary) = expr
        && let Some(op) = match binary.op {
            syn::BinOp::Add(_) => Some(BinOp::Add),
            syn::BinOp::Sub(_) => Some(BinOp::Sub),
            _ => None,
        }
    {
        return Ok(ContractExpr::Binary {
            op,
            lhs: Box::new(bind_comparison_operand(&binary.left, bind_integer)?),
            rhs: Box::new(bind_comparison_operand(&binary.right, bind_integer)?),
        });
    }
    bind_integer(expr)
}

/// Resolve operands in the scope of a loop head or break. The host supplies
/// local names, type information and the index visible at this location.
pub trait BindLoop<T: Copy + Eq, D: Copy + Eq> {
    fn integer(&self, expr: &Expr) -> Result<ContractExpr<T, D>, String>;
    fn prefix_integer(&self, expr: &Expr) -> Result<ContractExpr<T, D>, String>;
    fn index_array(&self, expr: &Expr) -> Result<ContractExpr<T, D>, String>;
    fn operand(&self, expr: &Expr) -> Result<ContractExpr<T, D>, String>;
    fn memory_pointer(&self, expr: &Expr) -> Result<(ContractPlace, T), String>;
    fn pointer(&self, expr: &Expr, tag: &str) -> Result<(ContractPlace, T), String>;
    fn pointee(&self, expr: &Expr, actual: T, tag: &str) -> Result<T, String>;
    fn init_target(&self, target: &Expr, ty: &Expr) -> Result<(ContractPlace, T), String>;

    fn bind<R: Copy>(
        &self,
        site: LoopAnnotationKind,
        terms: &[LoopTerm],
    ) -> Result<Vec<Property<T, D, R>>, String> {
        terms
            .iter()
            .map(|term| self.bind_term(site, term))
            .collect()
    }

    fn bind_term<R: Copy>(
        &self,
        site: LoopAnnotationKind,
        term: &LoopTerm,
    ) -> Result<Property<T, D, R>, String> {
        use ContractExpr::Place;
        use PropertyArg::{Expr as Value, Ty};
        use PropertyKind as K;
        let term = match term {
            LoopTerm::Predicate(term) => term,
            LoopTerm::EntryEquality { current, entry } => {
                let (dst, dst_ty) = self.memory_pointer(&current.pointer)?;
                let (src, src_ty) = self.memory_pointer(&entry.pointer)?;
                let start = self.integer(&current.start)?;
                let end = self.integer(&current.end)?;
                if start != self.integer(&entry.start)?
                    || end != self.integer(&entry.end)?
                    || dst_ty != src_ty
                {
                    return Err("mem equality requires matching ranges and pointer types".into());
                }
                return Ok(Property::new_atom(
                    K::LoopEntryRangeEq,
                    vec![
                        Value(Place(dst)),
                        Value(Place(src)),
                        Value(start),
                        Value(end),
                    ],
                ));
            }
        };
        match predicate(term, site)? {
            Predicate::Comparison(term) => {
                let comparison = crate::bind::bind_comparison(unparen(term), |expr| {
                    bind_comparison_operand(expr, &|e| self.operand(e))
                })?;
                Ok(Property::from_numeric_predicates(vec![comparison]))
            }
            Predicate::Pointer {
                kind,
                target,
                other,
                pointee,
                count,
            } => {
                let tag = format!("{kind:?}");
                let (target, actual) = self.pointer(target, &tag)?;
                if kind != K::NonOverlap && target.projections.contains(&ContractProjection::Deref)
                {
                    return Err("mem(x) is supported in NonOverlap loop invariants".into());
                }
                let mut args = vec![Value(Place(target))];
                if let Some(other) = other {
                    args.push(Value(Place(self.pointer(other, &tag)?.0)));
                }
                if let Some(ty) = pointee {
                    args.push(Ty(self.pointee(ty, actual, &tag)?));
                }
                if let Some(n) = count {
                    args.push(Value(self.integer(n)?));
                }
                Ok(Property::new_atom(kind, args))
            }
            Predicate::Indices {
                array,
                prefix,
                length,
            } => {
                let mut args = vec![
                    Value(self.index_array(array)?),
                    Value(self.integer(length)?),
                ];
                if let Some(n) = prefix {
                    args.push(Value(self.integer(n)?));
                }
                Ok(Property::new_atom(K::IndicesInBound, args))
            }
            Predicate::Prefix {
                array,
                count,
                other,
            } => {
                let target = self.index_array(array)?;
                let count = bind_comparison_operand(count, &|e| self.prefix_integer(e))?;
                let mut args = vec![Value(target.clone()), Value(count)];
                if let Some(element) = other {
                    if self.index_array(&element.expr)? != target {
                        return Err("expected an element of the same index array".into());
                    }
                    args.push(Value(self.integer(&element.index)?));
                }
                Ok(Property::new_atom(K::NonOverlapPrefix, args))
            }
            Predicate::Init { target, ty, count } => {
                let (place, ty) = self.init_target(target, ty)?;
                let count = self.integer(count)?;
                if matches!(count, ContractExpr::Unary { .. }) {
                    return Err("Init count must be nonnegative".into());
                }
                Ok(Property::new_atom(
                    K::Init,
                    vec![Value(Place(place)), Ty(ty), Value(count)],
                ))
            }
        }
    }
}
