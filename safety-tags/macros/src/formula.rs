//! Compile a predicate over already bound Logic integers. Never fall back to
//! Rust comparisons, which could compare solver terms by identity.
use proc_macro2::TokenStream;
use quote::quote;
use safety_tags_syntax::{MemoryOp, parse_block, unparen};
use syn::{BinOp, Error, Expr, Ident, Lit, Result, Token, parse::ParseStream};

pub fn parse(input: ParseStream) -> Result<TokenStream> {
    let domain = input.parse::<Ident>()?;
    input.parse::<Token![,]>()?;
    let expr = if input.peek(syn::token::Brace) {
        let block;
        syn::braced!(block in input);
        let expr = parse_block(&block, &[domain.to_string()])?;
        if !block.is_empty() {
            return Err(block.error("expected a single predicate"));
        }
        expr
    } else {
        input.parse::<Expr>()?
    };
    input.parse::<Option<Token![,]>>()?;
    predicate(&domain, &expr)
}

fn predicate(d: &Ident, expr: &Expr) -> Result<TokenStream> {
    if let Some((MemoryOp::Alive, p)) = MemoryOp::parse(expr) {
        return Ok(quote!(if #d.alive(#d.allocation(#p)?) { #d.truth() } else { !#d.truth() }));
    }
    match unparen(expr) {
        // Only the availability of evidence is concrete. Compile every arm
        // as a formula, so comparisons on terms still go through Logic.
        Expr::Match(m) => {
            let subject = &m.expr;
            if !matches!(subject.as_ref(), Expr::Path(_)) {
                return Err(Error::new_spanned(subject, "expected a named operand"));
            }
            let mut arms = Vec::new();
            for arm in &m.arms {
                if arm.guard.is_some() || !arm.attrs.is_empty() {
                    return Err(Error::new_spanned(arm, "unsupported formula match arm"));
                }
                let pat = &arm.pat;
                let body = predicate(d, &arm.body)?;
                arms.push(quote!(#pat => #body));
            }
            return Ok(quote!((match #subject { #(#arms,)* })));
        }
        Expr::Lit(l) if matches!(&l.lit, Lit::Bool(b) if b.value) => return Ok(quote!(#d.truth())),
        Expr::Call(call) => {
            let Expr::Path(path) = call.func.as_ref() else {
                return Err(Error::new_spanned(call, "expected a qualified rule name"));
            };
            if path.qself.is_some() || path.path.segments.len() != 2 {
                return Err(Error::new_spanned(path, "expected Self::rule or Tag::rule"));
            }
            let args = call
                .args
                .iter()
                .map(|arg| integer(d, arg))
                .collect::<Result<Vec<_>>>()?;
            return Ok(quote!(#path(#d, #(#args),*)));
        }
        _ => {}
    }
    let Expr::Binary(b) = unparen(expr) else {
        return Err(Error::new_spanned(expr, "expected a comparison"));
    };
    if matches!(b.op, BinOp::And(_) | BinOp::Or(_)) {
        let right = predicate(d, &b.right)?;
        // A concrete guard can decide the result before an unknown endpoint
        // is queried. Symbolic conjunctions still build both solver terms.
        if let Some((MemoryOp::Alive, p)) = MemoryOp::parse(&b.left) {
            let left = quote!(#d.alive(#d.allocation(#p)?));
            return Ok(if matches!(b.op, BinOp::And(_)) {
                quote!(if #left { #right } else { !#d.truth() })
            } else {
                quote!(if #left { #d.truth() } else { #right })
            });
        }
        let left = predicate(d, &b.left)?;
        return Ok(if matches!(b.op, BinOp::And(_)) {
            quote!((#left & #right))
        } else {
            quote!((#left | #right))
        });
    }
    let left = integer(d, &b.left)?;
    let right = integer(d, &b.right)?;
    match b.op {
        BinOp::Eq(_) => Ok(quote!(#d.equal(#left, #right))),
        BinOp::Lt(_) => Ok(quote!(#d.less(#left, #right))),
        BinOp::Le(_) => Ok(quote!(#d.at_most(#left, #right))),
        BinOp::Gt(_) => Ok(quote!(#d.less(#right, #left))),
        BinOp::Ge(_) => Ok(quote!(#d.at_most(#right, #left))),
        _ => Err(Error::new_spanned(b.op, "unsupported formula comparison")),
    }
}

// Named operands are borrowed terms. Borrow intermediate arithmetic results
// only for the enclosing operation, so Logic::Int need not implement Clone.
fn integer(d: &Ident, expr: &Expr) -> Result<TokenStream> {
    if let Some((op, p)) = MemoryOp::parse(expr) {
        return Ok(match op {
            MemoryOp::Addr => quote!(#d.addr(#p)),
            MemoryOp::Base => quote!(#d.base(#d.allocation(#p)?)),
            MemoryOp::End => quote!(&#d.end(#d.allocation(#p)?)?),
            MemoryOp::Size => quote!(#d.size(#d.allocation(#p)?)?),
            MemoryOp::Alive => return Err(Error::new_spanned(expr, "expected an integer operand")),
        });
    }
    match unparen(expr) {
        Expr::Path(p) => Ok(quote!(#p)),
        Expr::Field(f) => Ok(quote!(#f)),
        Expr::Lit(l) if matches!(&l.lit, Lit::Int(n) if n.base10_digits() == "0" && n.suffix().is_empty()) => {
            Ok(quote!(&#d.zero()))
        }
        Expr::Binary(b) => {
            let left = integer(d, &b.left)?;
            let right = integer(d, &b.right)?;
            match b.op {
                BinOp::Add(_) => Ok(quote!(&#d.add(#left, #right))),
                BinOp::Sub(_) => Ok(quote!(&#d.sub(#left, #right))),
                BinOp::Mul(_) => Ok(quote!(&#d.mul(#left, #right))),
                _ => Err(Error::new_spanned(b.op, "unsupported formula arithmetic")),
            }
        }
        _ => Err(Error::new_spanned(expr, "expected a bound integer or zero")),
    }
}
