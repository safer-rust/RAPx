//! Relations used by ValidNum and numeric conditions.

use std::{fmt, ops::Not};

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum RelOp {
    Eq,
    Ne,
    Lt,
    Le,
    Gt,
    Ge,
}

impl RelOp {
    pub fn from_binary(op: &syn::BinOp) -> Option<Self> {
        Some(match op {
            syn::BinOp::Le(_) => Self::Le,
            syn::BinOp::Lt(_) => Self::Lt,
            syn::BinOp::Ge(_) => Self::Ge,
            syn::BinOp::Gt(_) => Self::Gt,
            syn::BinOp::Eq(_) => Self::Eq,
            syn::BinOp::Ne(_) => Self::Ne,
            _ => return None,
        })
    }

    /// Comparing every index with a strict upper bound permits the exclusive
    /// endpoint to equal that bound.
    pub fn for_lhs(self, exclusive_end: bool) -> Self {
        match (self, exclusive_end) {
            (Self::Lt, true) => Self::Le,
            _ => self,
        }
    }

    /// Interpret the six relations using the host's integer primitives.
    pub fn compare<T, B: Not<Output = B>>(
        self,
        left: &T,
        right: &T,
        equal: impl FnOnce(&T, &T) -> B,
        less: impl FnOnce(&T, &T) -> B,
        at_most: impl FnOnce(&T, &T) -> B,
    ) -> B {
        match self {
            Self::Eq => equal(left, right),
            Self::Ne => !equal(left, right),
            Self::Lt => less(left, right),
            Self::Le => at_most(left, right),
            Self::Gt => less(right, left),
            Self::Ge => at_most(right, left),
        }
    }
}

impl fmt::Display for RelOp {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(match self {
            Self::Eq => "==",
            Self::Ne => "!=",
            Self::Lt => "<",
            Self::Le => "<=",
            Self::Gt => ">",
            Self::Ge => ">=",
        })
    }
}
