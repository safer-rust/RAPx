use safety_tags::formula::Logic;
use std::ops::{BitAnd, BitOr, Not};

pub struct Condition(pub String);

impl BitAnd for Condition {
    type Output = Self;
    fn bitand(self, other: Self) -> Self {
        Self(format!("({} && {})", self.0, other.0))
    }
}

impl BitOr for Condition {
    type Output = Self;
    fn bitor(self, other: Self) -> Self {
        Self(format!("({} || {})", self.0, other.0))
    }
}

impl Not for Condition {
    type Output = Self;
    fn not(self) -> Self {
        Self(format!("!({})", self.0))
    }
}

// This contract only compares unsigned endpoints and tests a boolean return.
pub struct RustExpr;

impl Logic for RustExpr {
    type Int = String;
    type Bool = Condition;

    fn truth(&self) -> Condition {
        Condition("true".into())
    }
    fn zero(&self) -> String {
        "0".into()
    }
    fn add(&self, a: &String, b: &String) -> String {
        format!("({a} + {b})")
    }
    fn sub(&self, a: &String, b: &String) -> String {
        format!("({a} - {b})")
    }
    fn mul(&self, a: &String, b: &String) -> String {
        format!("({a} * {b})")
    }
    fn equal(&self, a: &String, b: &String) -> Condition {
        Condition(format!("({a} == {b})"))
    }
    fn less(&self, a: &String, b: &String) -> Condition {
        Condition(format!("({a} < {b})"))
    }
    fn at_most(&self, a: &String, b: &String) -> Condition {
        Condition(format!("({a} <= {b})"))
    }
}
