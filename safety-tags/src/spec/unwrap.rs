use super::Unwrap;
use crate::formula::Logic;

impl Unwrap {
    /// Checked when unwrapping a variant with the expected discriminant.
    pub fn matches<D: Logic>(d: &D, actual: &D::Int, expected: &D::Int) -> D::Bool {
        d.equal(actual, expected)
    }
}
