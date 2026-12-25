use super::Size;
use crate::formula::Logic;

impl Size {
    /// Checked when a contract specifies an exact size in bytes.
    pub fn bytes<D: Logic>(d: &D, actual: &D::Int, expected: &D::Int) -> D::Bool {
        d.equal(actual, expected)
    }

    /// The historical `sized` keyword requires a known nonzero layout.
    /// Missing layout alone does not prove `unsized`.
    pub fn check_keyword(name: &str, bytes: Option<u64>, dynamically_sized: bool) -> Option<bool> {
        match name {
            "sized" => bytes.map(|n| n != 0),
            "unsized" if dynamically_sized => Some(true),
            _ => None,
        }
    }

    /// Every field must fit even when the complete layout is symbolic.
    pub fn check_fields(expected: u64, fields: impl IntoIterator<Item = Option<u64>>) -> bool {
        fields.into_iter().flatten().all(|n| n <= expected)
    }
}
