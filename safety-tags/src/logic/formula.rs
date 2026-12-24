//! Shared formulas for size and byte length after operand binding.
//!
//! The caller supplies mathematical integers. Slice indices are unsigned, range
//! ends are exclusive, and pointer intervals are relative to a single allocation.
//! Layout resolution, pointer provenance and quantification stay with the caller.

use std::ops::{BitAnd, BitOr};

/// Operations needed to interpret a formula concretely or in a solver.
pub trait Logic {
    type Int;
    type Bool: BitAnd<Output = Self::Bool> + BitOr<Output = Self::Bool>;

    fn zero(&self) -> Self::Int;
    fn truth(&self) -> Self::Bool;
    fn add(&self, a: &Self::Int, b: &Self::Int) -> Self::Int;
    fn sub(&self, a: &Self::Int, b: &Self::Int) -> Self::Int;
    fn mul(&self, a: &Self::Int, b: &Self::Int) -> Self::Int;
    fn equal(&self, a: &Self::Int, b: &Self::Int) -> Self::Bool;
    fn less(&self, a: &Self::Int, b: &Self::Int) -> Self::Bool;
    fn at_most(&self, a: &Self::Int, b: &Self::Int) -> Self::Bool;
}

/// Byte extent of a sequence, including empty sequences and zero-sized elements.
pub fn byte_len<D: Logic>(d: &D, count: &D::Int, stride: &D::Int) -> D::Int {
    d.mul(count, stride)
}
