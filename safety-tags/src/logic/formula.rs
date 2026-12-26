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

    /// Nonzero literals are optional for address comparisons and memory operands.
    fn constant(&self, value: u64) -> Option<Self::Int> {
        (value == 0).then(|| self.zero())
    }

    /// Used by `Align` with a positive alignment. Return `None` if unsupported.
    fn remainder(&self, _address: &Self::Int, _alignment: &Self::Int) -> Option<Self::Int> {
        None
    }

    /// Used by `ValidString` on the complete sequence in read order.
    /// Hosts can delegate to [`crate::strings::valid_utf8`].
    fn utf8_valid(&self, _bytes: &[Self::Int]) -> Option<Self::Bool> {
        None
    }
}

/// Length of a normalized half-open range in elements.
pub fn range_len<D: Logic>(d: &D, start: &D::Int, end: &D::Int) -> D::Int {
    d.sub(end, start)
}

/// Byte extent of a sequence, including empty sequences and zero-sized elements.
pub fn byte_len<D: Logic>(d: &D, count: &D::Int, stride: &D::Int) -> D::Int {
    d.mul(count, stride)
}

/// Address after an element offset and the byte displacement to carry in provenance.
pub fn element_address<D: Logic>(
    d: &D,
    base: &D::Int,
    start: &D::Int,
    stride: &D::Int,
) -> (D::Int, D::Int) {
    let bytes = byte_len(d, start, stride);
    (d.add(base, &bytes), bytes)
}

/// Read-only operations on a pointer in one execution state. Allocation identity
/// comes from provenance. An unknown extent still permits a known base and
/// separately recorded subranges.
pub trait MemoryLogic: Logic {
    type Ptr;
    type Allocation: Copy;

    fn allocation(&self, p: &Self::Ptr) -> Option<Self::Allocation>;
    fn addr<'p>(&self, p: &'p Self::Ptr) -> &'p Self::Int;
    /// Storage liveness, including enclosing allocations. Borrow regions and
    /// ownership obligations are checked separately.
    fn alive(&self, a: Self::Allocation) -> bool;
    fn base(&self, a: Self::Allocation) -> &Self::Int;
    fn size(&self, a: Self::Allocation) -> Option<&Self::Int>;

    /// Interpret a source operand in the same state for assumptions and checks.
    /// Only the address is independent of allocation identity.
    fn memory_operand(&self, op: crate::expression::MemoryOp, p: &Self::Ptr) -> Option<Self::Int>
    where
        Self::Int: Clone,
    {
        use crate::expression::MemoryOp::*;
        match op {
            Addr => Some(self.addr(p).clone()),
            Alive => self.constant(u64::from(self.alive(self.allocation(p)?))),
            Base => Some(self.base(self.allocation(p)?).clone()),
            Size => self.size(self.allocation(p)?).cloned(),
            End => self.end(self.allocation(p)?),
        }
    }

    /// Exclusive byte endpoint. Unknown sizes never become numeric bounds.
    fn end(&self, a: Self::Allocation) -> Option<Self::Int> {
        Some(self.add(self.base(a), self.size(a)?))
    }
}
