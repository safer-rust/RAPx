use super::{NoPadding, Size, SubsliceTransmute, ValidTransmute};
use crate::formula::Logic;
use crate::layout::Bits;

impl ValidTransmute {
    /// Check universal representation compatibility. Equal sizes alone do not
    /// establish validity for a restricted destination.
    pub fn check(
        identical: bool,
        source: (Option<u64>, Bits),
        destination: (Option<u64>, Bits),
    ) -> Option<bool> {
        if identical {
            return Some(true);
        }
        if source.0? != destination.0? {
            return Some(false);
        }
        match (source.1, destination.1) {
            (Bits::Any | Bits::Restricted, Bits::Any) => Some(true),
            (Bits::Any, Bits::Restricted) => Some(false),
            _ => None,
        }
    }
}

impl SubsliceTransmute {
    /// A matching allocation contract authorizes this destination. Otherwise
    /// preserve element identity or require nonzero layouts and unrestricted bits.
    pub fn check<T: Eq>(
        source: Option<T>,
        destination: Option<T>,
        licensed: Option<T>,
        simd_lane: impl FnOnce(&T, &T) -> bool,
        unrestricted: impl FnOnce(&T) -> bool,
        size: impl Fn(&T) -> Option<u64>,
    ) -> Option<bool> {
        let Some(dst) = destination else {
            return Some(false);
        };
        if licensed.as_ref() == Some(&dst) {
            return Some(true);
        }
        let Some(src) = source else {
            return Some(false);
        };
        if src == dst || simd_lane(&src, &dst) {
            return Some(true);
        }
        if !unrestricted(&dst) {
            return Some(false);
        }
        let widths = (size(&src)?, size(&dst)?);
        Some(widths.0 != 0 && widths.1 != 0)
    }
}

impl Size {
    /// Exact byte count, including zero. The caller must resolve the layout.
    pub fn bytes<D: Logic>(d: &D, actual: &D::Int, expected: &D::Int) -> D::Bool {
        d.equal(actual, expected)
    }

    /// The historical `sized` keyword requires a known nonzero layout.
    /// Missing layout alone does not prove `unsized`.
    pub fn keyword(name: &str, bytes: Option<u64>, dynamically_sized: bool) -> Option<bool> {
        match name {
            "sized" => bytes.map(|n| n != 0),
            "unsized" if dynamically_sized => Some(true),
            _ => None,
        }
    }

    /// Every field must fit even when the complete layout is symbolic.
    pub fn fits_fields(expected: u64, fields: impl IntoIterator<Item = Option<u64>>) -> bool {
        fields.into_iter().flatten().all(|n| n <= expected)
    }
}

impl NoPadding {
    /// A tuple or struct has no padding when its fields have none and their
    /// sizes account for the full layout, including trailing alignment.
    pub fn fields(
        size: Option<u64>,
        fields: impl IntoIterator<Item = (Option<u64>, Option<bool>)>,
    ) -> Option<bool> {
        let mut sum = Some(0u64);
        for (width, dense) in fields {
            if dense == Some(false) {
                return Some(false);
            }
            sum = sum.and_then(|n| n.checked_add(width.filter(|_| dense == Some(true))?));
        }
        Some(size? == sum?)
    }

    /// Empty arrays have no bytes even if their element type contains padding.
    pub fn array(len: Option<u64>, element: impl FnOnce() -> Option<bool>) -> Option<bool> {
        match len {
            Some(0) => Some(true),
            Some(_) => element(),
            None => element().filter(|dense| *dense),
        }
    }
}
