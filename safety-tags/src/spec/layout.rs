use super::{NoPadding, Size};

impl Size {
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
