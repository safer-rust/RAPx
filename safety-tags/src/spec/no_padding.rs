use super::NoPadding;

impl NoPadding {
    /// A tuple or struct has no padding when its fields have none and their
    /// sizes account for the full layout, including trailing alignment.
    pub fn check_fields(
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
    pub fn check_array(len: Option<u64>, element: impl FnOnce() -> Option<bool>) -> Option<bool> {
        match len {
            Some(0) => Some(true),
            Some(_) => element(),
            None => element().filter(|dense| *dense),
        }
    }
}
