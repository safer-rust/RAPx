use super::NoPadding;

impl NoPadding {
    /// Checked when a tuple or struct layout must contain no padding.
    /// Every field must have no padding, and their sizes must account for
    /// the full layout, including trailing alignment.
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

    /// Checked when an array type must contain no padding.
    /// Empty arrays have no bytes even if their element type contains padding.
    pub fn check_array(len: Option<u64>, element: impl FnOnce() -> Option<bool>) -> Option<bool> {
        match len {
            Some(0) => Some(true),
            Some(_) => element(),
            None => element().filter(|dense| *dense),
        }
    }
}

pub enum NoPaddingEvidence {
    Scalar,
    Fields {
        size: Option<u64>,
        fields: Vec<(Option<u64>, Option<bool>)>,
    },
    Array {
        len: Option<u64>,
        element: Option<bool>,
    },
}

impl<T: Copy + Eq, D, R> super::NoPaddingArgs<'_, T, D, R> {
    pub(super) fn check_evidence(&self, evidence: NoPaddingEvidence) -> Option<bool> {
        match evidence {
            NoPaddingEvidence::Scalar => Some(true),
            NoPaddingEvidence::Fields { size, fields } => NoPadding::check_fields(size, fields),
            NoPaddingEvidence::Array { len, element } => NoPadding::check_array(len, || element),
        }
    }
}
