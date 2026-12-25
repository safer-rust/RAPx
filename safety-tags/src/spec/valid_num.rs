use super::ValidNum;

impl ValidNum {
    /// Every comparison must hold. Empty lists are invalid contracts.
    pub fn all<B: std::ops::BitAnd<Output = B>>(terms: impl IntoIterator<Item = B>) -> Option<B> {
        terms.into_iter().reduce(|a, b| a & b)
    }
}
