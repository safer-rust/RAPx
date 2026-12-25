use super::ValidString;
use crate::formula::Logic;
use crate::strings::{ByteLogic, Utf8Input};

impl ValidString {
    /// A subrange can cut through a multibyte character.
    pub fn same_range<D: Logic>(
        d: &D,
        start: &D::Int,
        len: &D::Int,
        base: &D::Int,
        size: &D::Int,
    ) -> D::Bool {
        d.equal(start, base) & d.equal(len, size)
    }

    pub fn input<A, N>(args: &[A], length: impl FnOnce(&A) -> Option<N>) -> Option<Utf8Input<N>> {
        match args {
            [_] => Some(Utf8Input::Iterator),
            [_, _, n] => Some(Utf8Input::Bytes(length(n)?)),
            _ => None,
        }
    }

    pub fn valid<D: ByteLogic>(d: &D, bytes: &[D::Int]) -> D::Bool
    where
        D::Bool: Clone + std::ops::Not<Output = D::Bool>,
    {
        crate::strings::valid_utf8(d, bytes)
    }
}
