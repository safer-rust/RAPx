use super::ValidString;
use crate::formula::Logic;
use crate::strings::Utf8Input;

impl ValidString {
    /// Checked before decoding a tracked byte range. Trusted UTF-8 applies
    /// only in forward order. An undecided range requires byte validation.
    pub fn check_range(dead: bool, forward: bool, trusted: impl FnOnce() -> bool) -> Option<bool> {
        if dead {
            return Some(false);
        }
        (forward && trusted()).then_some(true)
    }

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

    /// Selects iterator order or an explicit byte count from the contract arguments.
    pub fn input<A, N>(args: &[A], length: impl FnOnce(&A) -> Option<N>) -> Option<Utf8Input<N>> {
        match args {
            [_] => Some(Utf8Input::Iterator),
            [_, _, n] => Some(Utf8Input::Bytes(length(n)?)),
            _ => None,
        }
    }
}

impl<'a, T, D, R> super::ValidStringArgs<'a, T, D, R> {
    pub fn target(&self) -> &'a crate::ir::PropertyArg<T, D, R> {
        match self {
            Self::Iterator(args) => args.p,
            Self::Bytes(args) => args.p,
        }
    }

    /// A missing byte count selects iterator order only for the iterator form.
    pub fn input<N>(
        &self,
        length: impl FnOnce(&crate::ir::ContractExpr<T, D>) -> Option<N>,
    ) -> Option<Utf8Input<N>> {
        match self {
            Self::Iterator(_) => Some(Utf8Input::Iterator),
            Self::Bytes(args) => Some(Utf8Input::Bytes(length(args.n)?)),
        }
    }
}

/// Complete byte sequence in iteration or address order.
pub struct ValidStringEvidence<I> {
    pub bytes: Vec<I>,
}

impl ValidString {
    /// Checked when the host supplies the complete byte sequence in read order.
    pub fn check_with<L: Logic, T, D, R, H: super::CheckHost<T, D, R, L::Int>>(
        logic: &L,
        host: &H,
        args: &super::ValidStringArgs<'_, T, D, R>,
    ) -> Option<L::Bool> {
        let evidence = match args {
            super::ValidStringArgs::Iterator(args) => host.resolve_valid_string_iterator(args)?,
            super::ValidStringArgs::Bytes(args) => host.resolve_valid_string_bytes(args)?,
        };
        logic.utf8_valid(&evidence.bytes)
    }
}
