//! Byte-string predicates. The caller supplies initialized bytes in read order.

use crate::formula::Logic;
use std::ops::{BitAnd, BitOr, Not};

/// Operations needed to run the UTF-8 decoder on concrete or symbolic bytes.
pub trait ByteLogic: Logic {
    fn byte(&self, value: u8) -> Self::Int;
    fn choose(&self, test: &Self::Bool, yes: &Self::Int, no: &Self::Int) -> Self::Int;
}

/// A condition that the entire sequence in read order is well-formed UTF-8.
/// Implement this directly for a native predicate, or implement [`ByteLogic`]
/// to use the byte-by-byte reference implementation.
pub trait Utf8Logic: Logic {
    fn utf8_valid(&self, bytes: &[Self::Int]) -> Self::Bool;
}

impl<D: ByteLogic> Utf8Logic for D
where
    D::Bool: Clone + Not<Output = D::Bool>,
{
    fn utf8_valid(&self, bytes: &[Self::Int]) -> Self::Bool {
        valid_utf8(self, bytes)
    }
}

/// UTF-8 validity, including the bounds on the first continuation byte that
/// exclude overlong encodings, surrogate code points and values above U+10FFFF.
pub fn valid_utf8<D: ByteLogic>(d: &D, bytes: &[D::Int]) -> D::Bool
where
    D::Bool: Clone + Not<Output = D::Bool>,
{
    let mut valid = d.truth();
    let mut remaining = d.zero();
    let mut lower = d.byte(0x80);
    let mut upper = d.byte(0xbf);
    for b in bytes {
        let between = |lo, hi| d.at_most(&d.byte(lo), b) & d.at_most(b, &d.byte(hi));
        let ascii = between(0, 0x7f);
        let two = between(0xc2, 0xdf);
        let three = between(0xe0, 0xef);
        let four = between(0xf0, 0xf4);
        let lead = ascii | two.clone() | three.clone() | four.clone();
        let continuation = d.at_most(&lower, b) & d.at_most(b, &upper);
        let start = d.equal(&remaining, &d.zero());
        valid = valid & ((start.clone() & lead) | (!start.clone() & continuation));

        let width = d.choose(
            &four,
            &d.byte(3),
            &d.choose(&three, &d.byte(2), &d.choose(&two, &d.byte(1), &d.zero())),
        );
        remaining = d.choose(&start, &width, &d.sub(&remaining, &d.byte(1)));
        // A continuation can never match a lead, so its successor uses
        // the ordinary 80..=BF range.
        let bound = |a, x, c, y, default| {
            d.choose(
                &d.equal(b, &d.byte(a)),
                &d.byte(x),
                &d.choose(&d.equal(b, &d.byte(c)), &d.byte(y), &d.byte(default)),
            )
        };
        lower = bound(0xe0, 0xa0, 0xf0, 0x90, 0x80);
        upper = bound(0xed, 0x9f, 0xf4, 0x8f, 0xbf);
    }
    valid & d.equal(&remaining, &d.zero())
}

/// A C string has no UTF-8 requirement.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CStrMode {
    /// A pointer is read through the first NUL.
    Prefix,
    /// A byte slice includes exactly one NUL, in its final position.
    Exact,
    /// The input payload has no NUL yet. The constructor appends it.
    Payload,
}

impl CStrMode {
    /// Evaluate NUL tests in address order, using the host's boolean algebra.
    pub fn condition<B>(self, mut nuls: impl DoubleEndedIterator<Item = B>, false_term: B) -> B
    where
        B: BitAnd<Output = B> + BitOr<Output = B> + Not<Output = B>,
    {
        let Some(last) = nuls.next_back() else {
            return if self == Self::Payload {
                !false_term
            } else {
                false_term
            };
        };
        match self {
            Self::Payload => nuls.fold(!last, |valid, nul| valid & !nul),
            Self::Prefix => nuls.fold(last, |found, nul| found | nul),
            Self::Exact => nuls.fold(last, |valid, nul| valid & !nul),
        }
    }

    pub fn valid(self, bytes: &[u8]) -> bool {
        self.condition(bytes.iter().map(|b| *b == 0), false)
    }
}

/// Resolved lengths distinguish a scan from a bounded contract.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum CStrInput<N> {
    Prefix,
    Exact(N),
    Payload(N),
}

impl<N> CStrInput<N> {
    pub fn mode(&self) -> CStrMode {
        match self {
            Self::Prefix => CStrMode::Prefix,
            Self::Exact(_) => CStrMode::Exact,
            Self::Payload(_) => CStrMode::Payload,
        }
    }

    pub fn length(&self) -> Option<&N> {
        match self {
            Self::Prefix => None,
            Self::Exact(n) | Self::Payload(n) => Some(n),
        }
    }
}

pub enum Utf8Input<N> {
    Iterator,
    Bytes(N),
}
