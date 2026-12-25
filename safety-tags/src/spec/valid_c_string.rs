use super::{Allocated, ValidCString};
use crate::formula::Logic;
use crate::strings::{CStrInput, CStrMode};

impl ValidCString {
    /// A suffix of an exact C string must include its final NUL.
    pub fn suffix<D: Logic>(d: &D, base: &D::Int, start: &D::Int, end: &D::Int) -> D::Bool {
        d.at_most(base, start) & d.less(start, end)
    }

    pub fn exact_end<D: Logic>(d: &D, start: &D::Int, n: &D::Int, end: &D::Int) -> D::Bool {
        d.equal(&d.add(start, n), end)
    }

    pub fn payload_before_nul<D: Logic>(
        d: &D,
        start: &D::Int,
        n: &D::Int,
        end: &D::Int,
    ) -> D::Bool {
        d.at_most(&d.zero(), n) & d.less(&d.add(start, n), end)
    }

    /// An unresolved length must never become a pointer scan.
    pub fn input<A, N>(
        args: &[A],
        length: impl FnOnce(&A) -> Option<N>,
        flag: impl FnOnce(&A) -> Option<bool>,
    ) -> Option<CStrInput<N>> {
        match args {
            [_] => Some(CStrInput::Prefix),
            [_, n] => Some(CStrInput::Exact(length(n)?)),
            [_, n, with_nul] => Some(if flag(with_nul)? {
                CStrInput::Exact(length(n)?)
            } else {
                CStrInput::Payload(length(n)?)
            }),
            _ => None,
        }
    }

    /// A single tracked byte can refute a bounded contract. Its end
    /// is exclusive and relative to the start of the selected range.
    pub fn violation<D: Logic>(
        d: &D,
        mode: CStrMode,
        end: &D::Int,
        len: &D::Int,
        nul: D::Bool,
    ) -> Option<D::Bool>
    where
        D::Bool: Clone + std::ops::Not<Output = D::Bool>,
    {
        match mode {
            CStrMode::Prefix => None,
            CStrMode::Payload => Some(d.at_most(end, len) & nul),
            CStrMode::Exact => Some((d.less(end, len) & nul.clone()) | (d.equal(end, len) & !nul)),
        }
    }

    /// Reuse evidence in the same live allocation. Every suffix of an
    /// exact string ends at its unique NUL. A scan supplies no length.
    pub fn evidence<D: Logic>(
        d: &D,
        start: &D::Int,
        requested: &CStrInput<D::Int>,
        base: &D::Int,
        known: &CStrInput<D::Int>,
        implies: impl Fn(D::Bool) -> bool,
    ) -> Option<bool>
    where
        D::Bool: Clone + std::ops::Not<Output = D::Bool>,
    {
        use CStrInput::{Exact, Payload, Prefix};
        match known {
            Prefix => {
                (matches!(requested, Prefix) && implies(d.equal(start, base))).then_some(true)
            }
            Payload(size) => {
                let n = requested.length()?;
                implies(Allocated::covers(d, base, size, start, n))
                    .then_some(matches!(requested, Payload(_)))
            }
            Exact(size) => {
                let end = d.add(base, size);
                if !implies(Self::suffix(d, base, start, &end)) {
                    return None;
                }
                let condition = match requested {
                    Prefix => return Some(true),
                    Exact(n) => Self::exact_end(d, start, n, &end),
                    Payload(n) => Self::payload_before_nul(d, start, n, &end),
                };
                if implies(condition.clone()) {
                    Some(true)
                } else {
                    implies(!condition).then_some(false)
                }
            }
        }
    }
}
