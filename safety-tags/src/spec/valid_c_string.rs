use super::{Allocated, ValidCString};
use crate::formula::Logic;
use crate::strings::{CStrInput, CStrMode};

impl ValidCString {
    /// Checked before scanning a tracked byte range. A dead allocation fails.
    /// Use the first decisive contract in recording order. If no contract
    /// applies, the caller can continue with byte evidence.
    pub fn check_range<D: Logic>(
        d: &D,
        dead: bool,
        start: &D::Int,
        requested: &CStrInput<D::Int>,
        recorded: &[(D::Int, CStrInput<D::Int>)],
        implies: impl Fn(D::Bool) -> bool,
    ) -> Option<bool>
    where
        D::Bool: Clone + std::ops::Not<Output = D::Bool>,
    {
        if dead {
            return Some(false);
        }
        recorded.iter().find_map(|(base, known)| {
            Self::check_evidence(d, start, requested, base, known, &implies)
        })
    }

    /// An unresolved length must never become a pointer scan.
    pub fn input<A, N>(
        args: &[A],
        length: impl FnOnce(&A) -> Option<N>,
        flag: impl FnOnce(&A) -> Option<bool>,
    ) -> Option<CStrInput<N>> {
        let (n, with_nul) = match args {
            [_] => (None, None),
            [_, n] => (Some(n), None),
            [_, n, with_nul] => (Some(n), Some(flag(with_nul)?)),
            _ => return None,
        };
        Self::resolve_input(n, with_nul, length)
    }

    fn resolve_input<A, N>(
        n: Option<&A>,
        with_nul: Option<bool>,
        length: impl FnOnce(&A) -> Option<N>,
    ) -> Option<CStrInput<N>> {
        match (n, with_nul) {
            (None, None) => Some(CStrInput::Prefix),
            (Some(n), Some(false)) => Some(CStrInput::Payload(length(n)?)),
            (Some(n), _) => Some(CStrInput::Exact(length(n)?)),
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
    pub fn check_evidence<D: Logic>(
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
                implies(Allocated::check_subrange(d, base, size, start, n))
                    .then_some(matches!(requested, Payload(_)))
            }
            Exact(size) => {
                let end = d.add(base, size);
                // A suffix must start in the known range and include its NUL.
                if !implies(d.at_most(base, start) & d.less(start, &end)) {
                    return None;
                }
                let condition = match requested {
                    Prefix => return Some(true),
                    Exact(n) => d.equal(&d.add(start, n), &end),
                    Payload(n) => d.at_most(&d.zero(), n) & d.less(&d.add(start, n), &end),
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

/// All requested bytes, or a readable prefix ending at the first NUL.
/// Return no evidence for an incomplete scan.
pub struct ValidCStringEvidence<I> {
    pub bytes: Vec<I>,
}

impl ValidCString {
    pub fn check_with<L: Logic, T, D, R, H: super::CheckHost<T, D, R, L::Int>>(
        logic: &L,
        host: &H,
        args: &super::ValidCStringArgs<'_, T, D, R>,
    ) -> Option<L::Bool>
    where
        L::Bool: std::ops::Not<Output = L::Bool>,
    {
        let evidence = match args {
            super::ValidCStringArgs::Scan(args) => host.resolve_valid_c_string_scan(args)?,
            super::ValidCStringArgs::Bytes(args) => host.resolve_valid_c_string_bytes(args)?,
        };
        let mode = args.input(|_| Some(()))?.mode();
        Some(mode.condition(
            evidence.bytes.iter().map(|v| logic.equal(v, &logic.zero())),
            !logic.truth(),
        ))
    }
}

impl<'a, T, D, R> super::ValidCStringArgs<'a, T, D, R> {
    pub fn target(&self) -> &'a crate::ir::PropertyArg<T, D, R> {
        match self {
            Self::Scan(args) => args.p,
            Self::Bytes(args) => args.p,
        }
    }

    /// An explicit length must resolve before selecting a bounded check.
    pub fn input<N>(
        &self,
        length: impl FnOnce(&crate::ir::ContractExpr<T, D>) -> Option<N>,
    ) -> Option<CStrInput<N>> {
        match self {
            Self::Scan(_) => Some(CStrInput::Prefix),
            Self::Bytes(args) => ValidCString::resolve_input(Some(args.n), args.with_nul, length),
        }
    }
}
