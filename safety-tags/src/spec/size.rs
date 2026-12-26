use super::{CheckHost, Size, SizeArgs};
use crate::formula::Logic;

pub struct SizeBytesEvidence<I> {
    pub actual: I,
    pub expected: I,
}

/// Layout facts for the declared `sized` or `unsized` keyword.
pub struct SizeSizednessEvidence {
    pub bytes: Option<u64>,
    pub dynamically_sized: bool,
}

impl Size {
    /// Checked when a host resolves a declared size or sizedness requirement.
    pub fn check_with<L: Logic, T, D, R, H: CheckHost<T, D, R, L::Int>>(
        logic: &L,
        host: &H,
        args: &SizeArgs<'_, T, D, R>,
    ) -> Option<L::Bool>
    where
        L::Bool: std::ops::Not<Output = L::Bool>,
    {
        match args {
            SizeArgs::Bytes(args) => {
                let evidence = host.resolve_size_bytes(args)?;
                Some(Self::bytes(logic, &evidence.actual, &evidence.expected))
            }
            SizeArgs::Sizedness(args) => {
                let evidence = host.resolve_size_sizedness(args)?;
                let holds = Self::check_keyword(
                    args.sizedness,
                    evidence.bytes,
                    evidence.dynamically_sized,
                )?;
                Some(if holds { logic.truth() } else { !logic.truth() })
            }
        }
    }

    /// Checked when a contract specifies an exact size in bytes.
    pub fn bytes<D: Logic>(d: &D, actual: &D::Int, expected: &D::Int) -> D::Bool {
        d.equal(actual, expected)
    }

    /// The historical `sized` keyword requires a known nonzero layout.
    /// Missing layout alone does not prove `unsized`.
    pub fn check_keyword(name: &str, bytes: Option<u64>, dynamically_sized: bool) -> Option<bool> {
        match name {
            "sized" => bytes.map(|n| n != 0),
            "unsized" if dynamically_sized => Some(true),
            _ => None,
        }
    }

    /// Every field must fit even when the complete layout is symbolic.
    pub fn check_fields(expected: u64, fields: impl IntoIterator<Item = Option<u64>>) -> bool {
        fields.into_iter().flatten().all(|n| n <= expected)
    }
}
