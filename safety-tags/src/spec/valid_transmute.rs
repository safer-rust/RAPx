use super::ValidTransmute;
use crate::layout::Bits;

impl ValidTransmute {
    /// Check universal representation compatibility. Equal sizes alone do not
    /// establish validity for a restricted destination.
    pub fn check(
        identical: bool,
        source: (Option<u64>, Bits),
        destination: (Option<u64>, Bits),
    ) -> Option<bool> {
        if identical {
            return Some(true);
        }
        if source.0? != destination.0? {
            return Some(false);
        }
        match (source.1, destination.1) {
            (Bits::Any | Bits::Restricted, Bits::Any) => Some(true),
            (Bits::Any, Bits::Restricted) => Some(false),
            _ => None,
        }
    }
}

pub struct ValidTransmuteEvidence {
    pub identical: bool,
    pub source: (Option<u64>, Bits),
    pub destination: (Option<u64>, Bits),
}

impl<T: Copy + Eq, D, R> super::ValidTransmuteArgs<'_, T, D, R> {
    pub(super) fn check_evidence(&self, evidence: ValidTransmuteEvidence) -> Option<bool> {
        ValidTransmute::check(evidence.identical, evidence.source, evidence.destination)
    }
}
