//! Aggregate proof results without depending on report formatting.
use super::{
    FunctionResults,
    report::{Obligation, PropertyCheckResult, Soundness, VerificationLimits},
};
use crate::contract::ContractKind;

pub(super) enum FunctionVerdict {
    MissingContract,
    NoProperties,
    Checked(Assessment),
}

impl FunctionResults<'_> {
    pub(super) fn verdict(&self) -> Option<FunctionVerdict> {
        if self.missing_target_contract {
            return Some(FunctionVerdict::MissingContract);
        }
        if self.results.is_empty()
            && self.generic_failures.is_empty()
            && !self.limits.has_coverage_limit()
            && !self.limits.assumed_loop_contract
            && !self.limits.timed_out
        {
            // No report was produced for a target with pending obligations.
            return (!self.has_obligations).then_some(FunctionVerdict::NoProperties);
        }
        // Failures from a timed-out generic attempt are diagnostic only.
        Some(FunctionVerdict::Checked(Assessment::new(
            &self.results,
            self.limits,
        )))
    }
}

#[derive(Debug, PartialEq, Eq)]
pub(super) enum Verdict {
    Sound,
    LikelySound,
    Unsound { failed: usize, unknown: usize },
    Unknown { unproved: usize },
}

pub(super) struct Assessment {
    pub verdict: Verdict,
    pub loop_proof: Option<Soundness>,
    pub mixed: bool,
    pub limits: VerificationLimits,
}

impl PropertyCheckResult<'_> {
    pub(super) fn required_soundness(&self) -> Option<Soundness> {
        (self.property.contract_kind() != ContractKind::Option_).then(|| self.result.soundness())
    }
}

impl Assessment {
    pub(super) fn new(results: &[PropertyCheckResult<'_>], limits: VerificationLimits) -> Self {
        Self::aggregate(
            results
                .iter()
                .map(|row| (&row.obligation, row.required_soundness())),
            limits,
        )
    }

    fn aggregate<'a>(
        rows: impl Iterator<Item = (&'a Obligation, Option<Soundness>)>,
        limits: VerificationLimits,
    ) -> Self {
        let mut loop_proof = None;
        let mut has_other = false;
        let (mut failed, mut unknown, mut loop_unknown) = (0, 0, 0);
        for (obligation, required) in rows {
            let status = required.unwrap_or(Soundness::Sound);
            failed += usize::from(status == Soundness::Failed);
            if matches!(obligation, Obligation::Loop(_)) {
                let proof = loop_proof.get_or_insert(Soundness::Sound);
                *proof = proof.join(status);
                loop_unknown += usize::from(status == Soundness::Unknown);
            } else {
                has_other = true;
                unknown += usize::from(status == Soundness::Unknown);
            }
        }
        // In mixed reports inconclusive loop proofs are reported separately.
        // A demonstrated loop violation always fails the function.
        if !has_other {
            unknown += loop_unknown;
        }
        let verdict = if failed > 0 {
            Verdict::Unsound { failed, unknown }
        } else if limits.timed_out || unknown > 0 {
            Verdict::Unknown { unproved: unknown }
        } else if limits.has_coverage_limit() || limits.assumed_loop_contract {
            Verdict::LikelySound
        } else {
            Verdict::Sound
        };
        Self {
            verdict,
            loop_proof,
            mixed: has_other && loop_proof.is_some(),
            limits,
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::verify::report::{ExitKind, LoopContract};
    use Soundness::{Failed, Sound, Unknown};

    #[test]
    fn obligation_kind_controls_loop_verdict() {
        let call = Obligation::Checkpoint("loop contracts(bb1)".into(), None);
        let exit = Obligation::Exit(ExitKind::Invariant);
        let contract = Obligation::Loop(LoopContract::Annotation("invariant".into()));
        let assess = |rows: &[(&Obligation, Option<Soundness>)]| {
            Assessment::aggregate(rows.iter().copied(), VerificationLimits::default())
        };
        let ordinary = assess(&[(&call, Some(Unknown)), (&exit, Some(Sound))]);
        assert_eq!(ordinary.loop_proof, None);
        assert_eq!(ordinary.verdict, Verdict::Unknown { unproved: 1 });

        let alone = assess(&[(&contract, Some(Unknown))]);
        assert_eq!(alone.verdict, Verdict::Unknown { unproved: 1 });
        let mixed = assess(&[(&contract, Some(Unknown)), (&exit, Some(Sound))]);
        assert_eq!(mixed.loop_proof, Some(Unknown));
        assert_eq!(mixed.verdict, Verdict::Sound);
        let failed = assess(&[(&contract, Some(Failed)), (&call, Some(Unknown))]);
        assert_eq!(
            failed.verdict,
            Verdict::Unsound {
                failed: 1,
                unknown: 1
            }
        );
    }

    #[test]
    fn failure_precedes_timeout_and_coverage_limits() {
        let call = Obligation::Checkpoint("read".into(), None);
        let assess = |status, timed_out| {
            let limits = VerificationLimits {
                path_limited: true,
                timed_out,
                ..Default::default()
            };
            Assessment::aggregate([(&call, status)].into_iter(), limits).verdict
        };
        assert_eq!(assess(Some(Sound), false), Verdict::LikelySound);
        assert_eq!(
            assess(Some(Unknown), false),
            Verdict::Unknown { unproved: 1 }
        );
        assert_eq!(assess(None, true), Verdict::Unknown { unproved: 0 });
        assert_eq!(
            assess(Some(Failed), true),
            Verdict::Unsound {
                failed: 1,
                unknown: 0
            }
        );
    }
}
