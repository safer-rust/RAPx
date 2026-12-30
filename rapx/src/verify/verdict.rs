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
        let (mut failed, mut unknown) = (0, 0);
        for (obligation, required) in rows {
            let status = required.unwrap_or(Soundness::Sound);
            unknown += usize::from(status == Soundness::Unknown);
            failed += usize::from(status == Soundness::Failed);
            if matches!(obligation, Obligation::Loop(_)) {
                let proof = loop_proof.get_or_insert(Soundness::Sound);
                *proof = proof.join(status);
            } else {
                has_other = true;
            }
        }
        let verdict = if failed > 0 {
            Verdict::Unsound { failed, unknown }
        } else if limits.timed_out || unknown > 0 || limits.assumed_loop_contract {
            Verdict::Unknown { unproved: unknown }
        } else if limits.has_coverage_limit() {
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
