//! Aggregate proof results without depending on report formatting.
use super::{
    FunctionResults,
    report::{Obligation, PropertyCheckResult, Soundness, VerificationLimits},
};
use crate::contract::ContractKind;

pub(super) enum FunctionVerdict {
    MissingContract,
    NoProperties,
    NoNormalReturn,
    MissingResults,
    Checked(Assessment),
}

impl FunctionResults<'_> {
    pub(super) fn verdict(&self) -> FunctionVerdict {
        if self.missing_target_contract {
            return FunctionVerdict::MissingContract;
        }
        if self.results.is_empty() && !self.limits.timed_out && !self.limits.assumed_loop_contract {
            if self.missing_attempts > 0 || !self.generic_failures.is_empty() {
                return FunctionVerdict::MissingResults;
            }
            if !self.limits.has_coverage_limit() {
                return if self.no_normal_return {
                    FunctionVerdict::NoNormalReturn
                } else {
                    FunctionVerdict::NoProperties
                };
            }
        }
        // Failures from a timed-out generic attempt are diagnostic only.
        FunctionVerdict::Checked(Assessment::new(
            &self.results,
            self.limits,
            self.missing_attempts,
        ))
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
    pub(super) fn new(
        results: &[PropertyCheckResult<'_>],
        limits: VerificationLimits,
        mut unknown: usize,
    ) -> Self {
        let mut loop_proof = None;
        let mut has_other = false;
        let mut failed = 0;
        for row in results {
            let status = row.required_soundness().unwrap_or(Soundness::Sound);
            unknown += usize::from(status == Soundness::Unknown);
            failed += usize::from(status == Soundness::Failed);
            if matches!(row.obligation, Obligation::Loop(_)) {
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
