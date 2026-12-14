//! Periodic verification progress while the compiler thread is busy.

use std::{
    sync::{Mutex, mpsc},
    thread,
    time::{Duration, Instant},
};

use crate::limit::VERIFY_PROGRESS_INTERVAL_SECS;

pub(super) struct VerifyProgress {
    phase: Mutex<String>,
}

impl VerifyProgress {
    pub(super) fn run<T>(label: &str, work: impl FnOnce(&Self) -> T) -> T {
        let progress = Self {
            phase: Mutex::new("preparing".to_owned()),
        };
        let (done, finished) = mpsc::channel::<()>();
        let started = Instant::now();
        let interval = Duration::from_secs(VERIFY_PROGRESS_INTERVAL_SECS);
        thread::scope(|scope| {
            let progress = &progress;
            scope.spawn(move || {
                while let Err(mpsc::RecvTimeoutError::Timeout) = finished.recv_timeout(interval) {
                    let phase = progress.phase.lock().unwrap().clone();
                    rap_info!(
                        "[rapx::verify] Still working on {label} ({phase}, {:.1}s elapsed)",
                        started.elapsed().as_secs_f64(),
                    );
                }
            });
            // Keep the sender inside the scope so unwinding also stops the reporter.
            let done = done;
            let result = work(progress);
            drop(done);
            result
        })
    }

    pub(super) fn set_phase(&self, phase: impl Into<String>) {
        let phase = phase.into();
        *self.phase.lock().unwrap() = phase;
    }
}
