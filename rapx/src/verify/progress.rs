//! Live dashboard phases and optional debug heartbeats.

use std::{
    sync::{Mutex, mpsc},
    thread,
    time::{Duration, Instant},
};

use crate::limit::VERIFY_PROGRESS_INTERVAL_SECS;
use crate::util::dashboard::Task;

pub(super) struct VerifyProgress<'a> {
    phase: Option<Mutex<String>>,
    task: Option<&'a Task>,
}

impl<'a> VerifyProgress<'a> {
    pub(super) fn run<T>(label: &str, task: Option<&'a Task>, work: impl FnOnce(&Self) -> T) -> T {
        let progress = Self {
            phase: (task.is_none() && log::log_enabled!(log::Level::Debug))
                .then(|| Mutex::new("preparing".to_owned())),
            task,
        };
        let Some(phase) = &progress.phase else {
            return work(&progress);
        };
        let (done, finished) = mpsc::channel::<()>();
        let started = Instant::now();
        let interval = Duration::from_secs(VERIFY_PROGRESS_INTERVAL_SECS);
        thread::scope(|scope| {
            let progress = &progress;
            scope.spawn(move || {
                while let Err(mpsc::RecvTimeoutError::Timeout) = finished.recv_timeout(interval) {
                    let phase = phase.lock().unwrap().clone();
                    rap_debug!(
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
        if let Some(task) = self.task {
            task.set_phase(&phase.into());
        } else if let Some(current) = &self.phase {
            *current.lock().unwrap() = phase.into();
        }
    }
}
