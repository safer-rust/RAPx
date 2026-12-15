use std::{
    io,
    process::{Command, ExitStatus},
    time::Duration,
};

pub(super) fn run(
    command: &mut Command,
    refresh: impl FnMut(Duration),
) -> (io::Result<ExitStatus>, bool) {
    #[cfg(unix)]
    {
        let mut cancelled = false;
        let status = unix::run(command, &mut cancelled, refresh);
        (status, cancelled)
    }
    #[cfg(not(unix))]
    {
        let _ = refresh;
        (command.status(), false)
    }
}

#[cfg(unix)]
mod unix {
    use super::*;
    use crate::screen::install_handler;
    use std::{
        os::unix::process::CommandExt,
        process::Stdio,
        sync::atomic::{AtomicBool, Ordering},
        thread,
        time::Instant,
    };

    static INTERRUPTED: AtomicBool = AtomicBool::new(false);
    const POLL_INTERVAL: Duration = Duration::from_millis(40);
    const REFRESH: Duration = Duration::from_millis(250);
    const INTERRUPT_GRACE: Duration = Duration::from_millis(750);

    struct InterruptHandler(libc::sigaction);

    impl Drop for InterruptHandler {
        fn drop(&mut self) {
            // SAFETY: This action was returned by sigaction for SIGINT.
            unsafe { libc::sigaction(libc::SIGINT, &self.0, std::ptr::null_mut()) };
        }
    }

    extern "C" fn interrupt(_: libc::c_int) {
        INTERRUPTED.store(true, Ordering::Relaxed);
    }

    pub(super) fn run(
        command: &mut Command,
        cancelled: &mut bool,
        mut refresh: impl FnMut(Duration),
    ) -> io::Result<ExitStatus> {
        INTERRUPTED.store(false, Ordering::Relaxed);
        let _handler = InterruptHandler(install_handler(libc::SIGINT, interrupt)?);
        // Cargo and its compiler children can be interrupted without signalling
        // the launcher or the shell that owns the terminal.
        let mut child = command.stdin(Stdio::null()).process_group(0).spawn()?;
        let group = child.id() as libc::pid_t;
        let mut deadline = None;
        let started = Instant::now();
        let mut next_refresh = started;
        loop {
            if INTERRUPTED.swap(false, Ordering::Relaxed) && deadline.is_none() {
                *cancelled = true;
                signal_group(group, libc::SIGINT)?;
                deadline = Some(Instant::now() + INTERRUPT_GRACE);
            }
            if let Some(status) = child.try_wait()? {
                return Ok(status);
            }
            if deadline.is_some_and(|deadline| Instant::now() >= deadline) {
                signal_group(group, libc::SIGKILL)?;
                return child.wait();
            }
            let now = Instant::now();
            if now >= next_refresh {
                refresh(started.elapsed());
                next_refresh = now + REFRESH;
            }
            thread::sleep(POLL_INTERVAL);
        }
    }

    fn signal_group(group: libc::pid_t, signal: libc::c_int) -> io::Result<()> {
        // SAFETY: group is the positive PID of the Cargo child started in a
        // new process group. A negative ID signals that group only.
        if unsafe { libc::kill(-group, signal) } != 0 {
            let error = io::Error::last_os_error();
            if error.raw_os_error() != Some(libc::ESRCH) {
                return Err(error);
            }
        }
        Ok(())
    }
}
