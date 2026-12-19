use rapx::util::dashboard::supports_redraw;
use std::io::{self, Write};

pub(crate) mod input;

#[cfg(unix)]
const LEAVE: &[u8] = b"\x1b[?7h\x1b[?1049l";

/// The Cargo wrapper owns the alternate screen across workspace selection and
/// analysis, including the time spent compiling dependencies.
pub(crate) struct Screen {
    #[cfg(unix)]
    previous: [(libc::c_int, libc::sigaction); 3],
}

impl Screen {
    pub(crate) fn enter() -> io::Result<Option<Self>> {
        if !supports_redraw() {
            return Ok(None);
        }
        #[cfg(not(unix))]
        return Ok(None);
        #[cfg(unix)]
        {
            let mut screen = Self {
                // SAFETY: Zero is a valid initial representation for sigaction.
                previous: unsafe { std::mem::zeroed() },
            };
            for (slot, signal) in
                screen
                    .previous
                    .iter_mut()
                    .zip([libc::SIGINT, libc::SIGTERM, libc::SIGHUP])
            {
                *slot = (signal, install_handler(signal, leave_on_signal)?);
            }
            let mut stderr = io::stderr().lock();
            stderr.write_all(b"\x1b[?1049h\x1b[H\x1b[J")?;
            stderr.flush()?;
            Ok(Some(screen))
        }
    }
}

#[cfg(unix)]
pub(crate) fn install_handler(
    signal: libc::c_int,
    callback: extern "C" fn(libc::c_int),
) -> io::Result<libc::sigaction> {
    // SAFETY: The action and its mask are initialized before sigaction reads
    // them. The old action is written to valid storage.
    unsafe {
        let mut action: libc::sigaction = std::mem::zeroed();
        let mut previous: libc::sigaction = std::mem::zeroed();
        action.sa_sigaction = callback as *const () as usize;
        libc::sigemptyset(&mut action.sa_mask);
        if libc::sigaction(signal, &action, &mut previous) != 0 {
            return Err(io::Error::last_os_error());
        }
        Ok(previous)
    }
}

impl Drop for Screen {
    fn drop(&mut self) {
        #[cfg(unix)]
        {
            let mut stderr = io::stderr().lock();
            let _ = stderr.write_all(LEAVE);
            let _ = stderr.flush();
            for (signal, action) in &self.previous {
                if *signal != 0 {
                    // SAFETY: This action was previously returned by sigaction
                    // for the same signal.
                    unsafe { libc::sigaction(*signal, action, std::ptr::null_mut()) };
                }
            }
        }
    }
}

#[cfg(unix)]
extern "C" fn leave_on_signal(signal: libc::c_int) {
    input::restore_terminal();
    // SAFETY: write and _exit are async-signal-safe. LEAVE is static storage.
    unsafe {
        libc::write(libc::STDERR_FILENO, LEAVE.as_ptr().cast(), LEAVE.len());
        libc::_exit(128 + signal);
    }
}
