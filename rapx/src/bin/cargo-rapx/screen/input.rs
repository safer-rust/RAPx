//! Single-key input for selection lists. Other prompts use normal line input.
use std::io::{self, Read};

#[cfg(unix)]
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};

#[cfg(unix)]
static ACTIVE: AtomicBool = AtomicBool::new(false);
#[cfg(unix)]
static SAVED_FLAGS: AtomicUsize = AtomicUsize::new(0);
#[cfg(unix)]
static SAVED_CONTROL: AtomicUsize = AtomicUsize::new(0);

pub(crate) struct KeyInput;

impl KeyInput {
    pub(crate) fn enter() -> io::Result<Option<Self>> {
        #[cfg(not(unix))]
        return Ok(None);
        #[cfg(unix)]
        {
            let mut mode = terminal_mode()?;
            SAVED_FLAGS.store(mode.c_lflag as usize, Ordering::Relaxed);
            SAVED_CONTROL.store(
                usize::from(mode.c_cc[libc::VMIN]) | (usize::from(mode.c_cc[libc::VTIME]) << 8),
                Ordering::Relaxed,
            );
            mode.c_lflag &= !(libc::ICANON | libc::ECHO);
            mode.c_cc[libc::VMIN] = 1;
            mode.c_cc[libc::VTIME] = 0;
            ACTIVE.store(true, Ordering::Release);
            let guard = Self;
            set_terminal_mode(&mode)?;
            Ok(Some(guard))
        }
    }

    pub(crate) fn read(&self) -> io::Result<Key> {
        Ok(match self.read_text()? {
            Key::Byte(byte) => match byte {
                b'0'..=b'9' => Key::Digit(char::from(byte)),
                b'n' => Key::NextPage,
                b'p' => Key::PreviousPage,
                b'h' => Key::Left,
                b'l' => Key::Right,
                b'q' => Key::Quit,
                _ => Key::Other,
            },
            key => key,
        })
    }

    pub(crate) fn read_text(&self) -> io::Result<Key> {
        let mut bytes = io::stdin().lock().bytes();
        let mut next = || bytes.next().transpose();
        let Some(mut byte) = next()? else {
            return Ok(Key::Quit);
        };
        // Accept arrows in both normal and application cursor-key modes.
        if byte == b'\x1b' {
            byte = next()?.unwrap_or(4);
            if matches!(byte, b'[' | b'O') {
                let first = next()?;
                let mut part = first;
                let mut length = 0;
                while let Some(last) = part {
                    if (b'@'..=b'~').contains(&last) {
                        return Ok(match last {
                            b'A' => Key::Up,
                            b'B' => Key::Down,
                            b'C' => Key::Right,
                            b'D' => Key::Left,
                            b'~' if byte == b'[' && length == 1 && first == Some(b'5') => {
                                Key::PreviousPage
                            }
                            b'~' if byte == b'[' && length == 1 && first == Some(b'6') => {
                                Key::NextPage
                            }
                            _ => Key::Other,
                        });
                    }
                    length += 1;
                    part = next()?;
                }
                return Ok(Key::Quit);
            }
        }
        Ok(match byte {
            b'\r' | b'\n' => Key::Confirm,
            b'\x7f' | b'\x08' => Key::Backspace,
            4 => Key::Quit,
            byte if !byte.is_ascii_control() => Key::Byte(byte),
            _ => Key::Other,
        })
    }
}

impl Drop for KeyInput {
    fn drop(&mut self) {
        #[cfg(unix)]
        restore_terminal();
    }
}

pub(crate) enum Key {
    Up,
    Down,
    Left,
    Right,
    PreviousPage,
    NextPage,
    Confirm,
    Digit(char),
    Byte(u8),
    Backspace,
    Quit,
    Other,
}

#[cfg(unix)]
fn terminal_mode() -> io::Result<libc::termios> {
    // SAFETY: tcgetattr fills the termios at a valid output pointer.
    let mut mode = unsafe { std::mem::zeroed() };
    if unsafe { libc::tcgetattr(libc::STDIN_FILENO, &mut mode) } != 0 {
        return Err(io::Error::last_os_error());
    }
    Ok(mode)
}

#[cfg(unix)]
fn set_terminal_mode(mode: &libc::termios) -> io::Result<()> {
    // SAFETY: mode is initialized and points to live storage.
    if unsafe { libc::tcsetattr(libc::STDIN_FILENO, libc::TCSANOW, mode) } != 0 {
        return Err(io::Error::last_os_error());
    }
    Ok(())
}

/// Keep this signal-safe so an interrupt can leave the alternate screen.
#[cfg(unix)]
pub(super) fn restore_terminal() {
    if ACTIVE.load(Ordering::Acquire) {
        // SAFETY: tcgetattr and tcsetattr are async-signal-safe, and mode is
        // initialized before it is passed back to tcsetattr.
        let mut mode = unsafe { std::mem::zeroed() };
        if unsafe { libc::tcgetattr(libc::STDIN_FILENO, &mut mode) } != 0 {
            return;
        }
        let saved = SAVED_CONTROL.load(Ordering::Relaxed);
        mode.c_lflag = SAVED_FLAGS.load(Ordering::Relaxed) as libc::tcflag_t;
        mode.c_cc[libc::VMIN] = (saved & 0xff) as libc::cc_t;
        mode.c_cc[libc::VTIME] = (saved >> 8) as libc::cc_t;
        if unsafe { libc::tcsetattr(libc::STDIN_FILENO, libc::TCSANOW, &mode) } == 0 {
            ACTIVE.store(false, Ordering::Release);
        }
    }
}
