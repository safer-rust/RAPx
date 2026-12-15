use std::{
    fmt::Write as _,
    io::{self, Write},
};
use unicode_width::{UnicodeWidthChar, UnicodeWidthStr};

use super::{TERMINAL, supports_redraw};

pub fn terminal_size() -> (usize, usize) {
    #[cfg(unix)]
    {
        use std::os::fd::AsRawFd;

        let fd = TERMINAL
            .get()
            .map_or(libc::STDERR_FILENO, AsRawFd::as_raw_fd);
        // SAFETY: ioctl writes the dimensions into a valid winsize buffer.
        let mut size: libc::winsize = unsafe { std::mem::zeroed() };
        if unsafe { libc::ioctl(fd, libc::TIOCGWINSZ, &mut size) } == 0 {
            return (
                if size.ws_col == 0 {
                    80
                } else {
                    size.ws_col.into()
                },
                if size.ws_row == 0 {
                    24
                } else {
                    size.ws_row.into()
                },
            );
        }
    }
    (80, 24)
}

#[derive(Clone, Copy)]
pub enum Tone {
    Normal,
    Border,
    Accent,
    Muted,
    Success,
    Warning,
}

#[derive(Default)]
pub struct Line(pub(super) String);

impl Line {
    pub fn text(text: &str, tone: Tone, width: usize) -> Self {
        let mut line = Self::default();
        line.push(&clip(text, width), tone);
        line
    }

    pub fn append(&mut self, other: Self) {
        self.0.push_str(&other.0);
    }

    pub fn write(&self, output: &mut dyn Write) -> io::Result<()> {
        writeln!(output, "{}", self.0)
    }

    fn push(&mut self, text: &str, tone: Tone) {
        let color = match tone {
            Tone::Normal => "",
            Tone::Border => "\x1b[36m",
            Tone::Accent => "\x1b[1;96m",
            Tone::Muted => "\x1b[2m",
            Tone::Success => "\x1b[32m",
            Tone::Warning => "\x1b[1;33m",
        };
        if color.is_empty() || std::env::var_os("NO_COLOR").is_some() || !supports_redraw() {
            self.0.push_str(text);
        } else {
            let _ = write!(self.0, "{color}{text}\x1b[0m");
        }
    }
}

fn clip(text: &str, width: usize) -> String {
    let clean = strip_ansi(text);
    if clean.width() <= width {
        return clean;
    }
    if width == 0 {
        return String::new();
    }
    let mut remaining = width - 1;
    let mut result = String::new();
    for ch in clean.chars() {
        let len = ch.width().unwrap_or(0);
        if len > remaining {
            break;
        }
        remaining -= len;
        result.push(ch);
    }
    result.push('…');
    result
}

/// Three or more terminal rows with matching left and right borders.
pub fn panel(title: &str, width: usize, body: &[(String, Tone)]) -> Vec<Line> {
    if width < 8 {
        let mut rows = vec![Line::text(title, Tone::Accent, width)];
        rows.extend(
            body.iter()
                .map(|(text, tone)| Line::text(text, *tone, width)),
        );
        return rows;
    }
    let title = clip(title, width - 6);
    let mut top = Line::default();
    top.push("╭─ ", Tone::Border);
    top.push(&title, Tone::Accent);
    top.push(
        &format!(" {}╮", "─".repeat(width - 5 - title.width())),
        Tone::Border,
    );
    let mut rows = vec![top];
    for (text, tone) in body {
        let content = clip(text, width - 4);
        let mut row = Line::default();
        row.push("│ ", Tone::Border);
        row.push(&content, *tone);
        row.push(
            &format!(
                "{} │",
                " ".repeat((width - 4).saturating_sub(content.width()))
            ),
            Tone::Border,
        );
        rows.push(row);
    }
    rows.push(Line::text(
        &format!("╰{}╯", "─".repeat(width - 2)),
        Tone::Border,
        width,
    ));
    rows
}

pub fn strip_ansi(text: &str) -> String {
    let mut result = String::new();
    let mut chars = text.chars().peekable();
    while let Some(ch) = chars.next() {
        if ch == '\x1b' && chars.next_if_eq(&'[').is_some() {
            for ch in chars.by_ref() {
                if ('@'..='~').contains(&ch) {
                    break;
                }
            }
        } else if !ch.is_control() {
            result.push(ch);
        }
    }
    result
}
