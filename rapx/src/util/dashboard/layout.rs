use std::{
    fmt::Write as _,
    io::{self, Write},
};
use unicode_width::{UnicodeWidthChar, UnicodeWidthStr};

use super::{TERMINAL, banner, supports_redraw};

pub const COMMANDS: [(&str, &str); 5] = [
    ("audit", "API stats and docs"),
    ("deslopify", "Redundant code"),
    ("check", "Memory checks"),
    ("verify", "Safety contracts"),
    ("perf", "Performance findings"),
];
pub const WORKSPACE_PAGE_SIZE: usize = 7;
pub const LAUNCHER_HEADER_ENV: &str = "RAPX_DASHBOARD_LAUNCHER_HEADER";

#[derive(serde::Serialize, serde::Deserialize)]
pub struct LauncherHeader {
    pub workspace_labels: Vec<String>,
    pub workspace_count: usize,
}

impl LauncherHeader {
    pub fn rows(&self, width: usize, height: usize) -> Vec<Line> {
        if height < 10 {
            return Vec::new();
        }
        let mut rows = vec![Line::text(
            &banner("Workspace launcher"),
            Tone::Accent,
            width,
        )];
        let side_by_side = width >= 68;
        let room = height.saturating_sub(if side_by_side { 13 } else { 19 });
        if room < COMMANDS.len() {
            rows.push(Line::text(
                "Commands: audit  deslopify  check  verify  perf",
                Tone::Normal,
                width,
            ));
            rows.push(Line::text(
                &format!("Discovered Cargo workspaces: {}", self.workspace_count),
                Tone::Muted,
                width,
            ));
            return rows;
        }
        let mut workspaces: Vec<_> = self
            .workspace_labels
            .iter()
            .take(room)
            .cloned()
            .map(|label| (label, Tone::Normal))
            .collect();
        let hidden = self.workspace_count.saturating_sub(workspaces.len());
        if hidden > 0
            && let Some((last, _)) = workspaces.last_mut()
        {
            let _ = write!(last, "  (+{hidden} more)");
        }
        rows.extend(workspace_panels(width, workspaces));
        rows
    }
}

pub fn workspace_panels(width: usize, mut workspaces: Vec<(String, Tone)>) -> Vec<Line> {
    if width < 68 {
        let mut rows = panel(
            "Commands",
            width,
            &[
                ("1 audit   2 deslopify".into(), Tone::Normal),
                ("3 check   4 verify".into(), Tone::Normal),
                ("5 perf".into(), Tone::Normal),
            ],
        );
        rows.extend(panel("Discovered Cargo workspaces", width, &workspaces));
        return rows;
    }
    let mut commands: Vec<_> = COMMANDS
        .iter()
        .enumerate()
        .map(|(i, (name, detail))| (format!("{}  {name:<11} {detail}", i + 1), Tone::Normal))
        .collect();
    let height = commands.len().max(workspaces.len());
    commands.resize(height, (String::new(), Tone::Normal));
    workspaces.resize(height, (String::new(), Tone::Normal));
    let left = panel("Commands", 37, &commands);
    let right = panel("Discovered Cargo workspaces", width - 38, &workspaces);
    left.into_iter()
        .zip(right)
        .map(|(mut left, right)| {
            left.append(Line::text(" ", Tone::Normal, 1));
            left.append(right);
            left
        })
        .collect()
}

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
