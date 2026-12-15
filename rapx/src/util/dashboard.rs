//! A terminal view of active analysis targets. Workers only update state.

use std::{
    collections::BTreeMap,
    fmt::Write as _,
    fs::File,
    io::{self, IsTerminal, Write},
    sync::{
        Mutex, OnceLock,
        atomic::{AtomicBool, Ordering},
        mpsc,
    },
    thread::{self, JoinHandle},
    time::{Duration, Instant},
};
mod layout;
pub mod summary;
pub use layout::{Line, Tone, panel, strip_ansi, terminal_size};

static ENABLED: AtomicBool = AtomicBool::new(false);
static ACTIVE: Mutex<Option<View>> = Mutex::new(None);
static TERMINAL: OnceLock<File> = OnceLock::new();
const REFRESH: Duration = Duration::from_millis(250);
const MAX_ROWS: usize = 5;

struct View {
    title: &'static str,
    started: Instant,
    total: Option<usize>,
    finished: usize,
    timed_out: usize,
    next_id: usize,
    tasks: BTreeMap<usize, Target>,
    diagnostics: Vec<String>,
    last_diagnostic: Option<String>,
    frame: Frame,
}

struct Target {
    name: String,
    phase: String,
    started: Instant,
}

/// Enable the view only for interactive terminal output.
pub fn enable(requested: bool) {
    if !requested || !supports_redraw() || std::env::var_os("RAPX_PROGRESS_LINE_ONLY").is_some() {
        return;
    }
    // Cargo captures its compiler's stderr. Use the controlling terminal
    // only when the outer wrapper confirmed interactive output.
    #[cfg(unix)]
    if std::env::var_os("RAPX_PROGRESS_TERMINAL").is_some()
        && let Ok(terminal) = std::fs::OpenOptions::new().write(true).open("/dev/tty")
    {
        let _ = TERMINAL.set(terminal);
    }
    ENABLED.store(
        io::stderr().is_terminal() || TERMINAL.get().is_some(),
        Ordering::Relaxed,
    );
}

pub fn supports_redraw() -> bool {
    !std::env::var("TERM").is_ok_and(|term| term.is_empty() || term == "dumb")
}

/// Redraw a block without changing the terminal's input mode.
#[derive(Default)]
pub struct Frame {
    lines: usize,
    fullscreen: bool,
}

impl Frame {
    pub fn fullscreen() -> Self {
        Self {
            fullscreen: true,
            ..Self::default()
        }
    }

    fn clear_sequence(&self, text: &mut String) {
        if self.fullscreen {
            text.push_str("\x1b[H\x1b[J");
        } else if self.lines != 0 {
            let _ = write!(text, "\r\x1b[{}A\x1b[J", self.lines);
        }
    }

    pub fn clear(&mut self, output: &mut dyn Write) -> io::Result<()> {
        let mut text = String::new();
        self.clear_sequence(&mut text);
        output.write_all(text.as_bytes())?;
        self.lines = 0;
        Ok(())
    }

    pub fn draw(&mut self, output: &mut dyn Write, rows: &[Line]) -> io::Result<()> {
        let mut text = String::new();
        self.clear_sequence(&mut text);
        // Keep each row on a single terminal line.
        text.push_str("\x1b[?7l");
        for row in rows {
            let _ = writeln!(text, "\r\x1b[2K{}", row.0);
        }
        text.push_str("\x1b[?7h");
        output.write_all(text.as_bytes())?;
        self.lines = rows.len();
        output.flush()
    }
}

pub fn banner(section: &str) -> String {
    format!("╭─ RAPx  v{} ── {section}", env!("CARGO_PKG_VERSION"))
}

fn with_terminal(write: impl FnOnce(&mut dyn Write)) {
    if let Some(mut terminal) = TERMINAL.get() {
        write(&mut terminal);
    } else {
        write(&mut io::stderr().lock());
    }
}

pub(crate) struct Dashboard {
    stop: mpsc::Sender<()>,
    renderer: Option<JoinHandle<()>>,
}

impl Dashboard {
    pub(crate) fn start(title: &'static str) -> Option<Self> {
        if !ENABLED.load(Ordering::Relaxed) {
            return None;
        }
        let mut active = ACTIVE.lock().unwrap();
        if active.is_some() {
            return None;
        }
        let (stop, finished) = mpsc::channel();
        let renderer = thread::Builder::new()
            .name("rapx-dashboard".into())
            .spawn(move || {
                while let Err(mpsc::RecvTimeoutError::Timeout) = finished.recv_timeout(REFRESH) {
                    if let Some(view) = ACTIVE.lock().unwrap().as_mut() {
                        with_terminal(|output| view.render(output));
                    }
                }
            })
            .ok()?;
        *active = Some(View {
            title,
            started: Instant::now(),
            total: None,
            finished: 0,
            timed_out: 0,
            next_id: 0,
            tasks: BTreeMap::new(),
            diagnostics: Vec::new(),
            last_diagnostic: None,
            frame: if std::env::var("RAPX_PROGRESS_TERMINAL").as_deref() == Ok("fullscreen") {
                Frame::fullscreen()
            } else {
                Frame::default()
            },
        });
        Some(Self {
            stop,
            renderer: Some(renderer),
        })
    }

    pub(crate) fn set_total(&self, total: usize) {
        if let Some(view) = ACTIVE.lock().unwrap().as_mut() {
            view.total = Some(total);
        }
    }

    /// Account for targets covered by a generic proof or skipped by policy.
    pub(crate) fn skip(count: usize) {
        if ENABLED.load(Ordering::Relaxed)
            && let Some(view) = ACTIVE.lock().unwrap().as_mut()
        {
            view.finished += count;
        }
    }
}

impl Drop for Dashboard {
    fn drop(&mut self) {
        let _ = self.stop.send(());
        if let Some(renderer) = self.renderer.take() {
            let _ = renderer.join();
        }
        let mut active = ACTIVE.lock().unwrap();
        if let Some(mut view) = active.take() {
            if view.frame.fullscreen {
                // Cargo retains stderr so the summary survives leaving its screen.
                view.write_summary(&mut io::stderr().lock());
            } else {
                with_terminal(|output| {
                    let _ = view.frame.clear(output);
                    view.write_summary(output);
                    let _ = output.flush();
                });
            }
            let mut output = io::stderr().lock();
            for diagnostic in view.diagnostics {
                let _ = writeln!(output, "{diagnostic}");
            }
            let _ = output.flush();
        }
    }
}

pub(crate) struct Task(usize);

impl Task {
    pub(crate) fn start(name: impl FnOnce() -> String, phase: &str) -> Option<Self> {
        if !ENABLED.load(Ordering::Relaxed) {
            return None;
        }
        let name = name();
        let mut active = ACTIVE.lock().unwrap();
        let view = active.as_mut()?;
        let id = view.next_id;
        view.next_id += 1;
        view.tasks.insert(
            id,
            Target {
                name,
                phase: phase.into(),
                started: Instant::now(),
            },
        );
        Some(Self(id))
    }

    pub(crate) fn set_phase(&self, phase: &str) {
        if let Some(target) = ACTIVE
            .lock()
            .unwrap()
            .as_mut()
            .and_then(|view| view.tasks.get_mut(&self.0))
        {
            target.phase = phase.into();
        }
    }

    pub(crate) fn mark_timeout(&self) {
        if let Some(view) = ACTIVE.lock().unwrap().as_mut() {
            view.timed_out += 1;
        }
    }
}

impl Drop for Task {
    fn drop(&mut self) {
        if let Some(view) = ACTIVE.lock().unwrap().as_mut()
            && view.tasks.remove(&self.0).is_some()
        {
            view.finished += 1;
        }
    }
}

/// Full-screen runs capture stderr in the report, separately from the terminal.
pub(super) fn write_log(record: &log::Record<'_>) {
    if ENABLED.load(Ordering::Relaxed) {
        let mut active = ACTIVE.lock().unwrap();
        if let Some(view) = active.as_mut() {
            if record.level() <= log::Level::Warn {
                let message = record.args().to_string();
                if view.frame.fullscreen {
                    view.last_diagnostic = Some(message);
                } else {
                    view.diagnostics.push(message);
                }
            }
            if !view.frame.fullscreen {
                return;
            }
        }
    }
    let _ = writeln!(io::stderr().lock(), "{}", record.args());
}

impl View {
    fn write_summary(&self, output: &mut dyn Write) {
        if let Some(total) = self.total.filter(|&total| total > 0) {
            let _ = writeln!(
                output,
                "RAPx {}   {}/{} done, {} timed out   {:.1}s elapsed",
                self.title,
                self.finished,
                total,
                self.timed_out,
                self.started.elapsed().as_secs_f64(),
            );
        }
    }

    fn render(&mut self, output: &mut dyn Write) {
        if self.total == Some(0) {
            return;
        }
        let (columns, height) = terminal_size();
        let width = columns.min(120);
        let elapsed = format!("{:.1}s elapsed", self.started.elapsed().as_secs_f64());
        let mut title = banner(self.title);
        if width >= 58 {
            let _ = write!(title, "   {elapsed}");
        }
        let mut rows = vec![Line::text(&title, Tone::Accent, width)];
        let mut progress = Vec::new();
        if let Some(total) = self.total {
            progress.push((
                format!(
                    "{}/{} done   {} active   {} timed out",
                    self.finished,
                    total,
                    self.tasks.len(),
                    self.timed_out
                ),
                if self.timed_out > 0 {
                    Tone::Warning
                } else {
                    Tone::Normal
                },
            ));
            if width >= 50 && height >= 10 {
                let bar_width = (width - 8).min(36);
                let filled =
                    (self.finished.saturating_mul(bar_width) / total.max(1)).min(bar_width);
                progress.push((
                    format!("[{}{}]", "━".repeat(filled), "─".repeat(bar_width - filled)),
                    Tone::Success,
                ));
            }
        } else {
            progress.push(("Collecting targets…".into(), Tone::Muted));
        }
        if width < 58 && height >= 8 {
            progress.push((elapsed, Tone::Muted));
        }

        let available = height.saturating_sub(rows.len() + progress.len() + 2);
        let diagnostic = self
            .last_diagnostic
            .as_ref()
            .or_else(|| self.diagnostics.last())
            .filter(|_| available >= 7);
        let count = available
            .saturating_sub(if diagnostic.is_some() { 6 } else { 3 })
            .min(MAX_ROWS);
        let mut targets: Vec<_> = self
            .tasks
            .values()
            .take(count)
            .map(|task| {
                (
                    format!(
                        "{:>6.1}s  {}  {}",
                        task.started.elapsed().as_secs_f64(),
                        task.phase,
                        task.name,
                    ),
                    Tone::Normal,
                )
            })
            .collect();
        if count > 0 && self.tasks.len() > count {
            targets.push((
                format!("… {} more active targets", self.tasks.len() - count),
                Tone::Muted,
            ));
        }
        if height >= 5 {
            rows.extend(panel("Progress", width, &progress));
        } else {
            rows.extend(
                progress
                    .iter()
                    .map(|(text, tone)| Line::text(text, *tone, width)),
            );
        }
        if !targets.is_empty() {
            rows.extend(panel("Active targets", width, &targets));
        }
        if let Some(diagnostic) = diagnostic {
            let headline = diagnostic.lines().next().unwrap_or_default();
            // The formatted logger prefixes the diagnostic with ANSI colors.
            let detail = headline.split("|: ").last().unwrap_or(headline);
            rows.extend(panel(
                "Last diagnostic",
                width,
                &[(detail.into(), Tone::Warning)],
            ));
        }
        if self.frame.fullscreen && rows.len() + 1 < height {
            rows.push(Line::text("Ctrl+C cancels analysis", Tone::Muted, width));
        }
        rows.truncate(height.saturating_sub(1));
        let _ = self.frame.draw(output, &rows);
    }
}
