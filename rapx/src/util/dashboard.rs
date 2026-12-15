//! A terminal view of active analysis targets. Workers only update state.

use rustc_hir::def_id::{DefId, LOCAL_CRATE};
use rustc_middle::ty::TyCtxt;
use rustc_span::FileName;
use std::{
    collections::{BTreeMap, HashSet},
    fmt::Write as _,
    fs::File,
    io::{self, IsTerminal, Write},
    sync::{
        Mutex, OnceLock,
        atomic::{AtomicBool, Ordering},
        mpsc,
    },
    thread::{self, JoinHandle},
    time::{Duration, Instant, UNIX_EPOCH},
};
mod layout;
pub mod summary;
pub use layout::{
    COMMANDS, LAUNCHER_HEADER_ENV, LauncherHeader, Line, Tone, WORKSPACE_PAGE_SIZE, panel,
    strip_ansi, terminal_size, workspace_panels,
};

static ENABLED: AtomicBool = AtomicBool::new(false);
static ACTIVE: Mutex<Option<View>> = Mutex::new(None);
static TERMINAL: OnceLock<File> = OnceLock::new();
const REFRESH: Duration = Duration::from_millis(250);
const MAX_ROWS: usize = 5;
pub const SCREEN_LOCK: &str = "dashboard.lock";
pub const PACKAGE_SCOPE_ENV: &str = "RAPX_DASHBOARD_PACKAGE_SCOPE";
pub const RUN_STARTED_ENV: &str = "RAPX_DASHBOARD_RUN_STARTED_MS";

struct View {
    title: &'static str,
    crate_name: String,
    package_scope: Option<String>,
    launcher: Option<LauncherHeader>,
    phase: &'static str,
    started: Instant,
    elapsed_before_view: Duration,
    total: Option<usize>,
    finished: usize,
    timed_out: usize,
    next_id: usize,
    tasks: BTreeMap<usize, Target>,
    files: HashSet<String>,
    last_source: Option<String>,
    last_target: Option<String>,
    diagnostics: Vec<String>,
    last_diagnostic: Option<String>,
    frame: Frame,
}

struct Target {
    name: String,
    source: Option<String>,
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

pub fn progress_rows(
    title: &str,
    elapsed: Duration,
    context: &[(String, Tone)],
    progress: &[(String, Tone)],
    (width, height): (usize, usize),
    show_banner: bool,
) -> Vec<Line> {
    let elapsed = format!("{:.1}s elapsed", elapsed.as_secs_f64());
    let title = format!("Command: {title}");
    let mut title = if show_banner { banner(&title) } else { title };
    if width >= 58 {
        let _ = write!(title, "   {elapsed}");
    }
    let mut rows = vec![Line::text(&title, Tone::Accent, width)];
    if width < 58 {
        rows.push(Line::text(&elapsed, Tone::Muted, width));
    }
    if height >= rows.len() + context.len() + progress.len() + 3 {
        rows.extend(
            context
                .iter()
                .map(|(text, tone)| Line::text(text, *tone, width)),
        );
        rows.extend(panel("Progress", width, progress));
    } else {
        let available = height.saturating_sub(rows.len() + 1);
        rows.extend(
            progress
                .iter()
                .chain(context)
                .take(available)
                .map(|(text, tone)| Line::text(text, *tone, width)),
        );
    }
    rows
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
    pub(crate) fn start(title: &'static str, tcx: TyCtxt<'_>) -> Option<Self> {
        if !ENABLED.load(Ordering::Relaxed) {
            return None;
        }
        let mut active = ACTIVE.lock().unwrap();
        if active.is_some() {
            return None;
        }
        let fullscreen = std::env::var("RAPX_PROGRESS_TERMINAL").as_deref() == Ok("fullscreen");
        let screen = if fullscreen {
            let directory = std::env::var_os(summary::DIRECTORY_ENV)?;
            Some(File::open(std::path::PathBuf::from(directory).join(SCREEN_LOCK)).ok()?)
        } else {
            None
        };
        let (stop, finished) = mpsc::channel();
        let renderer = thread::Builder::new()
            .name("rapx-dashboard".into())
            .spawn(move || {
                // One renderer owns the screen until its analysis ends.
                let mut owns_screen = screen.is_none();
                while let Err(mpsc::RecvTimeoutError::Timeout) = finished.recv_timeout(REFRESH) {
                    if let Some(view) = ACTIVE.lock().unwrap().as_mut()
                        && view.total != Some(0)
                        && (owns_screen
                            || screen.as_ref().is_some_and(|file| file.try_lock().is_ok()))
                    {
                        owns_screen = true;
                        with_terminal(|output| view.render(output));
                    }
                }
            })
            .ok()?;
        *active = Some(View {
            title,
            crate_name: tcx.crate_name(LOCAL_CRATE).to_string(),
            package_scope: std::env::var(PACKAGE_SCOPE_ENV).ok(),
            launcher: std::env::var(LAUNCHER_HEADER_ENV)
                .ok()
                .and_then(|header| serde_json::from_str(&header).ok()),
            phase: "Collecting targets…",
            elapsed_before_view: std::env::var(RUN_STARTED_ENV)
                .ok()
                .and_then(|millis| millis.parse().ok())
                .and_then(|millis| UNIX_EPOCH.checked_add(Duration::from_millis(millis)))
                .and_then(|started| started.elapsed().ok())
                .unwrap_or_default(),
            started: Instant::now(),
            total: None,
            finished: 0,
            timed_out: 0,
            next_id: 0,
            tasks: BTreeMap::new(),
            files: HashSet::new(),
            last_source: None,
            last_target: None,
            diagnostics: Vec::new(),
            last_diagnostic: None,
            frame: if fullscreen {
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

    pub(crate) fn set_phase(&self, phase: &'static str) {
        if let Some(view) = ACTIVE.lock().unwrap().as_mut() {
            view.phase = phase;
        }
    }

    pub(crate) fn set_total(&self, total: usize) {
        if let Some(view) = ACTIVE.lock().unwrap().as_mut() {
            view.total = Some(total);
            view.phase = "Analyzing targets";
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
    pub(crate) fn start(tcx: TyCtxt<'_>, def_id: DefId, phase: &str) -> Option<Self> {
        if !ENABLED.load(Ordering::Relaxed) {
            return None;
        }
        let name = tcx.def_path_str(def_id);
        let span = tcx.def_span(def_id).source_callsite();
        let source = if !span.is_dummy()
            && let FileName::Real(file) = tcx.sess.source_map().span_to_filename(span)
        {
            file.local_path()
                .map(|path| path.to_string_lossy().into_owned())
        } else {
            None
        };
        let mut active = ACTIVE.lock().unwrap();
        let view = active.as_mut()?;
        if let Some(file) = &source {
            view.files.insert(file.clone());
        }
        view.last_source.clone_from(&source);
        view.last_target = Some(name.clone());
        let id = view.next_id;
        view.next_id += 1;
        view.tasks.insert(
            id,
            Target {
                name,
                source,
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
        let (columns, height) = terminal_size();
        let width = columns.min(120);
        let mut launcher_rows = self
            .launcher
            .as_ref()
            .map_or_else(Vec::new, |launcher| launcher.rows(width, height));
        let height = height.saturating_sub(launcher_rows.len());
        let mut context = vec![(
            format!(
                "Crate: {}   {} source files visited",
                self.crate_name,
                self.files.len()
            ),
            Tone::Normal,
        )];
        if let Some(scope) = &self.package_scope {
            context.push((format!("Packages: {scope}"), Tone::Normal));
        }
        if let Some(task) = self.tasks.values().next() {
            if let Some(source) = &task.source {
                context.push((format!("Source: {source}"), Tone::Muted));
            }
        } else if let Some(source) = &self.last_source {
            context.push((format!("Last source: {source}"), Tone::Muted));
        }
        let elapsed = self.elapsed_before_view + self.started.elapsed();
        let finished = match self.total {
            Some(total) => format!("{}/{total}", self.finished),
            None => self.finished.to_string(),
        };
        let mut counts = format!("{finished} done   {} active", self.tasks.len());
        let tone = if self.timed_out > 0 {
            let _ = write!(counts, "   {} timed out", self.timed_out);
            Tone::Warning
        } else {
            Tone::Normal
        };
        let phase = if width >= 58 && height >= 8 {
            let bar_width = 20;
            let bar = if let Some(total) = self.total {
                let filled =
                    (self.finished.saturating_mul(bar_width) / total.max(1)).min(bar_width);
                format!("{}{}", "━".repeat(filled), "─".repeat(bar_width - filled))
            } else {
                let marker_width = 3;
                let offset = (elapsed.as_millis() / REFRESH.as_millis())
                    % (bar_width - marker_width + 1) as u128;
                let offset = offset as usize;
                format!(
                    "{}{}{}",
                    "─".repeat(offset),
                    "━".repeat(marker_width),
                    "─".repeat(bar_width - marker_width - offset)
                )
            };
            (format!("[{bar}]  {}", self.phase), Tone::Success)
        } else {
            (self.phase.into(), Tone::Muted)
        };

        let mut rows = progress_rows(
            self.title,
            elapsed,
            &context,
            &[(counts, tone), phase],
            (width, height),
            launcher_rows.is_empty(),
        );
        let available = height.saturating_sub(rows.len() + 1 + usize::from(self.frame.fullscreen));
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
                        "{:>6.1}s  {}  {}{}",
                        task.started.elapsed().as_secs_f64(),
                        task.phase,
                        task.name,
                        task.source
                            .as_ref()
                            .map_or(String::new(), |path| format!("  [{path}]")),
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
        if !targets.is_empty() {
            rows.extend(panel("Active targets", width, &targets));
        } else if available >= 3
            && let Some(target) = &self.last_target
        {
            rows.extend(panel(
                "Last target",
                width,
                &[(target.clone(), Tone::Muted)],
            ));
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
        launcher_rows.extend(rows);
        let _ = self.frame.draw(output, &launcher_rows);
    }
}
