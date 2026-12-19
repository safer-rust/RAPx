//! Save the analysis output and show its summary in the launcher.
use crate::screen::input::{Key, KeyInput};
use rapx::util::dashboard::{
    Frame, LAUNCHER_HEADER_ENV, LauncherHeader, Line, PACKAGE_SCOPE_ENV, RUN_STARTED_ENV,
    SCREEN_LOCK, Tone, banner, panel, progress_rows,
    summary::{DIRECTORY_ENV, Summary},
    terminal_size,
};
use std::{
    fs::{self, File},
    io::{self, Write},
    path::{Path, PathBuf},
    process::{Command, ExitStatus, Stdio},
    time::{Duration, Instant, SystemTime, UNIX_EPOCH},
};

mod build_progress;
mod cancel;
mod log_view;

pub(crate) struct Report {
    path: PathBuf,
    tool: &'static str,
    build_target: String,
    status: io::Result<ExitStatus>,
    cancelled: bool,
    elapsed: Duration,
    summary: io::Result<Summary>,
}

impl Report {
    pub(crate) fn run(
        command: &mut Command,
        workspace: &Path,
        tool: &'static str,
        package_scope: &str,
        build_target: Option<&str>,
        launcher: Option<&LauncherHeader>,
    ) -> io::Result<Self> {
        let directory = workspace.join(".rapx").join("reports").join(format!(
            "{}-{tool}-{}",
            chrono::Utc::now().format("%Y%m%dT%H%M%S%.6fZ"),
            std::process::id()
        ));
        fs::create_dir_all(&directory)?;
        let path = directory.join("report.log");
        let mut log = File::options()
            .create_new(true)
            .write(true)
            .append(true)
            .open(&path)?;
        let build_target = build_target
            .unwrap_or(crate::menu::CARGO_DEFAULT)
            .to_owned();
        writeln!(
            log,
            "RAPx {tool}\nWorkspace: {}\nBuild target: {build_target}\n",
            workspace.display()
        )?;
        let started_epoch = SystemTime::now()
            .duration_since(UNIX_EPOCH)
            .unwrap_or_default();
        let started = Instant::now();
        let screen_path = directory.join(SCREEN_LOCK);
        let screen = launcher
            .is_some()
            .then(|| File::create_new(&screen_path))
            .transpose()?;
        let mut build_progress = launcher
            .is_some()
            .then(|| build_progress::BuildProgress::open(&path))
            .transpose()?;
        command
            .env(DIRECTORY_ENV, &directory)
            .env(PACKAGE_SCOPE_ENV, package_scope)
            .env("CARGO_TERM_COLOR", "never")
            .stdout(Stdio::from(log.try_clone()?))
            .stderr(Stdio::from(log.try_clone()?));
        if let Some(launcher) = launcher {
            let header = serde_json::to_string(launcher).map_err(io::Error::other)?;
            command
                .env(LAUNCHER_HEADER_ENV, header)
                .env(RUN_STARTED_ENV, started_epoch.as_millis().to_string());
        }
        let mut frame = Frame::fullscreen();
        let (status, cancelled) = cancel::run(command, |_| {
            let (Some(launcher), Some(screen), Some(progress)) =
                (launcher, &screen, &mut build_progress)
            else {
                return;
            };
            let latest = progress.update().to_owned();
            if screen.try_lock().is_err() {
                return;
            }
            let (columns, height) = terminal_size();
            let width = columns.min(120);
            let mut launcher_rows = launcher.rows(width, height);
            let height = height.saturating_sub(launcher_rows.len());
            let mut rows = progress_rows(
                tool,
                started.elapsed(),
                &[
                    (format!("Packages: {package_scope}"), Tone::Normal),
                    (format!("Build target: {build_target}"), Tone::Normal),
                ],
                &[
                    (latest, Tone::Normal),
                    (
                        format!("Cargo packages seen: {}", progress.package_count()),
                        Tone::Muted,
                    ),
                ],
                (width, height),
                launcher_rows.is_empty(),
            );
            rows.push(Line::text("Ctrl+C cancels analysis", Tone::Muted, width));
            rows.truncate(height.saturating_sub(1));
            launcher_rows.extend(rows);
            let _ = frame.draw(&mut io::stderr().lock(), &launcher_rows);
            let _ = screen.unlock();
        });
        if screen.is_some() {
            drop(screen);
            let _ = fs::remove_file(screen_path);
        }
        let elapsed = started.elapsed();
        let summary = Summary::collect(&directory);
        if cancelled {
            writeln!(log, "\nAnalysis cancelled by user.")?;
        }
        match &status {
            Ok(status) => writeln!(log, "\nCargo status: {status}")?,
            Err(error) => writeln!(log, "\nCould not start or wait for Cargo: {error}")?,
        }
        match &summary {
            Ok(summary) => {
                writeln!(log, "Crate analyses: {}", summary.analyses)?;
                for (name, value) in &summary.counts {
                    writeln!(log, "{name}: {value}")?;
                }
            }
            Err(error) => writeln!(log, "Could not read analysis statistics: {error}")?,
        }
        Ok(Self {
            path,
            tool,
            build_target,
            status,
            cancelled,
            elapsed,
            summary,
        })
    }

    pub(crate) fn succeeded(&self) -> bool {
        !self.cancelled && self.status.as_ref().is_ok_and(ExitStatus::success)
    }

    pub(crate) fn tool(&self) -> &'static str {
        self.tool
    }

    pub(crate) fn log_path(&self) -> &Path {
        &self.path
    }

    pub(crate) fn relative_log(&self, root: &Path) -> &Path {
        self.path.strip_prefix(root).unwrap_or(&self.path)
    }

    pub(crate) fn show_log(&self, fullscreen: bool) -> io::Result<()> {
        log_view::show(&self.path, fullscreen)
    }

    pub(crate) fn status_line(&self) -> (String, Tone) {
        let status = match &self.status {
            _ if self.cancelled => ("Cancelled".into(), Tone::Warning),
            Ok(status) if status.success() => ("Completed".into(), Tone::Success),
            Ok(status) => (format!("Analysis failed ({status})"), Tone::Warning),
            Err(error) => (format!("Could not run Cargo: {error}"), Tone::Warning),
        };
        (
            format!(
                "{} results · {}   {:.1}s elapsed",
                self.tool,
                status.0,
                self.elapsed.as_secs_f64()
            ),
            status.1,
        )
    }

    pub(crate) fn statistics(&self) -> Vec<(String, Tone)> {
        let mut stats = vec![(format!("Build target: {}", self.build_target), Tone::Muted)];
        match &self.summary {
            Ok(summary) if summary.analyses > 0 => {
                stats.push((format!("Crate analyses: {}", summary.analyses), Tone::Muted));
                stats.extend(
                    summary
                        .counts
                        .iter()
                        .map(|(name, value)| (format!("{name}: {value}"), Tone::Normal)),
                );
            }
            Ok(_) => stats.push(("No crate statistics received.".into(), Tone::Muted)),
            Err(error) => stats.push((format!("Statistics unavailable: {error}"), Tone::Warning)),
        }
        stats
    }

    pub(crate) fn show_details(&self, root: &Path, fullscreen: bool) -> io::Result<()> {
        let status = self.status_line();
        let stats = self.statistics();
        if !fullscreen {
            let mut output = io::stderr().lock();
            writeln!(output, "{}", status.0)?;
            for (text, _) in &stats {
                writeln!(output, "{text}")?;
            }
            writeln!(output, "Report log: {}", self.path.display())?;
            writeln!(output, "Press Enter to return to the main menu.")?;
            output.flush()?;
            drop(output);
            io::stdin().read_line(&mut String::new())?;
            return Ok(());
        }

        let relative_path = self.relative_log(root);
        let keys = KeyInput::enter()?;
        let mut index = 0;
        loop {
            let (width, height) = terminal_size();
            let width = width.min(120);
            let page_size = height.saturating_sub(10).max(1);
            let page = index / page_size;
            let start = page * page_size;
            let pages = stats.len().div_ceil(page_size);
            let mut rows = vec![Line::text(&banner("Analysis results"), Tone::Accent, width)];
            rows.push(Line::text(&status.0, status.1, width));
            let visible = &stats[start..(start + page_size).min(stats.len())];
            let log_path = relative_path.display().to_string();
            if height >= 10 {
                rows.extend(panel("Summary", width, visible));
                rows.extend(panel("Report log", width, &[(log_path, Tone::Normal)]));
            } else {
                rows.extend(
                    visible
                        .iter()
                        .map(|(label, tone)| Line::text(label, *tone, width)),
                );
                rows.push(Line::text(&log_path, Tone::Muted, width));
            }
            if pages > 1 {
                rows.push(Line::text(
                    &format!("Page {}/{}   n next   p previous", page + 1, pages),
                    Tone::Muted,
                    width,
                ));
            }
            let mut output = io::stderr().lock();
            rows.truncate(height.saturating_sub(1));
            Frame::fullscreen().draw(&mut output, &rows)?;
            let back = if keys.is_some() { "←/Enter" } else { "Enter" };
            write!(output, "{back} back to main menu > ")?;
            output.flush()?;
            drop(output);
            let key = if let Some(keys) = &keys {
                match keys.read_text()? {
                    Key::Byte(b'h') => Key::Left,
                    Key::Byte(b'n') => Key::NextPage,
                    Key::Byte(b'p') => Key::PreviousPage,
                    // Leave q's following Enter in the results view, where it returns to the menu.
                    key => key,
                }
            } else {
                let mut input = String::new();
                if io::stdin().read_line(&mut input)? == 0 {
                    return Ok(());
                }
                match input.trim() {
                    "" | "q" => Key::Quit,
                    "n" => Key::NextPage,
                    "p" => Key::PreviousPage,
                    _ => Key::Other,
                }
            };
            match key {
                Key::Left | Key::Confirm | Key::Quit => return Ok(()),
                Key::NextPage if page + 1 < pages => index = start + page_size,
                Key::PreviousPage if page > 0 => index = start - page_size,
                _ => {}
            }
        }
    }
}
