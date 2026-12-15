//! Interactive launch menu for a bare `cargo rapx`.

use cargo_metadata::{
    Metadata,
    camino::{Utf8Path, Utf8PathBuf},
};
use rapx::util::dashboard::{
    Frame, Line, Tone, banner, panel, strip_ansi, supports_redraw, terminal_size,
};
use std::{
    collections::HashMap,
    fmt::Write as _,
    io::{self, Write},
    sync::mpsc::{self, RecvTimeoutError},
    thread,
    time::{Duration, Instant},
};

use crate::cargo_check::{Discovery, discover_for_menu, run_launch};
use crate::report::Report;
use crate::screen::{
    Screen,
    input::{Key, KeyInput},
};

const PAGE_SIZE: usize = 7;
const REFRESH: Duration = Duration::from_millis(250);
const BARE_METAL_TARGET: &str = "x86_64-unknown-none";
pub(crate) const CARGO_DEFAULT: &str = "Cargo default";
const COMMANDS: [(&str, &str); 5] = [
    ("audit", "Safety docs"),
    ("deslopify", "Redundant code"),
    ("check", "Memory checks"),
    ("verify", "Safety contracts"),
    ("perf", "Performance findings"),
];

pub(crate) struct Launch {
    pub directory: Utf8PathBuf,
    pub command: &'static str,
    pub rap_args: Vec<String>,
    pub cargo_args: Vec<String>,
    pub build_target: Option<String>,
}

#[derive(Clone, Copy)]
struct Menu<'a> {
    root: &'a Utf8Path,
    workspaces: &'a [Metadata],
}

pub(crate) fn run(screen: Option<Screen>) -> io::Result<()> {
    let root = Utf8PathBuf::from_path_buf(std::env::current_dir()?)
        .map_err(|_| io::Error::other("The project path must be UTF-8"))?;
    let mut output = io::stderr();
    let fullscreen = screen.is_some();
    let workspaces = scan(&root, &mut output, fullscreen)?;
    if workspaces.is_empty() {
        drop(screen);
        writeln!(
            output,
            "No Cargo workspace with packages found under {root}."
        )?;
        return Ok(());
    }
    let menu = Menu {
        root: &root,
        workspaces: &workspaces,
    };
    let mut recent = None;
    let mut launch_error = None;
    let mut build_targets = HashMap::new();
    while let Some(launch) = select(
        &mut output,
        menu,
        fullscreen,
        recent.as_ref(),
        launch_error.take(),
        &mut build_targets,
    )? {
        match run_launch(launch, fullscreen) {
            Ok(report) => recent = Some(report),
            Err(error) => launch_error = Some(format!("Could not run analysis: {error}")),
        }
    }
    drop(screen);
    if let Some(report) = recent {
        writeln!(output, "Report log: {}", report.log_path().display())?;
    }
    Ok(())
}

fn select(
    output: &mut impl Write,
    menu: Menu<'_>,
    fullscreen: bool,
    recent: Option<&Report>,
    mut notice: Option<String>,
    build_targets: &mut HashMap<(usize, usize), String>,
) -> io::Result<Option<Launch>> {
    let Menu { root, workspaces } = menu;
    let base = fullscreen.then_some(menu);
    let command = loop {
        show_main(output, menu, fullscreen, recent, notice.as_deref())?;
        let label = if recent.is_some() {
            "Command [1–5, r results, l log, q quit]"
        } else {
            "Command [1–5, q to quit]"
        };
        let Some(choice) = prompt(output, label)? else {
            return Ok(None);
        };
        if choice == "r"
            && let Some(report) = recent
        {
            report.show_details(root.as_std_path(), fullscreen)?;
            notice = None;
            continue;
        }
        if choice == "l"
            && let Some(report) = recent
        {
            notice = report
                .show_log(fullscreen)
                .err()
                .map(|error| format!("Could not open report log: {error}"));
            continue;
        }
        let numeric = choice
            .parse::<usize>()
            .ok()
            .and_then(|n| n.checked_sub(1))
            .and_then(|i| COMMANDS.get(i));
        if let Some((name, _)) =
            numeric.or_else(|| COMMANDS.iter().find(|(name, _)| *name == choice))
        {
            break *name;
        }
        notice = Some("Choose a command from the left column.".into());
    };
    let workspace_index = if workspaces.len() == 1 {
        0
    } else {
        let workspace_labels: Vec<_> = workspaces
            .iter()
            .map(|workspace| workspace_label(root, workspace))
            .collect();
        let default_workspace = workspaces
            .iter()
            .enumerate()
            .filter(|(_, workspace)| root.starts_with(&workspace.workspace_root))
            .max_by_key(|(_, workspace)| workspace.workspace_root.as_str().len())
            .map_or(0, |(index, _)| index);
        let Some(index) = choose(
            output,
            base,
            "Workspace",
            &workspace_labels,
            default_workspace,
        )?
        else {
            return Ok(None);
        };
        index
    };
    let workspace = &workspaces[workspace_index];
    let mut packages = workspace.workspace_packages();
    packages.sort_by(|left, right| left.name.cmp(&right.name));
    let mut targets = vec!["All workspace members".to_owned()];
    targets.extend(packages.iter().map(|package| package.name.to_string()));
    let default_target = if packages.len() == 1 { 1 } else { 0 };
    let Some(target) = choose(output, base, "Analysis package", &targets, default_target)? else {
        return Ok(None);
    };
    let scope = (workspace_index, target);
    let Some(build_target) =
        select_build_target(output, base, build_targets.get(&scope).map(String::as_str))?
    else {
        return Ok(None);
    };
    let mut rap_args = vec![command.to_owned()];
    if matches!(command, "check" | "verify") {
        let mut job_notice = format!("{} · {}", command, targets[target]);
        let jobs = loop {
            show(output, base, &[job_notice])?;
            let Some(choice) = prompt(output, "Parallel function jobs [1]")? else {
                return Ok(None);
            };
            if choice.is_empty() {
                break 1;
            }
            if let Ok(jobs) = choice.parse::<std::num::NonZeroUsize>() {
                break jobs.get();
            }
            job_notice = "Enter a positive job count.".into();
        };
        rap_args.extend([
            "--jobs".into(),
            jobs.to_string(),
            "--progress".into(),
            "dashboard".into(),
        ]);
    }
    let cargo_args = if target == 0 {
        vec!["--workspace".into()]
    } else {
        vec!["-p".into(), packages[target - 1].name.to_string()]
    };
    let build_target = (!build_target.is_empty()).then_some(build_target);
    if let Some(target) = &build_target {
        build_targets.insert(scope, target.clone());
    } else {
        build_targets.remove(&scope);
    }
    show(
        output,
        base,
        &[
            format!(
                "Running {command} for {} in {}",
                targets[target], workspace.workspace_root
            ),
            format!(
                "Build target: {}",
                build_target.as_deref().unwrap_or(CARGO_DEFAULT)
            ),
        ],
    )?;
    Ok(Some(Launch {
        directory: workspace.workspace_root.clone(),
        command,
        rap_args,
        cargo_args,
        build_target,
    }))
}

fn select_build_target(
    output: &mut impl Write,
    base: Option<Menu<'_>>,
    previous: Option<&str>,
) -> io::Result<Option<String>> {
    let mut choices = vec![CARGO_DEFAULT.to_owned(), BARE_METAL_TARGET.to_owned()];
    let default = match previous {
        None => 0,
        Some(BARE_METAL_TARGET) => 1,
        Some(target) => {
            choices.push(target.to_owned());
            choices.len() - 1
        }
    };
    let custom = choices.len();
    choices.push("Enter another target".into());
    match choose(output, base, "Build target", &choices, default)? {
        None => Ok(None),
        Some(0) => Ok(Some(String::new())),
        Some(index) if index == custom => loop {
            let Some(target) = prompt(output, "Target triple or target JSON path")? else {
                return Ok(None);
            };
            if !target.is_empty() && !target.starts_with('-') && !target.contains('\0') {
                return Ok(Some(target));
            }
            writeln!(
                output,
                "Enter a target triple or a path to a target JSON file."
            )?;
        },
        Some(index) => Ok(Some(choices.swap_remove(index))),
    }
}

fn scan(root: &Utf8Path, output: &mut impl Write, fullscreen: bool) -> io::Result<Vec<Metadata>> {
    let started = Instant::now();
    let mut frame = if fullscreen {
        Some(Frame::fullscreen())
    } else {
        supports_redraw().then(Frame::default)
    };
    let mut workspaces = Vec::new();
    let mut inspecting = None;
    let mut manifests = 0;
    let mut next_refresh = started + REFRESH;
    draw_menu(
        output,
        &mut frame,
        root,
        &workspaces,
        Some((started, 0, None)),
    )?;
    let (send, receive) = mpsc::sync_channel(16);
    let directory = root.to_owned();
    let scanner = thread::Builder::new()
        .name("rapx-workspace-scan".into())
        .spawn(move || discover_for_menu(&directory, |event| send.send(event).is_ok()))?;

    loop {
        match receive.recv_timeout(next_refresh.saturating_duration_since(Instant::now())) {
            Ok(Discovery::Inspecting(manifest)) => {
                manifests += 1;
                inspecting = Some(manifest);
            }
            Ok(Discovery::Workspace(workspace)) => workspaces.push(workspace),
            Err(RecvTimeoutError::Timeout) => {}
            Err(RecvTimeoutError::Disconnected) => break,
        }
        if Instant::now() >= next_refresh {
            if frame.is_some() {
                draw_menu(
                    output,
                    &mut frame,
                    root,
                    &workspaces,
                    Some((started, manifests, inspecting.as_deref())),
                )?;
            }
            next_refresh = Instant::now() + REFRESH;
        }
    }
    scanner
        .join()
        .map_err(|_| io::Error::other("Workspace scan did not finish"))?;
    workspaces.sort_by(|left, right| left.workspace_root.cmp(&right.workspace_root));
    Ok(workspaces)
}

fn draw_menu(
    output: &mut impl Write,
    frame: &mut Option<Frame>,
    root: &Utf8Path,
    workspaces: &[Metadata],
    scan: Option<(Instant, usize, Option<&Utf8Path>)>,
) -> io::Result<()> {
    let rows = menu_rows(Menu { root, workspaces }, scan, 1);
    present(output, frame.as_mut(), &rows)
}

fn present(output: &mut impl Write, frame: Option<&mut Frame>, rows: &[Line]) -> io::Result<()> {
    if let Some(frame) = frame {
        frame.draw(output, rows)
    } else {
        for row in rows {
            row.write(output)?;
        }
        output.flush()
    }
}

fn relative_path<'a>(root: &Utf8Path, path: &'a Utf8Path) -> &'a str {
    let path = path.strip_prefix(root).unwrap_or(path);
    if path.as_str().is_empty() {
        "."
    } else {
        path.as_str()
    }
}

fn workspace_label(root: &Utf8Path, workspace: &Metadata) -> String {
    let count = workspace.workspace_members.len();
    let noun = if count == 1 { "package" } else { "packages" };
    format!(
        "{}  ({count} {noun})",
        strip_ansi(relative_path(root, &workspace.workspace_root)),
    )
}

fn menu_rows(
    menu: Menu<'_>,
    scan: Option<(Instant, usize, Option<&Utf8Path>)>,
    reserved: usize,
) -> Vec<Line> {
    let (columns, height) = terminal_size();
    let width = columns.min(120);
    let height = height.saturating_sub(reserved);
    let side_by_side = width >= 68;
    let Menu { root, workspaces } = menu;
    let mut rows = vec![Line::text(
        &banner("Workspace launcher"),
        Tone::Accent,
        width,
    )];
    let count = workspaces.len();
    let status = if let Some((started, manifests, _)) = scan {
        (
            format!(
                "Scanning workspaces   {:.1}s   {count} found   {manifests} manifests inspected",
                started.elapsed().as_secs_f64()
            ),
            Tone::Normal,
        )
    } else {
        (
            format!(
                "Scan complete   {count} {} found",
                if count == 1 {
                    "workspace"
                } else {
                    "workspaces"
                }
            ),
            Tone::Success,
        )
    };
    if height < if side_by_side { 11 } else { 14 } {
        if height >= 5 {
            rows.push(Line::text("1 audit   2 deslopify", Tone::Normal, width));
            rows.push(Line::text("3 check   4 verify", Tone::Normal, width));
            rows.push(Line::text("5 perf", Tone::Normal, width));
        }
        if height >= 2 {
            rows.push(Line::text(&status.0, status.1, width));
        }
        return rows;
    }
    let mut scan_body = vec![status];
    if let Some((_, _, Some(manifest))) = scan {
        if height > if side_by_side { 11 } else { 14 } {
            scan_body.push((
                format!("Inspecting {}", relative_path(root, manifest)),
                Tone::Muted,
            ));
        }
    }
    let scan_rows = panel("Workspace scan", width, &scan_body);
    let list_height =
        height.saturating_sub(rows.len() + scan_rows.len() + if side_by_side { 2 } else { 7 });
    let seen = count.min(PAGE_SIZE).min(list_height);
    let mut workspace_body: Vec<_> = workspaces
        .iter()
        .take(seen)
        .enumerate()
        .map(|(i, ws)| {
            let label = workspace_label(root, ws);
            let text = if scan.is_some() {
                label
            } else {
                format!("{:>2}  {label}", i + 1)
            };
            (text, Tone::Normal)
        })
        .collect();
    if seen == 0 {
        let text = if count > 0 {
            format!("{count} found")
        } else if scan.is_some() {
            "Looking for workspaces…".into()
        } else {
            "None found".into()
        };
        workspace_body.push((text, Tone::Muted));
    } else if count > seen
        && let Some((last, _)) = workspace_body.last_mut()
    {
        let _ = write!(last, "  (+{} more)", count - seen);
    }
    if side_by_side {
        let mut command_body: Vec<_> = COMMANDS
            .iter()
            .enumerate()
            .map(|(i, (name, detail))| (format!("{}  {name:<11} {detail}", i + 1), Tone::Normal))
            .collect();
        let body_height = command_body.len().max(workspace_body.len());
        command_body.resize(body_height, (String::new(), Tone::Normal));
        workspace_body.resize(body_height, (String::new(), Tone::Normal));
        let left = panel("Commands", 37, &command_body);
        let right = panel("Discovered Cargo workspaces", width - 38, &workspace_body);
        rows.extend(left.into_iter().zip(right).map(|(mut left, right)| {
            left.append(Line::text(" ", Tone::Normal, 1));
            left.append(right);
            left
        }));
    } else {
        rows.extend(panel(
            "Commands",
            width,
            &[
                ("1 audit   2 deslopify".into(), Tone::Normal),
                ("3 check   4 verify".into(), Tone::Normal),
                ("5 perf".into(), Tone::Normal),
            ],
        ));
        rows.extend(panel("Discovered Cargo workspaces", width, &workspace_body));
    }
    rows.extend(scan_rows);
    rows
}

fn choose(
    output: &mut impl Write,
    base: Option<Menu<'_>>,
    label: &str,
    choices: &[String],
    default: usize,
) -> io::Result<Option<usize>> {
    let keys = if base.is_some() {
        KeyInput::enter()?
    } else {
        None
    };
    let mut anchor = default;
    let mut notice = None;
    let mut number = String::new();
    loop {
        let (_, height) = terminal_size();
        let page_size = height.saturating_sub(9).clamp(1, PAGE_SIZE);
        let page = anchor / page_size;
        let start = page * page_size;
        let mut rows = vec![label.to_owned()];
        for (index, choice) in choices.iter().enumerate().skip(start).take(page_size) {
            let mark = if keys.is_some() && index == anchor {
                "›"
            } else {
                " "
            };
            rows.push(format!("{mark}{:>3}  {choice}", index + 1));
        }
        if keys.is_some() {
            rows.push(format!(
                "Page {}/{} · ↑/↓ move · ←/→ or n/p page · Enter select",
                page + 1,
                choices.len().div_ceil(page_size),
            ));
        } else if choices.len() > page_size {
            rows.push(format!(
                "Page {}/{} · n next · p previous",
                page + 1,
                choices.len().div_ceil(page_size)
            ));
        }
        rows.extend(notice.take());
        show(output, base, &rows)?;
        if let Some(keys) = &keys {
            write!(output, "Select [{}]> {number}", anchor + 1)?;
            output.flush()?;
            match keys.read()? {
                Key::Quit => return Ok(None),
                Key::Confirm if number.is_empty() => return Ok(Some(anchor)),
                Key::Confirm => {
                    if let Some(index) = choice_index(&number, choices.len()) {
                        return Ok(Some(index));
                    }
                    number.clear();
                    notice = Some(format!("Enter a number from 1 to {}.", choices.len()));
                }
                Key::Digit(digit) => number.push(digit),
                Key::Backspace => {
                    number.pop();
                }
                Key::Other => {}
                navigation => {
                    number.clear();
                    anchor = match navigation {
                        Key::Up => anchor.saturating_sub(1),
                        Key::Down => (anchor + 1).min(choices.len() - 1),
                        Key::Left | Key::PreviousPage if page > 0 => anchor - page_size,
                        Key::Right | Key::NextPage if start + page_size < choices.len() => {
                            (anchor + page_size).min(choices.len() - 1)
                        }
                        _ => anchor,
                    };
                }
            }
            continue;
        }
        let Some(choice) = prompt(output, &format!("Select [{}]", default + 1))? else {
            return Ok(None);
        };
        match choice.as_str() {
            "" => return Ok(Some(default)),
            "n" if start + page_size < choices.len() => anchor = start + page_size,
            "p" if page > 0 => anchor = start - page_size,
            _ => match choice_index(&choice, choices.len()) {
                Some(index) => return Ok(Some(index)),
                _ => notice = Some(format!("Enter a number from 1 to {}.", choices.len())),
            },
        }
    }
}

fn choice_index(value: &str, count: usize) -> Option<usize> {
    value
        .parse::<usize>()
        .ok()?
        .checked_sub(1)
        .filter(|&index| index < count)
}

fn show(output: &mut impl Write, base: Option<Menu<'_>>, rows: &[String]) -> io::Result<()> {
    if let Some(base) = base {
        let (width, height) = terminal_size();
        let width = width.min(120);
        let mut extra = if let Some((heading, details)) = rows.split_first() {
            let body: Vec<_> = details
                .iter()
                .map(|text| (text.clone(), Tone::Normal))
                .collect();
            if height < 9 {
                rows.iter()
                    .map(|text| Line::text(text, Tone::Normal, width))
                    .collect()
            } else {
                panel(heading, width, &body)
            }
        } else {
            Vec::new()
        };
        extra.truncate(height.saturating_sub(2));
        let mut frame = menu_rows(base, None, extra.len() + 2);
        frame.extend(extra);
        present(output, Some(&mut Frame::fullscreen()), &frame)
    } else {
        let rows: Vec<_> = rows
            .iter()
            .map(|row| Line::text(row, Tone::Normal, usize::MAX))
            .collect();
        present(output, None, &rows)
    }
}

fn show_main(
    output: &mut impl Write,
    menu: Menu<'_>,
    fullscreen: bool,
    recent: Option<&Report>,
    notice: Option<&str>,
) -> io::Result<()> {
    let (columns, height) = terminal_size();
    let width = columns.min(120);
    let mut tail = Vec::new();
    if let Some(report) = recent {
        let mut body = vec![report.status_line()];
        // Preserve room for the command list and input while showing the most recent result.
        let max_stats = if fullscreen {
            height.saturating_sub(16).min(9)
        } else {
            9
        };
        body.extend(report.statistics().into_iter().take(max_stats));
        body.push((
            format!(
                "Log: {}",
                report.relative_log(menu.root.as_std_path()).display()
            ),
            Tone::Muted,
        ));
        if height < 13 {
            tail.extend(
                body.iter()
                    .map(|(text, tone)| Line::text(text, *tone, width)),
            );
        } else {
            tail.extend(panel("Latest result", width, &body));
        }
    }
    if let Some(notice) = notice {
        tail.push(Line::text(notice, Tone::Warning, width));
    }
    let mut rows = menu_rows(menu, None, tail.len() + 1);
    rows.extend(tail);
    present(output, fullscreen.then(Frame::fullscreen).as_mut(), &rows)
}

fn prompt(output: &mut impl Write, label: &str) -> io::Result<Option<String>> {
    write!(output, "{label}> ")?;
    output.flush()?;
    let mut line = String::new();
    if io::stdin().read_line(&mut line)? == 0 {
        return Ok(None);
    }
    let input = line.trim();
    Ok((input != "q").then(|| input.to_owned()))
}
