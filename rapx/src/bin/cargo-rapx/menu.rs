//! Interactive launch menu for a bare `cargo rapx`.

use cargo_metadata::{
    Metadata,
    camino::{Utf8Path, Utf8PathBuf},
};
use rapx::util::dashboard::{
    COMMANDS, Frame, LauncherHeader, Line, Tone, WORKSPACE_PAGE_SIZE, banner, panel, strip_ansi,
    supports_redraw, terminal_size, workspace_panels,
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

const PAGE_SIZE: usize = WORKSPACE_PAGE_SIZE;
const REFRESH: Duration = Duration::from_millis(250);
const BARE_METAL_TARGET: &str = "x86_64-unknown-none";
pub(crate) const CARGO_DEFAULT: &str = "Cargo default";

pub(crate) struct Launch {
    pub directory: Utf8PathBuf,
    pub command: &'static str,
    pub rap_args: Vec<String>,
    pub cargo_args: Vec<String>,
    pub build_target: Option<String>,
    pub package_scope: String,
}

#[derive(Clone, Copy)]
struct Menu<'a> {
    root: &'a Utf8Path,
    workspaces: &'a [Metadata],
}

enum Choice<T> {
    Selected(T),
    Back,
    Quit,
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
    let launcher = fullscreen.then(|| LauncherHeader {
        workspace_labels: workspaces
            .iter()
            .take(WORKSPACE_PAGE_SIZE)
            .enumerate()
            .map(|(index, workspace)| {
                format!("{:>2}  {}", index + 1, workspace_label(&root, workspace))
            })
            .collect(),
        workspace_count: workspaces.len(),
    });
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
        match run_launch(launch, launcher.as_ref()) {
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
    let root = menu.root;
    let base = fullscreen.then_some(menu);
    let failed_command = recent
        .filter(|report| !report.succeeded())
        .map(Report::tool);
    loop {
        show_main(output, menu, fullscreen, recent, notice.as_deref())?;
        let label = match (failed_command, recent) {
            (Some(_), _) => "Command [Enter choose again, 1–5, r results, l log, q quit]",
            (_, Some(_)) => "Command [1–5, r results, l log, q quit]",
            _ => "Command [1–5, q to quit]",
        };
        let Some(choice) = prompt(output, label)? else {
            return Ok(None);
        };
        if choice == "r"
            && let Some(report) = recent
        {
            notice = report
                .show_details(root.as_std_path(), fullscreen)
                .err()
                .map(|error| format!("Could not open analysis results: {error}"));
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
        let command = if choice.is_empty() {
            failed_command
        } else {
            numeric
                .or_else(|| COMMANDS.iter().find(|(name, _)| *name == choice))
                .map(|(name, _)| *name)
        };
        if let Some(name) = command {
            match select_launch(output, menu, base, name, build_targets)? {
                Choice::Selected(launch) => return Ok(Some(launch)),
                Choice::Quit => return Ok(None),
                Choice::Back => notice = None,
            }
        } else {
            notice = Some("Choose a command from the left column.".into());
        }
    }
}

fn select_launch(
    output: &mut impl Write,
    menu: Menu<'_>,
    base: Option<Menu<'_>>,
    command: &'static str,
    build_targets: &mut HashMap<(usize, usize), String>,
) -> io::Result<Choice<Launch>> {
    let Menu { root, workspaces } = menu;
    let workspace_labels: Vec<_> = workspaces
        .iter()
        .map(|workspace| workspace_label(root, workspace))
        .collect();
    let mut workspace_index = workspaces
        .iter()
        .enumerate()
        .filter(|(_, workspace)| root.starts_with(&workspace.workspace_root))
        .max_by_key(|(_, workspace)| workspace.workspace_root.as_str().len())
        .map_or(0, |(index, _)| index);
    loop {
        if workspaces.len() > 1 {
            match choose(
                output,
                base,
                "Workspace",
                &workspace_labels,
                workspace_index,
                true,
            )? {
                Choice::Selected(index) => workspace_index = index,
                Choice::Back => return Ok(Choice::Back),
                Choice::Quit => return Ok(Choice::Quit),
            }
        }
        match select_package(
            output,
            base,
            command,
            workspace_index,
            &workspaces[workspace_index],
            build_targets,
        )? {
            Choice::Back if workspaces.len() > 1 => {}
            choice => return Ok(choice),
        }
    }
}

fn select_package(
    output: &mut impl Write,
    base: Option<Menu<'_>>,
    command: &'static str,
    workspace_index: usize,
    workspace: &Metadata,
    build_targets: &mut HashMap<(usize, usize), String>,
) -> io::Result<Choice<Launch>> {
    let mut packages = workspace.workspace_packages();
    packages.sort_by(|left, right| left.name.cmp(&right.name));
    let mut targets = vec!["All workspace members".to_owned()];
    targets.extend(packages.iter().map(|package| package.name.to_string()));
    let mut target = if packages.len() == 1 { 1 } else { 0 };
    let (build_target, jobs) = 'package: loop {
        match choose(output, base, "Analysis package", &targets, target, true)? {
            Choice::Selected(index) => target = index,
            Choice::Back => return Ok(Choice::Back),
            Choice::Quit => return Ok(Choice::Quit),
        }
        let mut previous = build_targets.get(&(workspace_index, target)).cloned();
        loop {
            let build_target = match select_build_target(output, base, previous.as_deref())? {
                Choice::Selected(target) => target,
                Choice::Back => continue 'package,
                Choice::Quit => return Ok(Choice::Quit),
            };
            if !matches!(command, "check" | "verify") {
                break 'package (build_target, None);
            }
            match select_jobs(output, base, &format!("{command} · {}", targets[target]))? {
                Choice::Selected(jobs) => break 'package (build_target, Some(jobs)),
                Choice::Back => previous = Some(build_target),
                Choice::Quit => return Ok(Choice::Quit),
            }
        }
    };
    let scope = (workspace_index, target);
    let mut rap_args = vec![command.to_owned()];
    if let Some(jobs) = jobs {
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
    Ok(Choice::Selected(Launch {
        directory: workspace.workspace_root.clone(),
        command,
        rap_args,
        cargo_args,
        build_target,
        package_scope: if target == 0 {
            format!("All workspace members ({})", packages.len())
        } else {
            targets[target].clone()
        },
    }))
}

fn select_build_target(
    output: &mut impl Write,
    base: Option<Menu<'_>>,
    previous: Option<&str>,
) -> io::Result<Choice<String>> {
    let mut choices = vec![CARGO_DEFAULT.to_owned(), BARE_METAL_TARGET.to_owned()];
    let mut default = match previous {
        None | Some("") => 0,
        Some(BARE_METAL_TARGET) => 1,
        Some(target) => {
            choices.push(target.to_owned());
            choices.len() - 1
        }
    };
    let custom = choices.len();
    choices.push("Enter another target".into());
    loop {
        match choose(output, base, "Build target", &choices, default, false)? {
            Choice::Quit => return Ok(Choice::Quit),
            Choice::Back => return Ok(Choice::Back),
            Choice::Selected(0) => return Ok(Choice::Selected(String::new())),
            Choice::Selected(index) if index == custom => match select_custom_target(output, base)?
            {
                Choice::Back => default = custom,
                choice => return Ok(choice),
            },
            Choice::Selected(index) => return Ok(Choice::Selected(choices.swap_remove(index))),
        }
    }
}

fn select_custom_target(
    output: &mut impl Write,
    base: Option<Menu<'_>>,
) -> io::Result<Choice<String>> {
    let keys = if base.is_some() {
        KeyInput::enter()?
    } else {
        None
    };
    let mut input = Vec::new();
    let mut rows = vec![
        "Custom build target".to_owned(),
        "← back · →/Enter select".to_owned(),
    ];
    let label = "Target triple or target JSON path";
    loop {
        let target = if let Some(keys) = &keys {
            show(output, base, &rows)?;
            write!(output, "{label}> {}", String::from_utf8_lossy(&input))?;
            output.flush()?;
            match keys.read_text()? {
                Key::Left => return Ok(Choice::Back),
                Key::Quit => return Ok(Choice::Quit),
                Key::Byte(byte) => {
                    input.push(byte);
                    continue;
                }
                Key::Backspace => {
                    if let Some(index) = input.iter().rposition(|byte| byte & 0xc0 != 0x80) {
                        input.truncate(index);
                    } else {
                        input.clear();
                    }
                    continue;
                }
                Key::Right | Key::Confirm => {
                    std::str::from_utf8(&input).unwrap_or("").trim().to_owned()
                }
                _ => continue,
            }
        } else {
            let Some(target) = prompt(output, label)? else {
                return Ok(Choice::Quit);
            };
            target
        };
        if target == "q" {
            return Ok(Choice::Quit);
        }
        if !target.is_empty() && !target.starts_with('-') && !target.chars().any(char::is_control) {
            return Ok(Choice::Selected(target));
        }
        if keys.is_some() {
            rows.truncate(2);
            rows.push("Enter a target triple or a path to a target JSON file.".into());
        } else {
            writeln!(
                output,
                "Enter a target triple or a path to a target JSON file."
            )?;
        }
    }
}

fn select_jobs(
    output: &mut impl Write,
    base: Option<Menu<'_>>,
    title: &str,
) -> io::Result<Choice<usize>> {
    let keys = if base.is_some() {
        KeyInput::enter()?
    } else {
        None
    };
    let mut number = String::new();
    let mut notice = title.to_owned();
    loop {
        let label = "Parallel function jobs [1]";
        let choice = if let Some(keys) = &keys {
            show(
                output,
                base,
                &[notice.clone(), "← back · →/Enter select".into()],
            )?;
            write!(output, "{label}> {number}")?;
            output.flush()?;
            match keys.read()? {
                Key::Left => return Ok(Choice::Back),
                Key::Quit => return Ok(Choice::Quit),
                Key::Digit(digit) => {
                    number.push(digit);
                    continue;
                }
                Key::Backspace => {
                    number.pop();
                    continue;
                }
                Key::Right | Key::Confirm => std::mem::take(&mut number),
                _ => continue,
            }
        } else {
            show(output, base, std::slice::from_ref(&notice))?;
            let Some(choice) = prompt(output, label)? else {
                return Ok(Choice::Quit);
            };
            choice
        };
        if choice.is_empty() {
            return Ok(Choice::Selected(1));
        }
        if let Ok(jobs) = choice.parse::<std::num::NonZeroUsize>() {
            return Ok(Choice::Selected(jobs.get()));
        }
        notice = "Enter a positive job count.".into();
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
    rows.extend(workspace_panels(width, workspace_body));
    rows.extend(scan_rows);
    rows
}

fn choose(
    output: &mut impl Write,
    base: Option<Menu<'_>>,
    label: &str,
    choices: &[String],
    default: usize,
    jump_by_initial: bool,
) -> io::Result<Choice<usize>> {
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
            let mark = if (keys.is_some() || jump_by_initial) && index == anchor {
                "›"
            } else {
                " "
            };
            rows.push(format!("{mark}{:>3}  {choice}", index + 1));
        }
        if keys.is_some() {
            let navigation = if jump_by_initial {
                "↑/↓ move · A–Z jump · PgUp/PgDn · ← back · Enter select"
            } else {
                "↑/↓ move · n/p page · ← back · →/Enter select"
            };
            rows.push(format!(
                "Page {}/{} · {navigation}",
                page + 1,
                choices.len().div_ceil(page_size),
            ));
        } else if jump_by_initial {
            let paging = if choices.len() > page_size {
                " · next/prev page"
            } else {
                ""
            };
            rows.push(format!(
                "Page {}/{} · A–Z jump{paging} · Enter select · quit",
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
            let key = if jump_by_initial {
                match keys.read_text()? {
                    Key::Byte(byte) if byte.is_ascii_digit() => Key::Digit(char::from(byte)),
                    key => key,
                }
            } else {
                keys.read()?
            };
            match key {
                Key::Quit => return Ok(Choice::Quit),
                Key::Left => return Ok(Choice::Back),
                Key::Right | Key::Confirm if number.is_empty() => {
                    return Ok(Choice::Selected(anchor));
                }
                Key::Right | Key::Confirm => {
                    if let Some(index) = choice_index(&number, choices.len()) {
                        return Ok(Choice::Selected(index));
                    }
                    number.clear();
                    notice = Some(format!("Enter a number from 1 to {}.", choices.len()));
                }
                Key::Digit(digit) => number.push(digit),
                Key::Backspace => {
                    number.pop();
                }
                Key::Byte(byte) if byte.is_ascii_alphabetic() => {
                    number.clear();
                    if let Some(index) = next_by_initial(choices, anchor, byte) {
                        anchor = index;
                    }
                }
                Key::Byte(_) | Key::Other => {}
                navigation => {
                    number.clear();
                    anchor = match navigation {
                        Key::Up => anchor.saturating_sub(1),
                        Key::Down => (anchor + 1).min(choices.len() - 1),
                        Key::PreviousPage if page > 0 => anchor - page_size,
                        Key::NextPage if start + page_size < choices.len() => {
                            (anchor + page_size).min(choices.len() - 1)
                        }
                        _ => anchor,
                    };
                }
            }
            continue;
        }
        let selected = if jump_by_initial { anchor } else { default };
        let prompt_label = format!("Select [{}]", selected + 1);
        let choice = if jump_by_initial {
            prompt_line(output, &prompt_label)?.filter(|input| input != "quit")
        } else {
            prompt(output, &prompt_label)?
        };
        let Some(choice) = choice else {
            return Ok(Choice::Quit);
        };
        match choice.as_bytes() {
            b"" => return Ok(Choice::Selected(selected)),
            b"n" if !jump_by_initial && start + page_size < choices.len() => {
                anchor = start + page_size;
            }
            b"p" if !jump_by_initial && page > 0 => anchor = start - page_size,
            b"next" if jump_by_initial => {
                if start + page_size < choices.len() {
                    anchor = start + page_size;
                }
            }
            b"prev" if jump_by_initial => {
                if page > 0 {
                    anchor = start - page_size;
                }
            }
            [initial] if jump_by_initial && initial.is_ascii_alphabetic() => {
                if let Some(index) = next_by_initial(choices, anchor, *initial) {
                    anchor = index;
                }
            }
            _ => match choice_index(&choice, choices.len()) {
                Some(index) => return Ok(Choice::Selected(index)),
                _ => notice = Some(format!("Enter a number from 1 to {}.", choices.len())),
            },
        }
    }
}

fn next_by_initial(choices: &[String], anchor: usize, initial: u8) -> Option<usize> {
    (anchor + 1..choices.len())
        .chain(0..=anchor)
        .find(|&index| {
            choices[index]
                .as_bytes()
                .first()
                .is_some_and(|first| first.eq_ignore_ascii_case(&initial))
        })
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
    Ok(prompt_line(output, label)?.filter(|input| input != "q"))
}

fn prompt_line(output: &mut impl Write, label: &str) -> io::Result<Option<String>> {
    write!(output, "{label}> ")?;
    output.flush()?;
    let mut line = String::new();
    if io::stdin().read_line(&mut line)? == 0 {
        return Ok(None);
    }
    Ok(Some(line.trim().to_owned()))
}
