use crate::{args, menu::Launch, report::Report};
use cargo_metadata::camino::Utf8Path;
use rapx::util::{dashboard::LauncherHeader, log::rap_error_and_exit};
use std::{
    env,
    fs::{self, File},
    io,
    process::Command,
};

mod workspace;
pub(crate) use workspace::{Discovery, discover_for_menu};

pub fn run() -> io::Result<()> {
    match env::var("RAPX_RECURSIVE")
        .ok()
        .map(|s| s.trim().to_ascii_lowercase())
        .as_deref()
    {
        Some("none") | None => default_run(),
        Some("deep") => workspace::deep_run(),
        Some("shallow") => workspace::shallow_run(),
        _ => rap_error_and_exit(
            "`recursive` should only accept one the values: none, shallow or deep.",
        ),
    }
    Ok(())
}

fn cargo_check(dir: &Utf8Path) {
    if let Err(error) = run_check(dir) {
        rap_error_and_exit(error.to_string());
    }
}

fn run_check(dir: &Utf8Path) -> io::Result<()> {
    let [rap_args, cargo_args] = args::rap_and_cargo_args();
    let mut build = prepare_check(dir, rap_args, cargo_args)?;
    let cmd = &mut build.command;
    if args::dashboard_requested() {
        if needs_line_progress(cargo_args) {
            cmd.env("RAPX_PROGRESS_LINE_ONLY", "1");
        } else if std::io::IsTerminal::is_terminal(&std::io::stderr()) {
            configure_dashboard(cmd, false, true);
        }
    }
    if !cmd.status()?.success() {
        return Err(io::Error::other("Finished with non-zero exit code."));
    }
    build.finish()
}

fn needs_line_progress(cargo_args: &[String]) -> bool {
    cargo_args.iter().any(|arg| {
        matches!(
            arg.as_str(),
            "--workspace"
                | "--all"
                | "--all-targets"
                | "--bins"
                | "--examples"
                | "--tests"
                | "--benches"
        ) || arg == "--jobs"
            || arg.starts_with("--jobs=")
            || arg.starts_with("-j")
    }) || cargo_args
        .iter()
        .filter(|arg| arg.starts_with("-p") || *arg == "--package" || arg.starts_with("--package="))
        .nth(1)
        .is_some()
}

fn configure_dashboard(cmd: &mut Command, fullscreen: bool, serial: bool) {
    if serial {
        cmd.arg("--jobs").arg("1");
    }
    cmd.env(
        "RAPX_PROGRESS_TERMINAL",
        if fullscreen { "fullscreen" } else { "1" },
    );
    cmd.env("CARGO_TERM_PROGRESS_WHEN", "never");
}

pub(crate) fn run_launch(launch: Launch, launcher: Option<&LauncherHeader>) -> io::Result<Report> {
    let Launch {
        directory,
        command,
        rap_args,
        mut cargo_args,
        build_target,
        package_scope,
    } = launch;
    if let Some(target) = &build_target {
        cargo_args.extend(["--target".to_owned(), target.clone()]);
    }
    let mut build = prepare_check(&directory, &rap_args, &cargo_args)?;
    let cmd = &mut build.command;
    let serial = matches!(command, "check" | "verify");
    let fullscreen = launcher.is_some();
    if fullscreen || serial {
        configure_dashboard(cmd, fullscreen, serial);
    }
    let report = Report::run(
        cmd,
        directory.as_std_path(),
        command,
        &package_scope,
        build_target.as_deref(),
        launcher,
    )?;
    if report.succeeded() {
        build.finish()?;
    }
    Ok(report)
}

struct AnalysisBuild {
    command: Command,
    clean: Command,
    // Serialize the entire clean/check pair, including interactive launches.
    _lock: File,
}

impl AnalysisBuild {
    fn refresh(&mut self) -> io::Result<()> {
        let output = self.clean.output()?;
        if !output.status.success() {
            return Err(io::Error::other(format!(
                "Failed to refresh RAPx workspace artifacts: {}",
                String::from_utf8_lossy(&output.stderr)
            )));
        }
        Ok(())
    }

    fn finish(&mut self) -> io::Result<()> {
        if args::rap_clean() {
            self.refresh()?;
        }
        Ok(())
    }
}

fn prepare_check(
    dir: &Utf8Path,
    rap_args: &[String],
    cargo_args: &[String],
) -> io::Result<AnalysisBuild> {
    rap_trace!("cargo check in package folder {dir}");

    rap_trace!("rap_args={rap_args:?}\tcargo_args={cargo_args:?}");

    let mut cmd = Command::new("cargo");
    cmd.current_dir(dir).arg("check");
    let mut clean = Command::new("cargo");
    clean
        .current_dir(dir)
        .args(["clean", "--workspace", "--release"]);
    let mut metadata_args = Vec::new();
    let mut root = None;
    let mut args = cargo_args.iter();
    while let Some(arg) = args.next() {
        let (name, inline) = arg
            .split_once('=')
            .map_or((arg.as_str(), None), |(k, v)| (k, Some(v)));
        match name {
            "--target-dir" | "--target" | "--manifest-path" | "-m" | "--config" => {
                let value = inline
                    .or_else(|| args.next().map(String::as_str))
                    .ok_or_else(|| io::Error::other(format!("missing {name} value")))?;
                if name == "--target-dir" {
                    root = Some(dir.join(value));
                    continue;
                }
                cmd.args([name, value]);
                clean.args([name, value]);
                if name != "--target" {
                    metadata_args.extend([name.to_owned(), value.to_owned()]);
                }
            }
            "--offline" | "--locked" | "--frozen" => {
                cmd.arg(arg);
                clean.arg(arg);
                metadata_args.push(arg.clone());
            }
            _ => {
                cmd.arg(arg);
            }
        }
    }
    let metadata = cargo_metadata::MetadataCommand::new()
        .current_dir(dir)
        .no_deps()
        .other_options(metadata_args)
        .exec()
        .map_err(io::Error::other)?;
    super::build_scripts::configure(&mut cmd, &metadata);

    // Cargo can replay diagnostics without running the wrapper, even for a
    // newly selected package previously built as a dependency. Refresh only
    // workspace members in a private cache, leaving normal builds untouched.
    let root = root.unwrap_or(metadata.target_directory);
    let cache = std::path::absolute(root.join("rapx-analysis"))?;
    fs::create_dir_all(&cache)?;
    let lock = File::options()
        .create(true)
        .truncate(false)
        .write(true)
        .open(cache.join(".lock"))?;
    lock.lock()?;
    let cache = cache.join("target");
    // A command-line build.build-dir overrides the environment. Keep both
    // final and intermediate artifacts inside the same locked directory.
    let build_dir = format!("build.build-dir={}", serde_json::to_string(&cache)?);
    for command in [&mut cmd, &mut clean] {
        command
            .arg("--target-dir")
            .arg(&cache)
            .arg("--config")
            .arg(&build_dir);
    }
    if !cargo_args.iter().any(|arg| arg == "--release") {
        cmd.arg("--release");
    }

    // arguments are stored in env variable and read by rapx
    cmd.env("RAPXFLAGS", rap_args.join(" "));

    if let Some(mut flags) = env::var_os("CARGO_ENCODED_RUSTFLAGS") {
        if !flags.is_empty() {
            flags.push("\x1f");
        }
        flags.push("-Zalways-encode-mir");
        cmd.env("CARGO_ENCODED_RUSTFLAGS", flags);
    } else {
        let mut flags = env::var_os("RUSTFLAGS").unwrap_or_default();
        if !flags.is_empty() {
            flags.push(" ");
        }
        flags.push("-Zalways-encode-mir");
        cmd.env("RUSTFLAGS", flags);
    }

    // Invoke actual cargo for the job, but with different flags.
    let cargo_rap_path = args::current_exe_path();
    cmd.env("RUSTC_WRAPPER", cargo_rap_path);

    rap_trace!("Command is: {:?}.", cmd);

    rap_info!("Running cargo check for analysis: {dir}");
    let mut build = AnalysisBuild {
        command: cmd,
        clean,
        _lock: lock,
    };
    build.refresh()?;
    Ok(build)
}

/// Just like running a cargo check in a folder.
fn default_run() {
    cargo_check(".".into());
}
