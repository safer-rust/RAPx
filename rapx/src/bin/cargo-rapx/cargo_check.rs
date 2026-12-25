use crate::{args, menu::Launch, report::Report};
use cargo_metadata::camino::Utf8Path;
use rapx::util::{dashboard::LauncherHeader, log::rap_error_and_exit};
use std::{env, io, process::Command};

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
    let mut cmd = prepare_check(dir, rap_args, cargo_args);
    if args::dashboard_requested() {
        if needs_line_progress(cargo_args) {
            cmd.env("RAPX_PROGRESS_LINE_ONLY", "1");
        } else if std::io::IsTerminal::is_terminal(&std::io::stderr()) {
            configure_dashboard(&mut cmd, false, true);
        }
    }
    if !cmd.status()?.success() {
        return Err(io::Error::other("Finished with non-zero exit code."));
    }
    finish_check(dir, cargo_args);
    Ok(())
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
    let mut cmd = prepare_check(&directory, &rap_args, &cargo_args);
    let serial = matches!(command, "check" | "verify");
    let fullscreen = launcher.is_some();
    if fullscreen || serial {
        configure_dashboard(&mut cmd, fullscreen, serial);
    }
    let report = Report::run(
        &mut cmd,
        directory.as_std_path(),
        command,
        &package_scope,
        build_target.as_deref(),
        launcher,
    )?;
    if report.succeeded() {
        finish_check(&directory, &cargo_args);
    }
    Ok(report)
}

fn prepare_check(dir: &Utf8Path, rap_args: &[String], cargo_args: &[String]) -> Command {
    // always clean before check due to outdated except `RAPX_CLEAN` is false
    if args::rap_clean() {
        rap_info!("Cleaning Cargo workspace before analysis: {dir}");
    }
    cargo_clean(dir, args::rap_clean(), cargo_args);

    rap_trace!("cargo check in package folder {dir}");

    rap_trace!("rap_args={rap_args:?}\tcargo_args={cargo_args:?}");

    /* Here we prepare the cargo command as cargo check, which is similar to build, but much faster */
    let mut cmd = Command::new("cargo");
    cmd.current_dir(dir).arg("check");
    super::build_scripts::configure(&mut cmd, super::build_scripts::collect(dir, cargo_args));

    /* set the target as a filter for phase_rustc_rap */
    cmd.args(cargo_args);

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
    cmd
}

fn finish_check(dir: &Utf8Path, cargo_args: &[String]) {
    // Run `cargo clean` again to avoid polluting
    // the output of `cargo check`
    if args::rap_clean() {
        rap_info!("Cleaning Cargo workspace after analysis: {dir}");
    }
    cargo_clean(dir, args::rap_clean(), cargo_args);
}

fn cargo_clean(dir: &Utf8Path, really: bool, cargo_args: &[String]) {
    if really {
        rap_trace!("cargo clean in package folder {dir}");
        let release = cargo_args.iter().any(|arg| arg == "--release");
        let mut clean = Command::new("cargo");
        clean.arg("clean").arg("--workspace").current_dir(dir);
        if release {
            clean.arg("--release");
        }
        let out = clean.output();
        match out {
            Ok(o) if o.status.success() => {}
            _ => {
                let mut clean = Command::new("cargo");
                clean.arg("clean").current_dir(dir);
                if release {
                    clean.arg("--release");
                }
                let out = clean.output();
                match out {
                    Ok(o) if o.status.success() => {}
                    Ok(o) => {
                        rap_debug!(
                            "cargo clean non-zero exit: {}",
                            String::from_utf8_lossy(&o.stderr)
                        );
                    }
                    Err(err) => {
                        rap_error_and_exit(format!("`cargo clean` exits unexpectedly:\n{err}"));
                    }
                }
            }
        }
    }
}

/// Just like running a cargo check in a folder.
fn default_run() {
    cargo_check(".".into());
}
