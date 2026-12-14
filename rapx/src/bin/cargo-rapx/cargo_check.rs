use crate::args;
use cargo_metadata::{Metadata, MetadataCommand, camino::Utf8Path};
use rapx::util::log::rap_error_and_exit;
use std::{env, process::Command};

mod workspace;

pub fn run() {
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
}

fn cargo_check(dir: &Utf8Path) {
    let [rap_args, cargo_args] = args::rap_and_cargo_args();
    let mut command = MetadataCommand::new();
    command.current_dir(dir).no_deps();
    if let Some(path) =
        args::option(cargo_args, "--manifest-path").or_else(|| args::option(cargo_args, "-m"))
    {
        command.manifest_path(path);
    }
    let metadata = command
        .exec()
        .unwrap_or_else(|err| rap_error_and_exit(format!("Failed to load Cargo workspace: {err}")));
    let target_dir = args::option(cargo_args, "--target-dir");
    if args::rap_clean() {
        rap_info!(
            "Cleaning Cargo workspace before analysis: {}",
            metadata.workspace_root
        );
        cargo_clean(dir, &metadata, target_dir);
    }

    rap_trace!("cargo check in package folder {dir}");
    rap_trace!("rap_args={rap_args:?}\tcargo_args={cargo_args:?}");

    /* Here we prepare the cargo command as cargo check, which is similar to build, but much faster */
    let mut cmd = Command::new("cargo");
    cmd.current_dir(dir).arg("check");
    super::build_scripts::configure(&mut cmd, super::build_scripts::collect(&metadata));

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

    rap_info!(
        "Running cargo check for analysis: {}",
        metadata.workspace_root
    );
    let mut child = cmd.spawn().expect("Could not run cargo check.");
    if !child.wait().unwrap().success() {
        rap_error_and_exit("Finished with non-zero exit code.");
    }

    // Run `cargo clean` again to avoid polluting
    // the output of `cargo check`
    if args::rap_clean() {
        rap_info!(
            "Cleaning Cargo workspace after analysis: {}",
            metadata.workspace_root
        );
        cargo_clean(dir, &metadata, target_dir);
    }
}

fn cargo_clean(dir: &Utf8Path, metadata: &Metadata, target_dir: Option<&str>) {
    // Use the same workspace as the build-script scan, even when invoked
    // from another project. Explicit packages also work on older Cargo
    // versions without clean --workspace and preserve unrelated artifacts.
    let packages = metadata.workspace_packages();
    if packages.is_empty() {
        return;
    }
    let mut clean = Command::new("cargo");
    clean
        .current_dir(dir)
        .args(["clean", "--manifest-path"])
        .arg(metadata.workspace_root.join("Cargo.toml"));
    if let Some(path) = target_dir {
        clean.arg("--target-dir").arg(path);
    }
    for package in packages {
        clean.arg("--package").arg(&package.name);
    }
    let output = clean.output().unwrap_or_else(|err| {
        rap_error_and_exit(format!("`cargo clean` exits unexpectedly:\n{err}"))
    });
    if !output.status.success() {
        rap_error_and_exit(format!(
            "Failed to clean analysis artifacts: {}",
            String::from_utf8_lossy(&output.stderr)
        ));
    }
}

/// Just like running a cargo check in a folder.
fn default_run() {
    cargo_check(".".into());
}
