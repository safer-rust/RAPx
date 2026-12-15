/*
    This is a cargo program to start RAPx.
    The file references the cargo file for Miri: https://github.com/rust-lang/miri/blob/master/cargo-miri/src/main.rs
*/
#![feature(rustc_private)]

#[macro_use]
extern crate rapx;

use crate::runner::*;
use clap::Parser;
use rapx::cli::{self, help};
use rapx::util::log::{init_log, rap_error_and_exit};
use std::{
    env,
    io::{self, IsTerminal},
};

mod args;
mod build_scripts;
mod cargo_check;
mod menu;
mod report;
mod runner;
mod screen;

fn phase_cargo_rap() -> io::Result<()> {
    rap_trace!("Start phase cargo-rapx.");
    if env::args_os().nth(2).is_none() && io::stdin().is_terminal() && io::stderr().is_terminal() {
        return menu::run(screen::Screen::enter()?);
    }
    let _ = args::cargo_cli();
    cargo_check::run()
}

fn phase_rustc_wrapper() {
    rap_trace!("Launch cargo-rapx again triggered by cargo check.");

    let is_primary = env::var("CARGO_PRIMARY_PACKAGE").is_ok();
    let package_name = env::var("CARGO_PKG_NAME").unwrap_or_default();
    let is_build_script = is_primary && build_scripts::is_build_script(args::skip2());

    // check `CARGO_PRIMARY_PACKAGE` to make sure we only run
    // rapx for the local crate, but not dependencies.
    // rapx only checks local crates
    if is_primary && !is_build_script {
        rap_debug!("run rapx for package {}", package_name);
        run_rap();
        return;
    }

    rap_debug!("run rustc for package {}", package_name);
    // for dependencies and some special crate types, run rustc as usual
    run_rustc();
}

#[derive(Parser, Debug)]
#[command(name = "cargo")]
#[command(bin_name = "cargo")]
#[command(version, about)]
#[command(styles = help::RAPX_STYLING)]
enum CargoCli {
    #[command(override_usage = help::styled_cargo_rapx_usage())]
    #[command(version= help::RAPX_VERSION)]
    #[command(before_help = help::RAPX_LOGO)]
    #[command(help_template = help::cargo_rapx_help_template())]
    Rapx(cli::RapxArgs),
}

fn main() {
    /* This function will be enteredd twice:
       1. When we run `cargo rapx ...`, cargo dispatches the execution to cargo-rapx.
      In this step, we set RUSTC_WRAPPER to cargo-rapx, and execute `cargo check ...` command;
       2. Cargo check actually triggers `path/cargo-rapx path/rustc` according to RUSTC_WRAPPER.
          Because RUSTC_WRAPPER is defined, Cargo calls the command: `$RUSTC_WRAPPER path/rustc ...`
    */

    // Init the log_system
    init_log().expect("Failed to init log.");

    match env::args().nth(1).as_deref() {
        Some("rapx") => {
            if let Err(error) = phase_cargo_rap() {
                rap_error_and_exit(error.to_string());
            }
        }
        Some(arg) if arg.ends_with("rustc") => phase_rustc_wrapper(),
        _ => rap_error_and_exit(
            "rapx must be called with either `rap` or `rustc` as first argument.",
        ),
    }
}
