# <img src="https://raw.githubusercontent.com/safer-rust/RAPx/main/logo.png" width="50%">
RAPx (Rust Agentic Programming eXtensions) is a framework that empowers coding agents with Rust-specific program analysis, safety verification, and automated code reasoning capabilities.

[![license: MPL 2.0](https://img.shields.io/badge/license-MPL%202.0-brightgreen)](./LICENSE-MPL) [![crates.io](https://img.shields.io/badge/crates.io-latest-orange)](https://crates.io/crates/rapx) [![docs.rs](https://img.shields.io/badge/docs-docs.rs-blue)](https://docs.rs/rapx)

## Features

<p align="center"><img src="https://raw.githubusercontent.com/safer-rust/RAPx/main/feature.png" alt="RAPx features" width="80%"></p>

## Usage

Run RAPx from a Cargo project while developing or reviewing agent-written Rust code.

**Interactive mode**

Run `cargo rapx` in a terminal to choose what to analyze and view results in the interactive dashboard.

**Command-line mode**

Run `cargo rapx <command> --help` for options. Arguments after `--` go to
`cargo check`.

| Command | What it reports |
| --- | --- |
| `cargo rapx deslopify` | Redundant fields and parameters, unused crate-local functions, and unreachable code blocks. |
| `cargo rapx check` | Use-after-free, double-free, and memory leaks. |
| `cargo rapx audit` | Counts unsafe APIs and audits their `# Safety` documentation. |
| `cargo rapx verify` | Verifies safety obligations; user-defined unsafe APIs may need additional [contract annotations](https://github.com/safer-rust/safety-tags). |
| `cargo rapx perf` | Proved redundant bounds/borrowed UTF-8 checks and Vec front-operation findings; heuristic suggestions for other encoding operations, allocations, cloning, and collections. |

Use `--crate` or `--module` with `audit`, `check`, `deslopify`, or `verify` to narrow targets.
Use the global `--jobs N` option with `verify` or `check` to analyze functions in parallel within each crate. The default is one job.
Run `cargo rapx check --progress dashboard` or `cargo rapx verify --progress dashboard` to show live progress for a single run.
The dashboard runs one Cargo compiler process at a time. Redirected output,
workspace-wide runs, repeated package selectors, and explicit Cargo job settings
use line-based progress.
Use `cargo rapx verify --aggressive` to check unannotated unsafe targets against unconstrained inputs when auditing `# Safety` docs.

To audit all members of the current workspace, run `cargo rapx audit -- --workspace`.
If your project contains multiple Cargo workspaces, run `RAPX_RECURSIVE=deep cargo rapx audit`
from the project root. RAPx recursively finds workspaces and audits each member separately.

## Quick Start

Install the Z3 development library (version 4.13.3 or newer). On Ubuntu 26.04,
install the `libz3-dev` and `pkg-config` packages.

Install the latest `nightly` toolchain, on which rapx is compiled. This just needs to be done once on your machine. If the toolchain exists,
this will do nothing.

```shell
rustup toolchain install nightly --profile minimal --component rustc-dev,rust-src,llvm-tools-preview
cargo +nightly install rapx --git https://github.com/safer-rust/RAPx.git
```

The project is still under heavy development. For further details, please refer to the [RAPx-Book](https://safer-rust.github.io/RAPx-Book/).
