<p align="left">
  <img src="https://raw.githubusercontent.com/safer-rust/RAPx/main/logo.png" alt="RAPx" width="38%" align="middle">
  &emsp;&emsp;&emsp;
  <img src="https://raw.githubusercontent.com/safer-rust/RAPx/main/engine.png" alt="RAPx engine" width="38%" align="middle">
</p>

RAPx (Rust Agentic Programming eXtensions) is a framework that empowers coding agents with Rust-specific program analysis, safety verification, and automated code reasoning capabilities.

[![license: MPL 2.0](https://img.shields.io/badge/license-MPL%202.0-brightgreen)](./LICENSE-MPL) [![crates.io](https://img.shields.io/badge/crates.io-latest-orange)](https://crates.io/crates/rapx) [![docs.rs](https://img.shields.io/badge/docs-docs.rs-blue)](https://docs.rs/rapx)

## Demo

<p align="center"><img src="https://raw.githubusercontent.com/safer-rust/RAPx/main/demo.gif" alt="RAPx demo" width="100%"></p>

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
| `cargo rapx audit` | Counts APIs and unsafe operations and checks `# Safety` coverage. |
| `cargo rapx verify` | Verifies safety obligations; user-defined unsafe APIs may need additional [contract annotations](https://github.com/safer-rust/safety-tags). |
| `cargo rapx perf` | Proved redundant bounds/borrowed UTF-8 checks and Vec front-operation findings; heuristic suggestions for other encoding operations, allocations, cloning, and collections. |

- Narrow `audit`, `check`, `deslopify`, or `verify` with `--crate` or `--module`.
- For `check` and `verify`, use `--jobs N` for parallel analysis or `--progress dashboard` for live progress.
- Run `cargo rapx verify --aggressive` to check unannotated unsafe APIs with unconstrained inputs.

### Project-defined struct invariants

With the `rapx` tool registered, use the Rust predicate form of
`safety_tags::tag!` in the struct’s module or inherent impl. This form
requires safety-tags 0.11.4 or later.

```rust
use safety_tags::tag;

tag!(Positive(value: usize) -> bool { value > 0 });

#[rapx::invariant(Positive(value))]
struct Counter {
    value: usize,
}
```

Use `Tag(self)` for a method taking `&self` or `Tag(field)` for a function
taking one scalar or raw pointer field by value. You can also refer to a
method directly with `#[rapx::invariant(self.valid())]`. RAPx analyzes the
predicate’s MIR. Unsupported operations and unresolved pointer traversals
can yield `UNKNOWN`. See the [verification examples](rapx/tests/verify_units/contracts/rust_invariants/src/lib.rs).

## Quick Start

Install the Z3 development library (5.5 recommended) and `pkg-config`.

```shell
rustup toolchain install nightly --profile minimal --component rustc-dev,rust-src,llvm-tools-preview
cargo +nightly install rapx
```

See the [RAPx Book](https://safer-rust.github.io/RAPx-Book/) for details.
