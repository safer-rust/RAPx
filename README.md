# <img src="https://raw.githubusercontent.com/safer-rust/RAPx/main/logo.png" width="50%">
RAPx (Rust Agentic Programming eXtensions) is a framework that empowers coding agents with Rust-specific program analysis, safety verification, and automated code reasoning capabilities.

[![license: MPL 2.0](https://img.shields.io/badge/license-MPL%202.0-brightgreen)](./LICENSE-MPL) [![crates.io](https://img.shields.io/badge/crates.io-latest-orange)](https://crates.io/crates/rapx) [![docs.rs](https://img.shields.io/badge/docs-docs.rs-blue)](https://docs.rs/rapx)

## Features

<p align="center"><img src="https://raw.githubusercontent.com/safer-rust/RAPx/main/feature.png" alt="RAPx features" width="80%"></p>

## Usage

Run RAPx from a Cargo project while developing or reviewing agent-written Rust code.
Run `cargo rapx <command> --help` for options. Arguments after `--` go to
`cargo check`.

| Command | What it reports |
| --- | --- |
| `cargo rapx deslopify` | Redundant fields and parameters, unused crate-local functions, and unreachable code blocks. |
| `cargo rapx check` | Use-after-free, double-free, and memory leaks. |
| `cargo rapx audit` | Counts unsafe APIs and audits their `# Safety` documentation. |
| `cargo rapx verify` | Verifies safety obligations; user-defined unsafe APIs may need additional contract annotations. |
| `cargo rapx perf` | Proved redundant bounds/borrowed UTF-8 checks and Vec front-operation findings; heuristic suggestions for other encoding operations, allocations, cloning, and collections. |

Use `--crate` or `--module` with `audit`, `check`, `deslopify`, or `verify` to narrow targets.
Use `cargo rapx verify --aggressive` to check unannotated unsafe targets against unconstrained inputs when auditing `# Safety` docs.

### Loop invariants

Place a contract on a `while` or `loop` expression. The annotation selects its
function for `cargo rapx verify --mode targeted`. For example, this exit
condition holds for every `limit: usize`, including zero:

```rust
#![feature(register_tool, stmt_expr_attributes)]
#![register_tool(rapx)]

pub fn count(limit: usize) -> usize {
    let mut i = 0usize;
    let mut value = 0usize;
    #[rapx::loop_invariant(i <= limit, value == i)]
    #[rapx::loop_ensures(value == limit)]
    while i < limit {
        value += 1;
        i += 1;
    }
    value
}
```

| Annotation | Where RAPx proves each clause |
| --- | --- |
| `loop_requires(...)` | On the first arrival at the loop head, before testing the guard. |
| `loop_invariant(...)` | On first arrival and on every reachable backedge, including `continue`. |
| `loop_ensures(...)` | On each normal loop exit, including a false guard on first arrival and a `break`. |

Clauses are comma-separated comparisons of integer bindings and literals.
`ValidNum(i <= limit)` is also accepted. All three annotations are optional.
RAPx replaces loop-written scalar values with fresh values of the same width
and signedness, assumes the invariant at that arbitrary head, and checks one
iteration. Each normal exit continues with its own state. A claim such as
`value < 4` after this loop still needs a bound on `limit`.

The induction backend currently handles one single-entry scalar loop in a
function and direct numeric call-site obligations. Memory effects, ambiguous
source bindings, unsupported MIR, and exhausted budgets give `UNKNOWN`.
At a safe function entry, induction considers all inputs of the declared types.
An unsafe function may assume a caller precondition expressed as a direct
`ValidNum` comparison between scalar parameters or integer literals. A named
constant or inherited clause cannot supply an entry assumption or certify a
call in this backend.
`--debug-contracts` prints the source location, MIR header and bound predicates.
See the [executable examples](rapx/tests/verify_units/loop_invariant_01/src/lib.rs).

## Quick Start

Install the latest `nightly` toolchain, on which rapx is compiled. This just needs to be done once on your machine. If the toolchain exists,
this will do nothing.

```shell
rustup toolchain install nightly --profile minimal --component rustc-dev,rust-src,llvm-tools-preview
cargo +nightly install rapx --git https://github.com/safer-rust/RAPx.git
```

The project is still under heavy development. For further details, please refer to the [RAPx-Book](https://safer-rust.github.io/RAPx-Book/).
