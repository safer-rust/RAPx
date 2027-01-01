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

Verification reports mark cleanup checkpoints with `[unwind]` in the heading.
Within paths, `*` marks each MIR cleanup block. For example, `[0, 8*, 9*]`
enters cleanup at `bb8`. Parentheses group the blocks of a loop induction step.

Path results show the alternatives in `any(...)` and group conditions that
must hold together in parentheses. Calls with different arguments appear on
separate lines. A count such as `(x2)` marks identical checks with the same
result on that path. For proved formulas longer than 80 characters, `...`
replaces whole terms. Failed and unknown formulas remain unabridged.

### Write permission

RAPx checks the `Writable` precondition at raw pointer writes and calls that
require write permission. It checks the pointer's recorded read-only flag
and the byte ranges allowed by each enclosing shared borrow. Zero-byte
writes pass. A known restriction takes precedence over an unresolved range.

When a call creates a mutable reference, a mandatory `Alias` check on the
source pointer includes write permission. RAPx reports this once under
`Alias`. Actual writes by the call still have their own `Writable` checks.

A pointer with no recorded restrictions passes this check even when its
origin is unknown. `Writable` alone does not establish ownership, allocation
validity, alignment, or the absence of conflicting live aliases.

### Recursive postconditions

For supported pure recursive functions, RAPx checks both `#[rapx::ensures(...)]`
and `#[rapx::rust_ensures(predicate)]` by induction before reusing them at
call sites. The Rust predicate takes the original arguments and a shared
reference to the result. For example, this predicate checks the zero case
and common divisibility of a GCD result.

```rust
fn gcd_post(a: usize, b: usize, result: &usize) -> bool {
    let d = *result;
    ((d == 0) == (a == 0 && b == 0))
        && (d == 0 || (a % d == 0 && b % d == 0))
}

#[rapx::rust_ensures(gcd_post)]
const fn gcd(a: usize, b: usize) -> usize {
    if b != 0 { gcd(b, a % b) } else { a }
}
```

The short-circuit guard ensures each unsigned remainder has a nonzero
divisor. RAPx checks this on every path that evaluates `%`.

### Loop invariants

For verification, omitting a loop invariant has the same effect as writing
`#[rapx::loops::invariant()]`. RAPx tries to prove inferred facts on entry
and on every backedge. If it cannot prove a loop summary, it can still check
bounded paths and reports the loop bound when it limits coverage. Explicit
invariants add proof obligations.

For a single loop whose condition compares `usize` values, RAPx can try
both upper and lower bounds. For example, starting at zero and incrementing
by one in `while i != limit` can establish `i <= limit`. If a candidate
fails, RAPx rechecks the remaining bounds without it. These inferred bounds
apply only to scalar checks inside the loop. Bounds can refer to fields
of scalar tuples, including nested fields such as `limits.1.0`. Each
backedge must preserve the bound even if the loop writes to that field.
When a call or indirect write may change a borrowed tuple field, numeric
induction forgets its value and keeps facts about disjoint fields. Taking
a raw address or borrowing the whole tuple disables this fallback.

For a raw pointer loop that saves a successor before releasing the current
node, RAPx checks which facts hold for both the initial pointer and the
saved successor on the non-null branch. It also checks that the successor
survives the release. A recognized acyclicity predicate must follow the
same field from the same starting point. For private links, RAPx can also
prove that each link points to a newer allocation.

For a loop that consumes a `Vec`, RAPx can prove that a private accumulator
satisfies its struct invariants on return. It checks the initial constructor,
the method called with each item, and the move to the return place after
iterator exhaustion. See [the raw pointer list](rapx/tests/verify_cases/linked_list_rawptr/src/lib.rs).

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

Use `Tag(self)` for a method taking `&self` alone. For a predicate taking
fields by value, list the fields in parameter order. RAPx checks each
integer, boolean or raw pointer type against the corresponding parameter.
Multiple parameters require safety-tags 0.11.5 or later.

```rust
tag!(Fits(offset: usize, capacity: usize) -> bool { offset <= capacity });

#[rapx::invariant(Fits(offset, capacity))]
struct Buffer {
    capacity: usize,
    offset: usize,
}
```

With safety-tags 0.11.6 or later, module-level predicates can declare type
parameters. RAPx infers them from the field types and checks the declared
bounds. For example, both fields in `BothNull(head, tail)` must point to
the same type.

```rust
tag!(BothNull<T>(head: *mut T, tail: *mut T) -> bool {
    head.is_null() && tail.is_null()
});
```

You can also refer to a method directly with
`#[rapx::invariant(self.valid())]`. RAPx analyzes the
predicate’s MIR. Unsupported operations and unresolved pointer traversals
can yield `UNKNOWN`. See the [verification examples](rapx/tests/verify_units/contracts/rust_invariants/src/lib.rs).

For single-successor traversals, RAPx can infer the null case, the result
of visiting a node twice, and the field followed at each step. It recognizes
a loop or a local tail-recursive helper that shares one visited set. When
the predicate requires a finite chain of distinct nodes, RAPx can prove
preservation across supported fresh-node appends and head removal. A forward
traversal alone gives no guarantee about back links.

The [raw pointer list](rapx/tests/verify_cases/linked_list_rawptr/src/lib.rs)
declares `InverseLinks(head, tail)` to check predecessors and endpoints.
It also names the forward traversal `Acyclic(head)` so the loop can express
what survives each release. Both `clear` and `drop` explicitly require
`Acyclic(current)` and a cursor that is either null or an aligned, valid,
typed pointer to an owned node. Both proofs check that the cursor
starts at the head and advances to the saved successor without changing
the remaining links. The remaining chain may still point back to a freed
predecessor, so the loop does not inherit `InverseLinks`.

## Quick Start

Install the Z3 development library (5.5 recommended) and `pkg-config`.

```shell
rustup toolchain install nightly --profile minimal --component rustc-dev,rust-src,llvm-tools-preview
cargo +nightly install rapx
```

See the [RAPx Book](https://safer-rust.github.io/RAPx-Book/) for details.
