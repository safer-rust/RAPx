#![allow(dead_code, unused_assignments, unused_variables)]

fn constant_branch() -> usize {
    let value = 0usize;
    if value == 1 { 9 } else { 2 }
}

fn repeated_boolean_gate(gate: bool) -> usize {
    if gate { if gate { 1 } else { 9 } } else { 2 }
}

fn nested_constant_guard() -> usize {
    let value = 2usize;
    if value == 2 {
        if value == 3 { 9 } else { 1 }
    } else {
        8
    }
}

fn contradictory_bounds(value: usize) -> usize {
    if value > 10 {
        if value < 5 {
            return 99;
        }
    }
    value
}

// Two ways to reach four independent switches, plus the contradictory return.
// The full CFG has 33 paths but only one prefix reaches the inner switch.
fn long_suffix(mut x: u32, a: bool, b: bool, c: bool, d: bool) -> u32 {
    if x > 10 {
        if x < 5 { return 97; }
    }
    if a { x ^= 1; }
    if b { x ^= 2; }
    if c { x ^= 4; }
    if d { x ^= 8; }
    x
}

// Stopping at the target alone still enumerates 128 bypasses. The last
// switch exceeds its own prefix limit without invalidating the earlier proof.
fn large_bypass(mut x: u32, a: bool, b: bool, c: bool, d: bool, e: bool, f: bool, g: bool) -> u32 {
    if x > 10 {
        if x < 5 { return 98; }
        return x;
    }
    if a { x ^= 1; }
    if b { x ^= 2; }
    if c { x ^= 4; }
    if d { x ^= 8; }
    if e { x ^= 16; }
    if f { x ^= 32; }
    if g { x ^= 64; }
    x
}

fn both_prefixes_impossible(flag: bool) -> u32 {
    let x = if flag { 11 } else { 12 };
    if x < 5 { return 96; }
    x
}

fn prefixes_disagree(flag: bool) -> u32 {
    let x = if flag { 11 } else { 2 };
    if x < 5 { return 1; }
    x
}

// The prefix with y = 1 cannot reach the inner switch.
fn pruned_before_target(flag: bool, x: u32) -> u32 {
    let y = if flag { x } else { 1 };
    if y > 10 {
        if y < 5 { return 95; }
    }
    y
}

fn cfg_before_target(x: u32) -> u32 {
    let y = if cfg!(any()) { 3 } else { x };
    if y > 10 {
        if y < 5 { return 94; }
    }
    y
}

fn rewritten_input(mut x: u32, replacement: u32) -> u32 {
    if x > 10 {
        x = replacement;
        if x < 5 { return 1; }
    }
    x
}

// Both values of flag reach the nested switch, including the negative case.
fn signed_prefix(flag: bool, gate: bool) -> i32 {
    let x = if flag { -1 } else { 1 };
    if x < 2 && gate {
        if flag { return 11; }
    }
    3
}

// Six independent switches would exceed the limit, but this gate is stable.
fn repeated_gate_before_target(mut x: u32, gate: bool) -> u32 {
    if gate { x ^= 1; }
    if gate { x ^= 2; }
    if gate { x ^= 4; }
    if gate { x ^= 8; }
    if gate { x ^= 16; }
    if gate { x ^= 32; }
    if x > 10 {
        if x < 5 { return 93; }
    }
    x
}

fn prefix_written_through_borrow(flag: bool) -> u32 {
    let mut x = if flag { 1 } else { 0 };
    if flag { *(&mut x) = 0; }
    if x == 0 {
        if flag { return 12; }
    }
    2
}

// The first 32 prefixes agree about a. Only the other half can refute a
// spurious proof about one of the last switch's arms.
fn truncated_prefixes(a: bool, b: bool, c: bool, d: bool, e: bool, f: bool) -> u32 {
    let mut bits = 0;
    if a { bits |= 32; }
    if b { bits |= 16; }
    if c { bits |= 8; }
    if d { bits |= 4; }
    if e { bits |= 2; }
    if f { bits |= 1; }
    if a { bits ^ 1 } else { bits ^ 2 }
}

fn feasible_bounds(value: usize) -> usize {
    if value > 10 {
        if value < 20 {
            return 1;
        }
    }
    value
}

fn generic_constant_branch<T>(_value: T) -> usize {
    let value = 0usize;
    if value == 1 { 9 } else { 2 }
}

fn generic_size_branch<T>() -> usize {
    if std::mem::size_of::<T>() == 0 { 9 } else { 2 }
}

fn dead_branch_before_loop(mut count: usize) -> usize {
    let value = 0usize;
    let result = if value == 1 { 9 } else { 2 };
    while count > 0 {
        count -= 1;
    }
    result
}

fn branch_reached_on_later_iteration(mut count: usize) -> usize {
    let mut iteration = 0;
    while count > 0 {
        if iteration == 1 { return 9; }
        iteration += 1;
        count -= 1;
    }
    2
}

fn dead_branch_inside_loop(mut count: usize) -> usize {
    let fixed = 0usize;
    while count > 0 {
        if fixed == 1 { return 9; }
        count -= 1;
    }
    2
}

fn dead_branch_after_loop(mut count: usize) -> usize {
    let fixed = 0usize;
    while count > 0 { count -= 1; }
    if fixed == 1 { 9 } else { 2 }
}

fn loop_branch_written_through_borrow(mut count: usize) -> usize {
    let mut value = 0usize;
    while count > 0 {
        if count == 1 { *(&mut value) = 1; }
        if value == 1 { return 9; }
        count -= 1;
    }
    2
}

fn cfg_only() -> usize {
    if cfg!(any()) {
        1
    } else if cfg!(all()) {
        2
    } else {
        3
    }
}

fn cfg_negated() -> usize {
    if !cfg!(all()) { 1 } else { 2 }
}

fn cfg_combined(flag: bool) -> usize {
    if cfg!(any()) && flag { 1 } else if cfg!(all()) || flag { 2 } else { 3 }
}

fn cfg_and_dead() -> usize {
    let platform = if cfg!(target_os = "windows") { 1 } else { 2 };
    let value = 0usize;
    if value == 1 { 9 } else { platform }
}

struct NestedRule { spec: NestedSpec }
enum NestedSpec { Other, Artifact(NestedCheck) }
enum NestedCheck { Line, Diff, Command, Unsupported }

fn nested_enum_variant(rule: &NestedRule) -> usize {
    if matches!(rule.spec, NestedSpec::Artifact(NestedCheck::Unsupported)) {
        return 1;
    }
    2
}

enum ResponseError { Server { status_code: u16 }, Other }

fn response_status(err: ResponseError) -> usize {
    if matches!(err, ResponseError::Server { status_code: 409 }) { 1 } else { 0 }
}
