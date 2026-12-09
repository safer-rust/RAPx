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
