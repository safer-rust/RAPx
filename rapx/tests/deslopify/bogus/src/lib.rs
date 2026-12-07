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
