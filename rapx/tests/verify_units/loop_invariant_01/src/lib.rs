#![feature(register_tool, stmt_expr_attributes)]
#![register_tool(rapx)]
#![allow(dead_code)]

#[rapx::requires(ValidNum(_value == _limit), kind = "precond")]
unsafe fn require_equal(_value: usize, _limit: usize) {}

#[rapx::requires(ValidNum(_value < 4), kind = "precond")]
unsafe fn require_less_than_four(_value: usize) {}

// Only the loop requests verification. The successor uses its exit state.
pub fn count_to_limit(limit: usize) {
    let mut value = 0usize;
    let mut i = 0usize;
    #[rapx::loop_requires(i == 0)]
    #[rapx::loop_invariant(i <= limit, value == i)]
    #[rapx::loop_ensures(value == limit)]
    while i < limit {
        value += 1;
        i += 1;
    }
    unsafe { require_equal(value, limit) };
}

pub fn count_without_bound(limit: usize) {
    let mut value = 0usize;
    let mut i = 0usize;
    #[rapx::loop_invariant(i <= limit, value == i)]
    while i < limit {
        value += 1;
        i += 1;
    }
    unsafe { require_less_than_four(value) };
}

pub fn wrong_entry_requirement(limit: usize) -> usize {
    let mut i = 0usize;
    #[rapx::loop_requires(i > 0)]
    #[rapx::loop_invariant(i <= limit)]
    while i < limit {
        i += 1;
    }
    i
}

pub fn wrong_second_backedge(limit: usize, skip: bool) -> usize {
    let mut i = 0usize;
    let mut value = 0usize;
    #[rapx::loop_invariant(value == i, i <= limit)]
    while i < limit {
        i += 1;
        if skip {
            continue;
        }
        value += 1;
    }
    value
}

pub fn early_exit(limit: usize, stop: usize) -> usize {
    let mut i = 0usize;
    #[rapx::loop_invariant(i <= limit)]
    #[rapx::loop_ensures(i <= limit)]
    while i < limit {
        if i == stop {
            break;
        }
        i += 1;
    }
    i
}

pub fn wrong_break_postcondition(limit: usize, stop: usize) -> usize {
    let mut i = 0usize;
    #[rapx::loop_invariant(i <= limit)]
    #[rapx::loop_ensures(i == limit)]
    while i < limit {
        if i == stop {
            break;
        }
        i += 1;
    }
    i
}

pub fn zero_iterations(limit: usize) -> usize {
    let mut i = 0usize;
    #[rapx::loop_invariant(i <= limit)]
    #[rapx::loop_ensures(i > 0)]
    while i < limit {
        i += 1;
    }
    i
}

pub fn unknown_name(limit: usize) -> usize {
    let mut i = 0usize;
    #[rapx::loop_invariant(misspelled <= limit)]
    while i < limit {
        i += 1;
    }
    i
}

#[rapx::requires(ValidNum(_i < _limit), kind = "precond")]
unsafe fn require_less(_i: u8, _limit: u8) {}

pub fn checkpoint_inside(limit: u8) -> u8 {
    let mut i = 0u8;
    #[rapx::loop_invariant(ValidNum(i <= limit))]
    #[rapx::loop_ensures(i == limit)]
    loop {
        if i >= limit {
            break;
        }
        unsafe { require_less(i, limit) };
        i += 1;
    }
    i
}

pub fn wrong_initial_invariant(limit: usize) -> usize {
    let mut i = 0usize;
    #[rapx::loop_invariant(i > 0)]
    while i < limit {
        i += 1;
    }
    i
}

pub fn heap_outside_fragment(data: &mut [u8], limit: usize) -> usize {
    let mut i = 0usize;
    #[rapx::loop_invariant(i <= limit)]
    while i < limit {
        data[i] = 0;
        i += 1;
    }
    i
}

pub fn two_nested_loops(n: usize, m: usize) -> usize {
    let mut i = 0;
    #[rapx::loop_invariant(i <= n)]
    while i < n {
        let mut j = 0;
        while j < m {
            j += 1;
        }
        i += 1;
    }
    i
}

pub fn shadowed_binding(n: usize) -> usize {
    let mut i = 0;
    #[rapx::loop_invariant(i <= n)]
    while i < n {
        let i = &mut i;
        *i += 1;
    }
    i
}

const NEGATIVE_ONE: i8 = -1;

// The entry precondition has a witness, x = -1. Interpreting its raw bits
// as 255 would make the entry unreachable and prove a false requirement.
/// # Safety
/// The caller supplies `x == NEGATIVE_ONE`.
#[rapx::requires(ValidNum(x == NEGATIVE_ONE), kind = "precond")]
pub unsafe fn signed_named_precondition(x: i8, limit: usize) -> usize {
    let mut i = 0;
    #[rapx::loop_requires(x == 0)]
    #[rapx::loop_invariant(i <= limit)]
    while i < limit {
        i += 1;
    }
    i
}

#[rapx::requires(ValidNum(_x <= _x), kind = "precond")]
#[rapx::requires(ValidNum(_x < NEGATIVE_ONE), kind = "precond")]
unsafe fn require_below_minus_one(_x: i8) {}

pub fn signed_named_call_contract(limit: usize) {
    let mut i = 0;
    #[rapx::loop_invariant(i <= limit)]
    while i < limit {
        i += 1;
    }
    unsafe { require_below_minus_one(0) };
}

pub fn count_with_bound(requested: usize) {
    let limit = if requested < 4 { requested } else { 3 };
    let mut i = 0;
    #[rapx::loop_invariant(i <= limit)]
    while i < limit {
        i += 1;
    }
    unsafe { require_less_than_four(i) };
}

/// # Safety
/// `limit` must be less than four for the final call.
#[rapx::requires(ValidNum(limit < 4), kind = "precond")]
pub unsafe fn count_with_caller_bound(limit: usize) {
    let mut i = 0;
    #[rapx::loop_invariant(i <= limit)]
    while i < limit {
        i += 1;
    }
    unsafe { require_less_than_four(i) };
}

// Negative control: a safe caller can pass 4. The annotation alone cannot
// establish the loop's entry requirement.
#[rapx::requires(ValidNum(limit < 4), kind = "precond")]
pub fn safe_requires_does_not_bound_input(limit: usize) -> usize {
    let mut i = 0;
    #[rapx::loop_requires(limit < 4)]
    #[rapx::loop_invariant(i <= limit)]
    while i < limit {
        i += 1;
    }
    i
}
