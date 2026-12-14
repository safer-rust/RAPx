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

#[rapx::requires(ValidNum(_i < _limit), kind = "precond")]
unsafe fn require_less(_i: usize, _limit: usize) {}

pub fn bounded_early_exit(requested: usize, stop: usize) -> usize {
    let limit = if requested < 4 { requested } else { 3 };
    let mut i = 0;
    #[rapx::loop_invariant(ValidNum(i <= limit))]
    #[rapx::loop_ensures(i < 4)]
    loop {
        if i >= limit || i == stop {
            break;
        }
        unsafe { require_less(i, limit) };
        i += 1;
    }
    i
}

pub fn wrong_break_postcondition(limit: usize, stop: usize) -> usize {
    let mut i = 0usize;
    let mut stopped = 0usize;
    #[rapx::loop_invariant(stopped == 0)]
    #[rapx::loop_ensures(stopped == 0)]
    while i < limit {
        if i == stop {
            // This assignment must execute before checking the break exit.
            stopped = 1;
            break;
        }
        i += 1;
    }
    stopped
}

macro_rules! mark_stopped {
    ($flag:ident) => {
        $flag = 1;
    };
}

pub fn wrong_macro_break_postcondition(limit: usize, stop: usize) -> usize {
    let mut i = 0usize;
    let mut stopped = 0usize;
    #[rapx::loop_invariant(stopped == 0)]
    #[rapx::loop_ensures(stopped == 0)]
    while i < limit {
        if i == stop {
            mark_stopped!(stopped);
            break;
        }
        i += 1;
    }
    stopped
}

#[test]
fn both_break_arms_set_stopped() {
    assert_eq!(wrong_break_postcondition(1, 0), 1);
    assert_eq!(wrong_macro_break_postcondition(1, 0), 1);
}

pub fn count_after_early_return(limit: usize) -> usize {
    if limit == 0 {
        return 17;
    }
    let mut i = 0usize;
    #[rapx::loop_requires(limit > 0)]
    #[rapx::loop_invariant(i <= limit)]
    #[rapx::loop_ensures(i == limit)]
    while i < limit {
        i += 1;
    }
    i
}

pub fn count_with_unused_float(limit: usize, _sample: f32) -> usize {
    let mut i = 0usize;
    #[rapx::loop_invariant(i <= limit)]
    #[rapx::loop_ensures(i == limit)]
    while i < limit {
        i += 1;
    }
    i
}

pub fn count_with_float_guard(limit: usize, sample: f32) -> usize {
    let bound = if sample < 0.0 { 0 } else { limit };
    let mut i = 0usize;
    #[rapx::loop_invariant(i <= bound)]
    #[rapx::loop_ensures(i == bound)]
    while i < bound {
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

pub fn wrong_initial_invariant(limit: usize) -> usize {
    let mut i = 0usize;
    #[rapx::loop_invariant(i > 0)]
    while i < limit {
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

// A safe caller can pass 4, so the call after the loop cannot be proved.
#[rapx::requires(ValidNum(limit < 4), kind = "precond")]
pub fn safe_requires_does_not_bound_input(limit: usize) {
    let mut i = 0;
    #[rapx::loop_invariant(i <= limit)]
    while i < limit {
        i += 1;
    }
    unsafe { require_less_than_four(i) };
}
