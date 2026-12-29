#![feature(register_tool, stmt_expr_attributes)]
#![register_tool(rapx)]

#[rapx::requires(ValidNum(_value <= _limit))]
unsafe fn at_most(_value: usize, _limit: usize) {}

#[rapx::verify]
pub fn implicit(limit: usize) {
    let mut i = 0;
    while i != limit {
        i += 1;
        unsafe { at_most(i, limit) };
    }
}

#[rapx::verify]
pub fn empty(limit: usize) {
    let mut i = 0;
    #[rapx::loops::invariant()]
    while i != limit {
        i += 1;
        unsafe { at_most(i, limit) };
    }
}

// Assuming both inequalities makes the loop body unreachable. The lower
// bound fails at entry, so the upper bound needs a fresh backedge proof.
#[rapx::verify]
pub fn overshoot(limit: usize, skip: bool) {
    let mut i = 0;
    while i != limit {
        if skip && i == 0 {
            i += 2;
            continue;
        }
        i += 1;
        unsafe { at_most(i, limit) };
    }
}

#[rapx::verify]
pub fn declared(limit: usize) {
    let mut i = 0;
    #[rapx::loops::invariant(i >= limit)]
    while i != limit {
        i += 1;
    }
}

// Both bounds hold initially. Once the lower bound fails on the first
// iteration, the next iteration can violate the upper bound too.
#[rapx::verify]
pub fn dependent(limit: usize, start: usize) {
    if start != limit {
        return;
    }
    let mut i = start;
    while i <= limit {
        if i == limit {
            i = 0;
        } else {
            i = limit + 1;
        }
        unsafe { at_most(i, limit) };
    }
}

// The initial copy must not identify i with limit on later iterations.
// For limit = 1, the first call sees 0 and the second sees 2.
#[rapx::verify]
pub fn direct_copy(limit: usize) {
    let mut i = limit;
    while i <= limit {
        if i == limit {
            i = 0;
        } else {
            i = limit + 1;
        }
        unsafe { at_most(i, limit) };
    }
}

// A field copied on entry also stops identifying the counter after a write.
#[rapx::verify]
pub fn projected_copy(pair: (usize, usize)) {
    let mut i = pair.0;
    while i <= pair.0 {
        if i == pair.0 {
            i = 0;
        } else {
            i = pair.0 + 1;
        }
        unsafe { at_most(i, pair.0) };
    }
}

#[rapx::verify]
pub fn repeated_read(pair: (usize, usize)) {
    let value = pair.0;
    unsafe { at_most(value, pair.0) };
}

#[rapx::verify]
pub fn distinct_fields(pair: (usize, usize)) {
    unsafe { at_most(pair.0, pair.1) };
}

#[rapx::verify]
pub fn stable_field(pair: (usize, usize)) {
    let mut i = pair.0;
    while i <= pair.0 {
        if i == pair.0 {
            i = 0;
        } else {
            i = pair.0;
        }
        unsafe { at_most(i, pair.0) };
    }
}

#[rapx::verify]
pub fn nested(bound: (usize, (usize, usize))) {
    let mut i = 0;
    while i != bound.1.0 {
        i += 1;
        unsafe { at_most(i, bound.1.0) };
    }
}

#[rapx::verify]
pub fn wrong_field(pair: (usize, usize)) {
    let mut i = 0;
    while i != pair.0 {
        i += 1;
        unsafe { at_most(i, pair.1) };
    }
}

#[rapx::verify]
pub fn changed_field(mut pair: (usize, usize)) {
    let mut i = 0;
    while i != pair.0 {
        i += 1;
        pair.0 = 0;
        unsafe { at_most(i, pair.0) };
    }
}
