#![feature(register_tool, stmt_expr_attributes)]
#![register_tool(rapx)]

#[rapx::requires(ValidNum(_value <= _limit))]
unsafe fn at_most(_value: usize, _limit: usize) {}

// Each check precedes the write. When the write clears the bound, the
// first violation occurs on the next iteration.
#[inline(never)]
fn clear(x: &mut usize) {
    *x = 0;
}

#[rapx::verify]
pub fn via_ref(mut pair: (usize, usize)) {
    let mut i = 0;
    while i != pair.0 {
        i += 1;
        unsafe { at_most(i, pair.0) };
        clear(&mut pair.0);
    }
}

#[rapx::verify]
pub fn via_raw(mut pair: (usize, usize)) {
    let mut i = 0;
    let p = &raw mut pair.0;
    while i != pair.0 {
        i += 1;
        unsafe {
            at_most(i, pair.0);
            *p = 0;
        }
    }
}

#[rapx::verify]
pub fn via_other(mut pair: (usize, usize)) {
    let mut i = 0;
    while i != pair.0 {
        i += 1;
        unsafe { at_most(i, pair.0) };
        clear(&mut pair.1);
    }
}

#[rapx::verify]
pub fn via_direct(mut pair: (usize, usize)) {
    let mut i = 0;
    while i != pair.0 {
        i += 1;
        unsafe { at_most(i, pair.0) };
        pair.0 = 0;
    }
}

#[rapx::verify]
pub fn sibling_store(mut pair: (usize, usize)) {
    let mut i = 0;
    let slot = &mut pair.1;
    while i != pair.0 {
        i += 1;
        unsafe { at_most(i, pair.0) };
        *slot = 0;
    }
}

#[rapx::verify]
pub fn same_store(mut pair: (usize, usize)) {
    let mut i = 0;
    while i != pair.0 {
        i += 1;
        unsafe { at_most(i, pair.0) };
        let slot = &mut pair.0;
        *slot = 0;
    }
}

#[inline(never)]
fn clear_first(pair: &mut (usize, usize)) {
    pair.0 = 0;
}

#[rapx::verify]
pub fn entire(mut pair: (usize, usize)) {
    let mut i = 0;
    while i != pair.0 {
        i += 1;
        unsafe { at_most(i, pair.0) };
        clear_first(&mut pair);
    }
}

#[rapx::verify]
pub fn choose(mut pair: (usize, usize), other: bool) {
    let mut i = 0;
    while i != pair.0 {
        i += 1;
        unsafe { at_most(i, pair.0) };
        let p = if other { &mut pair.1 } else { &mut pair.0 };
        clear(p);
    }
}

#[rapx::verify]
pub fn nested_other(mut pair: (usize, (usize, usize))) {
    let mut i = 0;
    while i != pair.1.0 {
        i += 1;
        unsafe { at_most(i, pair.1.0) };
        clear(&mut pair.1.1);
    }
}

#[rapx::verify]
pub fn nested_parent(mut pair: (usize, (usize, usize))) {
    let mut i = 0;
    while i != pair.1.0 {
        i += 1;
        unsafe { at_most(i, pair.1.0) };
        clear_first(&mut pair.1);
    }
}
