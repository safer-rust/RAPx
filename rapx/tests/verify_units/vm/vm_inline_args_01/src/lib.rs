#![feature(register_tool)]
#![register_tool(rapx)]
#![allow(dead_code)]

use std::ops::Range;

#[rapx::requires(ValidNum(v != 0), kind = "precond")]
unsafe fn need_nonzero(v: usize) {}

// The data pointer of a slice pointer, through copies. Its MIR has
// `_2 = copy _1` and `_4 = copy _2`, and both callers below pass their `_4`,
// while their own `_1` is a `Range` with fields.
#[inline(always)]
fn data<T>(p: *const [T]) -> *const T {
    let q = p;
    q as *const T
}

// `p` is `s.as_ptr()`, so the argument is `r.start`, which may be zero.
#[rapx::verify]
pub fn start_nonzero(r: Range<usize>, s: &[u8]) {
    let p = data(s);
    unsafe { need_nonzero(r.start + (p as usize - s.as_ptr() as usize)) };
}

// The argument is one.
#[rapx::verify]
pub fn one_nonzero(r: Range<usize>, s: &[u8]) {
    let p = data(s);
    unsafe { need_nonzero(1 + (p as usize - s.as_ptr() as usize)) };
}

#[inline(never)]
fn generic_size<T>() -> usize {
    std::mem::size_of::<T>()
}

#[rapx::requires(ValidNum(actual == expected))]
unsafe fn equal_size(actual: usize, expected: usize) {}

#[rapx::verify]
pub fn composite_layouts<T>() {
    let two = generic_size::<[T; 2]>();
    let three = generic_size::<[T; 3]>();
    unsafe {
        equal_size(two, std::mem::size_of::<[T; 2]>());
        equal_size(three, std::mem::size_of::<[T; 3]>());
    }
}

#[rapx::verify]
pub fn distinct_composite_layouts<T>() {
    if std::mem::size_of::<T>() != 0 {
        let two = generic_size::<[T; 2]>();
        let three = generic_size::<[T; 3]>();
        unsafe { equal_size(two, three) };
    }
}
