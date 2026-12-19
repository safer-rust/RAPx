#![feature(register_tool)]
#![register_tool(rapx)]

use std::slice::from_raw_parts;

// UNSOUND: the second half is one element past the end of `s`. The division
// by the constant `d` is checked by `assert(!(d == 0))`, which must not hide
// the path behind it.
#[rapx::verify]
pub fn unsound_halves_after_constant_division(s: &[u8]) -> (&[u8], &[u8]) {
    let d = 2;
    let mid = s.len() / d;
    let p = s.as_ptr();
    unsafe { (from_raw_parts(p, mid), from_raw_parts(p.add(mid), s.len() - mid + 1)) }
}

// UNSOUND: same, after a remainder by a constant.
#[rapx::verify]
pub fn unsound_remainder_by_constant(s: &[u8]) -> &[u8] {
    let d = 3;
    let r = s.len() % d;
    unsafe { from_raw_parts(s.as_ptr(), s.len() + r + 1) }
}

// UNSOUND: same, with an inline const divisor (as in `align_to_offsets`).
#[rapx::verify]
pub fn unsound_inline_const_divisor(s: &[u8]) -> &[u8] {
    let half: usize = const { 2 };
    let n = s.len() / half;
    unsafe { from_raw_parts(s.as_ptr().add(n), s.len() - n + 1) }
}

// UNSOUND: the early return does not divide; the path that does must still
// be checked.
#[rapx::verify]
pub fn unsound_early_return_before_division(s: &[u8]) -> &[u8] {
    if s.is_empty() {
        return s;
    }
    let d = 2;
    let mid = s.len() / d;
    unsafe { from_raw_parts(s.as_ptr().add(mid), s.len() - mid + 1) }
}
