#![feature(register_tool)]
#![register_tool(rapx)]

use std::slice::from_raw_parts;

// SOUND: splits `s` in half after a division by a constant, like
// `s.split_at(s.len() / 2)`.
#[rapx::verify]
pub fn sound_halves_after_constant_division(s: &[u8]) -> (&[u8], &[u8]) {
    let d = 2;
    let mid = s.len() / d;
    let p = s.as_ptr();
    unsafe { (from_raw_parts(p, mid), from_raw_parts(p.add(mid), s.len() - mid)) }
}

// SOUND: the second half after an inline const divisor.
#[rapx::verify]
pub fn sound_inline_const_divisor(s: &[u8]) -> &[u8] {
    let half: usize = const { 2 };
    let n = s.len() / half;
    unsafe { from_raw_parts(s.as_ptr().add(n), s.len() - n) }
}
