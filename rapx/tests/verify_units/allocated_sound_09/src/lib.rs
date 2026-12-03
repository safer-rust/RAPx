#![feature(register_tool)]
#![register_tool(rapx)]
#![allow(dead_code)]

use std::slice::from_raw_parts;

// SOUND: `s.len()` is even, so `s.len() / 2` chunks of `[u32; 2]` cover exactly `s`.
#[rapx::verify]
#[rapx::requires(ValidNum(len(s) % 2 == 0))]
pub unsafe fn sound_chunks_exact(s: &[u32]) -> &[[u32; 2]] {
    unsafe { from_raw_parts(s.as_ptr().cast(), s.len() / 2) }
}
