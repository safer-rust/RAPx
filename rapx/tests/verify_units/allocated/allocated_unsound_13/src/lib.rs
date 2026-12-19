#![feature(register_tool)]
#![register_tool(rapx)]
#![allow(dead_code)]

use std::slice::from_raw_parts;

// UNSOUND: views `s` as `[u32; 2]` chunks with one chunk too many, so the last
// chunk is past the end of `s`.
#[rapx::verify]
#[rapx::requires(ValidNum(len(s) % 2 == 0))]
#[rapx::requires(ValidNum(len(s) <= 100))]
pub unsafe fn unsound_chunks_one_too_many(s: &[u32]) -> &[[u32; 2]] {
    unsafe { from_raw_parts(s.as_ptr().cast(), s.len() / 2 + 1) }
}

// UNSOUND: the chunk view starts one element late, so the last chunk ends one
// element past `s`.
#[rapx::verify]
#[rapx::requires(ValidNum(len(s) % 2 == 0))]
pub unsafe fn unsound_chunks_start_late(s: &[u32]) -> &[[u32; 2]] {
    unsafe { from_raw_parts(s.as_ptr().wrapping_add(1).cast(), s.len() / 2) }
}
