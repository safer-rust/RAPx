#![feature(register_tool, slice_range)]
#![register_tool(rapx)]
#![allow(dead_code)]

use std::slice;

/// UNSOUND: `r.end` can be equal to `s.len()`.
#[rapx::verify]
pub fn unsound_element_at_range_end(s: &[u32], start: usize, end: usize) -> u32 {
    let r = slice::range(start..end, ..s.len());
    unsafe { *s.get_unchecked(r.end) }
}
