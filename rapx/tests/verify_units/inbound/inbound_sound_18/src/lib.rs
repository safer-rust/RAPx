#![feature(register_tool, slice_range)]
#![register_tool(rapx)]
#![allow(dead_code)]

use std::slice;

/// SOUND: `slice::range` only returns a range inside `s`.
#[rapx::verify]
pub fn sound_subslice_of_range(s: &[u32], start: usize, end: usize) -> &[u32] {
    let r = slice::range(start..end, ..s.len());
    unsafe { s.get_unchecked(r) }
}

/// SOUND: the range is not empty.
#[rapx::verify]
pub fn sound_element_at_range_start(s: &[u32], start: usize, end: usize) -> u32 {
    let r = slice::range(start..end, ..s.len());
    if r.start == r.end {
        return 0;
    }
    unsafe { *s.get_unchecked(r.start) }
}
