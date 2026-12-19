#![feature(register_tool)]
#![register_tool(rapx)]
#![allow(dead_code)]
#![deny(unsafe_op_in_unsafe_fn)]

use std::ops::Range;

/// UNSOUND: `s` is not empty, but the range may be, so the subslice may have
/// no first element.
#[rapx::verify]
#[rapx::requires(InBound(s, ranges))]
pub unsafe fn unsound_first_of_subslice<T: Copy>(s: &mut [T], ranges: [Range<usize>; 2]) -> T {
    assert!(!s.is_empty());
    unsafe {
        let range = ranges.get_unchecked(0).clone();
        let sub = s.get_unchecked_mut(range);
        *sub.get_unchecked(0)
    }
}
