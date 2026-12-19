#![feature(register_tool)]
#![register_tool(rapx)]
#![allow(dead_code)]
#![deny(unsafe_op_in_unsafe_fn)]

use std::ops::Range;

/// SOUND: the subslice is not empty.
#[rapx::verify]
#[rapx::requires(InBound(s, ranges))]
pub unsafe fn sound_first_of_subslice<T: Copy>(s: &mut [T], ranges: [Range<usize>; 2]) -> T {
    unsafe {
        let range = ranges.get_unchecked(0).clone();
        assert!(range.start < range.end);
        let sub = s.get_unchecked_mut(range);
        *sub.get_unchecked(0)
    }
}

/// SOUND: the length of the subslice is checked itself.
#[rapx::verify]
#[rapx::requires(InBound(s, ranges))]
pub unsafe fn sound_checked_subslice<T: Copy>(s: &mut [T], ranges: [Range<usize>; 2]) -> T {
    unsafe {
        let range = ranges.get_unchecked(0).clone();
        let sub = s.get_unchecked_mut(range);
        assert!(!sub.is_empty());
        *sub.get_unchecked(0)
    }
}
