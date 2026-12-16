#![feature(register_tool)]
#![register_tool(rapx)]
#![allow(dead_code)]

use std::ops::{Range, RangeInclusive};
use std::slice::from_raw_parts_mut;

#[rapx::requires(NonOverlap(indices))]
unsafe fn disjoint<I, const N: usize>(indices: [I; N]) {
    let _ = indices;
}

/// SOUND: `NonOverlap(indices)` holds on entry, so it holds at the call.
#[rapx::verify]
#[rapx::requires(NonOverlap(indices))]
pub unsafe fn sound_forward_indices(indices: [usize; 3]) {
    unsafe { disjoint(indices) }
}

/// SOUND: the same for ranges.
#[rapx::verify]
#[rapx::requires(NonOverlap(indices))]
pub unsafe fn sound_forward_ranges(indices: [Range<usize>; 3]) {
    unsafe { disjoint(indices) }
}

/// SOUND: the same for ranges that include their end.
#[rapx::verify]
#[rapx::requires(NonOverlap(indices))]
pub unsafe fn sound_forward_inclusive_ranges(indices: [RangeInclusive<usize>; 2]) {
    unsafe { disjoint(indices) }
}

/// SOUND: two of the three indices still do not overlap.
#[rapx::verify]
#[rapx::requires(NonOverlap(indices))]
pub unsafe fn sound_forward_some(indices: [usize; 3]) {
    unsafe { disjoint([indices[2], indices[0]]) }
}

/// SOUND: `NonOverlap(ranges)` keeps the two live slices apart.
#[rapx::verify]
#[rapx::requires(InBound(s, ranges))]
#[rapx::requires(NonOverlap(ranges))]
pub unsafe fn sound_live_slices(s: &mut [u32], ranges: [Range<usize>; 2]) -> usize {
    let p = s.as_mut_ptr();
    unsafe {
        let a = from_raw_parts_mut(p.add(ranges[0].start), ranges[0].end - ranges[0].start);
        let b = from_raw_parts_mut(p.add(ranges[1].start), ranges[1].end - ranges[1].start);
        a.len() + b.len()
    }
}
