#![feature(register_tool)]
#![register_tool(rapx)]
#![allow(dead_code)]

use std::ops::{Range, RangeTo};
use std::slice::from_raw_parts_mut;

#[rapx::requires(NonOverlap(indices))]
unsafe fn disjoint<I, const N: usize>(indices: [I; N]) {
    let _ = indices;
}

/// UNSOUND: nothing says that the indices do not overlap.
#[rapx::verify]
pub fn unsound_forward_indices(indices: [usize; 3]) {
    unsafe { disjoint(indices) }
}

/// UNSOUND: `NonOverlap(indices)` says nothing about `other`.
#[rapx::verify]
#[rapx::requires(NonOverlap(indices))]
pub unsafe fn unsound_forward_another(indices: [usize; 2], other: usize) {
    unsafe { disjoint([indices[0], other]) }
}

#[rapx::verify]
#[rapx::requires(NonOverlap(indices))]
pub unsafe fn unsound_duplicate_symbolic_index<const N: usize>(mut indices: [usize; N]) {
    if N >= 2 {
        indices[1] = indices[0];
        unsafe { disjoint(indices) };
    }
}

/// UNSOUND: `..a` and `..b` both start at 0.
#[rapx::verify]
pub fn unsound_ranges_from_zero(a: usize, b: usize) {
    unsafe { disjoint([RangeTo { end: a }, RangeTo { end: b }]) }
}

/// UNSOUND: `InBound(s, ranges)` alone allows the two live slices to overlap.
#[rapx::verify]
#[rapx::requires(InBound(s, ranges))]
pub unsafe fn unsound_live_slices(s: &mut [u32], ranges: [Range<usize>; 2]) -> usize {
    let p = s.as_mut_ptr();
    unsafe {
        let a = from_raw_parts_mut(p.add(ranges[0].start), ranges[0].end - ranges[0].start);
        let b = from_raw_parts_mut(p.add(ranges[1].start), ranges[1].end - ranges[1].start);
        a.len() + b.len()
    }
}
