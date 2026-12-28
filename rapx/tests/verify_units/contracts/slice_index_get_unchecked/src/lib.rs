#![feature(register_tool, slice_index_methods, sliceindex_wrappers)]
#![register_tool(rapx)]

use core::index::{Clamp, Last};
use std::ops::{Range, RangeFrom, RangeFull, RangeInclusive, RangeTo, RangeToInclusive};
use std::slice::SliceIndex;

#[rapx::verify]
#[rapx::requires(InBound(s, i))]
#[rapx::ensures(SliceOffset(return, s, i))]
pub unsafe fn element(s: &[u32], i: usize) -> *const u32 {
    unsafe { <usize as SliceIndex<[u32]>>::get_unchecked(i, s) }
}

#[rapx::verify]
#[rapx::requires(InBound(s, r))]
#[rapx::ensures(SliceOffset(return, s, r))]
pub unsafe fn range_mut(s: &mut [u32], r: Range<usize>) -> *mut [u32] {
    unsafe { <Range<usize> as SliceIndex<[u32]>>::get_unchecked_mut(r, s) }
}

#[rapx::verify]
#[rapx::requires(InBound(s, r))]
#[rapx::ensures(SliceOffset(return, s, r))]
pub unsafe fn suffix(s: &[u32], r: RangeFrom<usize>) -> *const [u32] {
    unsafe { SliceIndex::get_unchecked(r, s as *const [u32]) }
}

#[rapx::verify]
#[rapx::requires(InBound(s, r))]
#[rapx::ensures(SliceOffset(return, s, r))]
pub unsafe fn inclusive_prefix(s: &[u32], r: RangeToInclusive<usize>) -> *const [u32] {
    unsafe { SliceIndex::get_unchecked(r, s as *const [u32]) }
}

#[rapx::verify]
#[rapx::requires(InBound(s, r))]
#[rapx::ensures(SliceOffset(return, s, r))]
pub unsafe fn inclusive(s: &[u32], r: RangeInclusive<usize>) -> *const [u32] {
    unsafe { SliceIndex::get_unchecked(r, s as *const [u32]) }
}

#[rapx::verify]
#[rapx::requires(InBound(s, r))]
#[rapx::ensures(SliceOffset(return, s, r))]
pub unsafe fn zst_range(s: &[()], r: Range<usize>) -> *const [()] {
    unsafe { SliceIndex::get_unchecked(r, s as *const [()]) }
}

// The call is valid, but its result describes only an empty selection.
#[rapx::verify]
#[rapx::requires(InBound(s, r))]
#[rapx::ensures(SliceOffset(return, s, r))]
pub unsafe fn wrong_length(s: &[u32], r: Range<usize>) -> *const [u32] {
    let p = unsafe { SliceIndex::get_unchecked(r, s as *const [u32]) };
    std::ptr::slice_from_raw_parts(p.cast::<u32>(), 0)
}

#[rapx::verify]
pub fn past_end(s: &[u32]) -> *const u32 {
    unsafe { <usize as SliceIndex<[u32]>>::get_unchecked(s.len(), s) }
}

#[rapx::verify]
#[rapx::requires(InBound(s, r))]
#[rapx::ensures(SliceOffset(return, s, r))]
pub unsafe fn prefix_mut(s: &mut [u32], r: RangeTo<usize>) -> *mut [u32] {
    unsafe { SliceIndex::get_unchecked_mut(r, s as *mut [u32]) }
}

#[rapx::verify]
#[rapx::ensures(SliceOffset(return, s, r))]
pub fn full(s: &[u32], r: RangeFull) -> *const [u32] {
    unsafe { SliceIndex::get_unchecked(r, s as *const [u32]) }
}

// Preserve the length but discard the offset of the selected range.
#[rapx::verify]
#[rapx::requires(InBound(s, r))]
#[rapx::ensures(SliceOffset(return, s, r))]
pub unsafe fn wrong_start(s: &[u32], r: Range<usize>) -> *const [u32] {
    let p = unsafe { SliceIndex::get_unchecked(r, s as *const [u32]) };
    std::ptr::slice_from_raw_parts(s.as_ptr(), p.len())
}

type Bounds = (std::ops::Bound<usize>, std::ops::Bound<usize>);

#[rapx::verify]
#[rapx::requires(InBound(s, r))]
#[rapx::ensures(SliceOffset(return, s, r))]
pub unsafe fn bounds(s: &[u32], r: Bounds) -> *const [u32] {
    unsafe { SliceIndex::get_unchecked(r, s as *const [u32]) }
}

#[rapx::verify]
#[rapx::requires(InBound(s, r))]
#[rapx::ensures(SliceOffset(return, s, r))]
pub unsafe fn copy_prefix(s: &[u32], r: std::range::RangeToInclusive<usize>) -> *const [u32] {
    unsafe { SliceIndex::get_unchecked(r, s as *const [u32]) }
}

#[rapx::verify]
#[rapx::requires(InBound(s, r))]
#[rapx::ensures(SliceOffset(return, s, r))]
pub unsafe fn wrong_bounds_length(s: &[u32], r: Bounds) -> *const [u32] {
    let p = unsafe { SliceIndex::get_unchecked(r, s as *const [u32]) };
    std::ptr::slice_from_raw_parts(p.cast::<u32>(), 0)
}

// A MIR index projection must scale by the actual element size.
#[rapx::verify]
#[rapx::requires(InBound(s, i))]
#[rapx::ensures(SliceOffset(return, s, i))]
pub fn projected<T>(s: &[T], i: usize) -> *const T {
    &raw const s[i]
}

// `Clamp` moves the index to the last element if it is past the end.
#[rapx::verify]
#[rapx::requires(InBound(s, i))]
#[rapx::ensures(SliceOffset(return, s, i))]
pub unsafe fn clamp_element(s: &[u32], i: Clamp<usize>) -> *const u32 {
    unsafe { SliceIndex::get_unchecked(i, s as *const [u32]) }
}

// Both ends are clamped. An exclusive end may equal the length.
#[rapx::verify]
#[rapx::requires(InBound(s, r))]
#[rapx::ensures(SliceOffset(return, s, r))]
pub unsafe fn clamp_range(s: &[u32], r: Clamp<Range<usize>>) -> *const [u32] {
    unsafe { SliceIndex::get_unchecked(r, s as *const [u32]) }
}

// An inclusive end stays below the length.
#[rapx::verify]
#[rapx::requires(InBound(s, r))]
#[rapx::ensures(SliceOffset(return, s, r))]
pub unsafe fn clamp_inclusive(s: &[u32], r: Clamp<RangeInclusive<usize>>) -> *const [u32] {
    unsafe { SliceIndex::get_unchecked(r, s as *const [u32]) }
}

#[rapx::verify]
pub fn last(s: &[u32]) -> Option<&u32> {
    if s.is_empty() {
        None
    } else {
        Some(unsafe { s.get_unchecked(Last) })
    }
}

// An empty slice has no last element.
#[rapx::verify]
pub fn last_of_empty(s: &[u32]) -> &u32 {
    unsafe { s.get_unchecked(Last) }
}

// Clamping cannot repair an inclusive range on an empty slice.
#[rapx::verify]
pub fn clamp_empty(s: &[u32]) -> &[u32] {
    unsafe { s.get_unchecked(Clamp(..=5)) }
}

// `Clamp(5..2)` still starts after its end.
#[rapx::verify]
pub fn clamp_reversed(s: &[u32; 8]) -> &[u32] {
    unsafe { s.get_unchecked(Clamp(5..2)) }
}

// The result has the clamped range, not the original one.
#[rapx::verify]
#[rapx::requires(InBound(s, r))]
#[rapx::ensures(SliceOffset(return, s, r))]
pub unsafe fn wrong_clamp(s: &[u32], r: Clamp<RangeTo<usize>>) -> *const [u32] {
    std::ptr::slice_from_raw_parts(s.as_ptr(), r.0.end)
}
