#![feature(register_tool)]
#![register_tool(rapx)]
#![feature(slice_ptr_get, new_range_api)]

use std::mem::MaybeUninit;
use std::ops::Range;

// An in-bounds index through a raw slice pointer.
#[rapx::verify]
#[rapx::requires(InBound(s, i))]
pub unsafe fn sound_raw_slice_at(s: &mut [u32], i: usize) -> &mut u32 {
    let p: *mut [u32] = s;
    unsafe { &mut *p.get_unchecked_mut(i) }
}

// Each element of an in-bounds index array is in bounds, however it is read.
#[rapx::verify]
#[rapx::requires(InBound(s, a))]
pub unsafe fn sound_index_array_elements(s: &[u32], a: [usize; 2]) -> u32 {
    let first = a[0];
    let second = unsafe { *a.get_unchecked(1) };
    unsafe {
        s.get_unchecked(first)
            .wrapping_add(*s.get_unchecked(second))
    }
}

// A range element read by `clone`, whose body runs inlined.
#[rapx::verify]
#[rapx::requires(InBound(s, a))]
pub unsafe fn sound_range_array_clone(s: &[u32], a: [Range<usize>; 2]) -> &[u32] {
    unsafe { s.get_unchecked(a[1].clone()) }
}

// The body of `get_disjoint_unchecked_mut` with an index array.
#[rapx::verify]
#[rapx::requires(InBound(s, indices))]
#[rapx::requires(NonOverlap(indices))]
pub unsafe fn sound_disjoint_indices(s: &mut [u32], indices: [usize; 2]) -> [&mut u32; 2] {
    let slice: *mut [u32] = s;
    let mut arr: MaybeUninit<[&mut u32; 2]> = MaybeUninit::uninit();
    let arr_ptr = arr.as_mut_ptr();
    unsafe {
        for i in 0..2 {
            let idx = indices.get_unchecked(i).clone();
            arr_ptr
                .cast::<&mut u32>()
                .add(i)
                .write(&mut *slice.get_unchecked_mut(idx));
        }
        arr.assume_init()
    }
}

// An in-bounds range, which can be empty in an empty slice. The raw slice
// pointer only has to be dereferenceable for its own length.
#[rapx::verify]
#[rapx::requires(InBound(s, r))]
pub unsafe fn sound_raw_slice_range(s: &mut [u32], r: Range<usize>) -> &mut [u32] {
    let p: *mut [u32] = s;
    unsafe { &mut *p.get_unchecked_mut(r) }
}

// The same with a range array.
#[rapx::verify]
#[rapx::requires(InBound(s, indices))]
#[rapx::requires(NonOverlap(indices))]
pub unsafe fn sound_disjoint_ranges(s: &mut [u32], indices: [Range<usize>; 2]) -> [&mut [u32]; 2] {
    let slice: *mut [u32] = s;
    let mut arr: MaybeUninit<[&mut [u32]; 2]> = MaybeUninit::uninit();
    let arr_ptr = arr.as_mut_ptr();
    unsafe {
        for i in 0..2 {
            let idx = indices.get_unchecked(i).clone();
            arr_ptr
                .cast::<&mut [u32]>()
                .add(i)
                .write(&mut *slice.get_unchecked_mut(idx));
        }
        arr.assume_init()
    }
}

// Inclusive range elements: `start` may be `end + 1` (an empty range).
#[rapx::verify]
#[rapx::requires(InBound(s, a))]
pub unsafe fn sound_inclusive_range_array(
    s: &mut [u32],
    a: [std::ops::RangeInclusive<usize>; 2],
) -> &mut [u32] {
    let p: *mut [u32] = s;
    unsafe { &mut *p.get_unchecked_mut(a[1].clone()) }
}

// The `Copy` ranges of `core::range` have the same fields. `clone` gives the
// index its own local, as in `get_disjoint_unchecked_mut`.
#[rapx::verify]
#[rapx::requires(InBound(s, a))]
pub unsafe fn sound_copy_range_array(
    s: &mut [u32],
    a: [core::range::Range<usize>; 2],
) -> &mut [u32] {
    let p: *mut [u32] = s;
    unsafe { &mut *p.get_unchecked_mut(a[1].clone()) }
}

#[rapx::verify]
#[rapx::requires(InBound(s, a))]
pub unsafe fn sound_copy_inclusive_range_array(
    s: &mut [u32],
    a: [core::range::RangeInclusive<usize>; 2],
) -> &mut [u32] {
    let p: *mut [u32] = s;
    unsafe { &mut *p.get_unchecked_mut(a[1].clone()) }
}

#[rapx::verify]
#[rapx::requires(InBound(s, i))]
pub unsafe fn sound_inclusive_prefix(s: &[u32], i: usize) -> &[u32] {
    unsafe { s.get_unchecked(..=i) }
}

#[rapx::verify]
#[rapx::requires(InBound(s, r))]
pub unsafe fn sound_suffix_at_end(s: &[u32], r: Range<usize>) -> &[u32] {
    unsafe { s.get_unchecked(r.end..) }
}

#[rapx::verify]
pub fn sound_full_range(s: &[u32]) -> &[u32] {
    unsafe { s.get_unchecked(..) }
}

#[rapx::verify]
#[rapx::requires(InBound(s, r))]
pub unsafe fn sound_prefix_from_suffix(s: &[u32], r: std::ops::RangeFrom<usize>) -> &[u32] {
    unsafe { s.get_unchecked(..r.start) }
}
