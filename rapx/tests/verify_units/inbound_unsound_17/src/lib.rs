#![feature(register_tool)]
#![register_tool(rapx)]
#![feature(slice_ptr_get)]

// Regression for https://github.com/safer-rust/RAPx/issues/ISSUE

use std::mem::MaybeUninit;
use std::ops::Range;

// `i + 1` can be `s.len()`. `get_unchecked_mut` on a raw slice pointer needs
// an in-bounds index.
#[rapx::verify]
#[rapx::requires(InBound(s, i))]
pub unsafe fn unsound_raw_slice_next(s: &mut [u32], i: usize) -> &mut u32 {
    let p: *mut [u32] = s;
    unsafe { &mut *p.get_unchecked_mut(i + 1) }
}

// The same through `*const [T]`.
#[rapx::verify]
#[rapx::requires(InBound(s, i))]
pub unsafe fn unsound_const_raw_slice_next(s: &[u32], i: usize) -> &u32 {
    let p: *const [u32] = s;
    unsafe { &*p.get_unchecked(i + 1) }
}

// `get_disjoint_unchecked_mut` with each index moved one place right.
#[rapx::verify]
#[rapx::requires(InBound(s, indices))]
#[rapx::requires(NonOverlap(indices))]
pub unsafe fn unsound_disjoint_next(s: &mut [u32], indices: [usize; 2]) -> [&mut u32; 2] {
    let slice: *mut [u32] = s;
    let mut arr: MaybeUninit<[&mut u32; 2]> = MaybeUninit::uninit();
    let arr_ptr = arr.as_mut_ptr();
    unsafe {
        for i in 0..2 {
            let idx = indices.get_unchecked(i).clone();
            arr_ptr
                .cast::<&mut u32>()
                .add(i)
                .write(&mut *slice.get_unchecked_mut(idx + 1));
        }
        arr.assume_init()
    }
}

// In-bounds ranges can all be empty, so `s` can be empty.
#[rapx::verify]
#[rapx::requires(InBound(s, ranges))]
pub unsafe fn unsound_first_with_empty_ranges(s: &[u32], ranges: [Range<usize>; 2]) -> &u32 {
    let _ = ranges;
    unsafe { s.get_unchecked(0) }
}

// The range can end one past the end of `s`. The call is UB even if the
// returned pointer is not used.
#[rapx::verify]
#[rapx::requires(InBound(s, r))]
pub unsafe fn unsound_raw_slice_range_longer(s: &mut [u32], r: Range<usize>) -> *mut [u32] {
    let p: *mut [u32] = s;
    unsafe { p.get_unchecked_mut(r.start..r.end + 1) }
}

// Starts two past an inclusive end, so it starts after it ends.
#[rapx::verify]
#[rapx::requires(InBound(s, i))]
pub unsafe fn unsound_inclusive_start_past_end(s: &[u32], i: usize) -> &[u32] {
    unsafe { s.get_unchecked(i + 2..=i) }
}
