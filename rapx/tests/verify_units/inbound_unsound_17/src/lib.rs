#![feature(register_tool)]
#![register_tool(rapx)]
#![feature(slice_ptr_get)]

// Regression for https://github.com/safer-rust/RAPx/issues/ISSUE

use std::mem::MaybeUninit;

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
