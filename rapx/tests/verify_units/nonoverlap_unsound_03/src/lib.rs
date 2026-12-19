#![feature(register_tool)]
#![register_tool(rapx)]
#![allow(dead_code)]
#![deny(unsafe_op_in_unsafe_fn)]

use std::mem::MaybeUninit;

/// UNSOUND: both `&mut` point to the first element.
#[rapx::verify]
pub fn unsound_first_twice(s: &mut [u32; 4]) -> (&mut u32, &mut u32) {
    let p = s.as_mut_ptr();
    unsafe { (&mut *p, &mut *p) }
}

/// UNSOUND: the same in an array.
#[rapx::verify]
pub fn unsound_first_twice_in_array(s: &mut [u32; 4]) -> [&mut u32; 2] {
    let p = s.as_mut_ptr();
    unsafe { [&mut *p, &mut *p] }
}

/// UNSOUND: the references are written into the array, as in
/// `<[T]>::get_disjoint_unchecked_mut`.
#[rapx::verify]
pub fn unsound_first_twice_written(s: &mut [u32; 4]) -> [&mut u32; 2] {
    let p = s.as_mut_ptr();
    let mut arr: MaybeUninit<[&mut u32; 2]> = MaybeUninit::uninit();
    let out = arr.as_mut_ptr().cast::<&mut u32>();
    unsafe {
        out.write(&mut *p);
        out.add(1).write(&mut *p);
        arr.assume_init()
    }
}

/// UNSOUND: the array covers the second element too.
#[rapx::verify]
pub fn unsound_partial_overlap(s: &mut [u32; 4]) -> (&mut [u32; 2], &mut u32) {
    let p = s.as_mut_ptr();
    unsafe { (&mut *p.cast::<[u32; 2]>(), &mut *p.add(1)) }
}

/// UNSOUND: `i` and `j` may be equal.
#[rapx::verify]
#[rapx::requires(InBound(s, i))]
#[rapx::requires(InBound(s, j))]
pub unsafe fn unsound_two_indices<T>(s: &mut [T], i: usize, j: usize) -> (&mut T, &mut T) {
    let p = s.as_mut_ptr();
    unsafe { (&mut *p.add(i), &mut *p.add(j)) }
}

/// UNSOUND: `InBound(s, indices)` alone allows equal indices.
#[rapx::verify]
#[rapx::requires(InBound(s, indices))]
pub unsafe fn unsound_index_array<T>(s: &mut [T], indices: [usize; 2]) -> [&mut T; 2] {
    let p = s.as_mut_ptr();
    unsafe { [&mut *p.add(indices[0]), &mut *p.add(indices[1])] }
}
