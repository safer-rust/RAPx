#![feature(register_tool, slice_ptr_get)]
#![register_tool(rapx)]
#![allow(dead_code)]
#![deny(unsafe_op_in_unsafe_fn)]

use std::mem::MaybeUninit;
use std::ops::Range;

/// SOUND: the returned `&mut` point to different elements.
#[rapx::verify]
pub fn sound_two_elements(s: &mut [u32; 4]) -> (&mut u32, &mut u32) {
    let p = s.as_mut_ptr();
    unsafe { (&mut *p, &mut *p.add(1)) }
}

/// SOUND: the same, written into an array.
#[rapx::verify]
pub fn sound_two_elements_written(s: &mut [u32; 4]) -> [&mut u32; 2] {
    let p = s.as_mut_ptr();
    let mut arr: MaybeUninit<[&mut u32; 2]> = MaybeUninit::uninit();
    let out = arr.as_mut_ptr().cast::<&mut u32>();
    unsafe {
        out.write(&mut *p);
        out.add(1).write(&mut *p.add(1));
        arr.assume_init()
    }
}

/// SOUND: the second reference starts where the first one ends.
#[rapx::verify]
pub fn sound_adjacent(s: &mut [u32; 4]) -> (&mut [u32; 2], &mut u32) {
    let p = s.as_mut_ptr();
    unsafe { (&mut *p.cast::<[u32; 2]>(), &mut *p.add(2)) }
}

/// SOUND: shared references may overlap.
#[rapx::verify]
pub fn sound_shared_twice(s: &[u32; 4]) -> (&u32, &u32) {
    let p = s.as_ptr();
    unsafe { (&*p, &*p) }
}

/// SOUND: references to a zero-sized type cover no bytes.
#[rapx::verify]
pub fn sound_zero_sized(s: &mut [(); 4]) -> (&mut (), &mut ()) {
    let p = s.as_mut_ptr();
    unsafe { (&mut *p, &mut *p) }
}

/// SOUND: the indices differ.
#[rapx::verify]
#[rapx::requires(InBound(s, i))]
#[rapx::requires(InBound(s, j))]
pub unsafe fn sound_two_indices<T>(s: &mut [T], i: usize, j: usize) -> (&mut T, &mut T) {
    assert!(i != j);
    let p = s.as_mut_ptr();
    unsafe { (&mut *p.add(i), &mut *p.add(j)) }
}

/// SOUND: `NonOverlap(indices)` keeps the elements apart.
#[rapx::verify]
#[rapx::requires(InBound(s, indices))]
#[rapx::requires(NonOverlap(indices))]
pub unsafe fn sound_index_array<T>(s: &mut [T], indices: [usize; 2]) -> [&mut T; 2] {
    let p = s.as_mut_ptr();
    unsafe { [&mut *p.add(indices[0]), &mut *p.add(indices[1])] }
}

/// SOUND: `NonOverlap(ranges)` keeps the subslices apart.
#[rapx::verify]
#[rapx::requires(InBound(s, ranges))]
#[rapx::requires(NonOverlap(ranges))]
pub unsafe fn sound_range_array<T>(s: &mut [T], ranges: [Range<usize>; 2]) -> [&mut [T]; 2] {
    let p: *mut [T] = s;
    unsafe {
        let first = ranges.get_unchecked(0).clone();
        let second = ranges.get_unchecked(1).clone();
        [&mut *p.get_unchecked_mut(first), &mut *p.get_unchecked_mut(second)]
    }
}
