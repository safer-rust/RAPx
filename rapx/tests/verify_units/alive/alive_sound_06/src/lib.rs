#![feature(register_tool)]
#![register_tool(rapx)]

use std::mem::MaybeUninit;

// Both returned references point into `s`.
#[rapx::verify]
pub fn sound_refs_in_array(s: &mut [u32; 4]) -> [&mut u32; 2] {
    let p: *mut u32 = s.as_mut_ptr();
    unsafe { [&mut *p, &mut *p.add(1)] }
}

// The same with the references written one by one, the way
// `get_disjoint_unchecked_mut` builds its result.
#[rapx::verify]
pub fn sound_written_refs(s: &mut [u32; 4]) -> [&mut u32; 2] {
    let p: *mut u32 = s.as_mut_ptr();
    let mut arr: MaybeUninit<[&mut u32; 2]> = MaybeUninit::uninit();
    let q = arr.as_mut_ptr().cast::<&mut u32>();
    unsafe {
        q.write(&mut *p);
        q.add(1).write(&mut *p.add(1));
        arr.assume_init()
    }
}

// Both returned slices are halves of `s`.
#[rapx::verify]
pub fn sound_slices_in_array(s: &mut [u32; 4]) -> [&mut [u32]; 2] {
    let p: *mut u32 = s.as_mut_ptr();
    unsafe {
        [
            std::slice::from_raw_parts_mut(p, 2),
            std::slice::from_raw_parts_mut(p.add(2), 2),
        ]
    }
}
