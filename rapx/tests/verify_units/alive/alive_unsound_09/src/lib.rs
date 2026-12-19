#![feature(register_tool)]
#![register_tool(rapx)]

use std::mem::MaybeUninit;

// Both returned references point to `local`, which dies when the function
// returns.
#[rapx::verify]
pub fn unsound_refs_to_local_in_array(s: &mut [u32; 4]) -> [&mut u32; 2] {
    let mut local = *s;
    let p: *mut u32 = local.as_mut_ptr();
    unsafe { [&mut *p, &mut *p.add(1)] }
}

// The same with the references written one by one, the way
// `get_disjoint_unchecked_mut` builds its result.
#[rapx::verify]
pub fn unsound_written_refs_to_local(s: &mut [u32; 4]) -> [&mut u32; 2] {
    let mut local = *s;
    let p: *mut u32 = local.as_mut_ptr();
    let mut arr: MaybeUninit<[&mut u32; 2]> = MaybeUninit::uninit();
    let q = arr.as_mut_ptr().cast::<&mut u32>();
    unsafe {
        q.write(&mut *p);
        q.add(1).write(&mut *p.add(1));
        arr.assume_init()
    }
}

// Both returned slices are halves of `local`.
#[rapx::verify]
pub fn unsound_slices_of_local_in_array(s: &mut [u32; 4]) -> [&mut [u32]; 2] {
    let mut local = *s;
    let p: *mut u32 = local.as_mut_ptr();
    unsafe {
        [
            std::slice::from_raw_parts_mut(p, 2),
            std::slice::from_raw_parts_mut(p.add(2), 2),
        ]
    }
}
