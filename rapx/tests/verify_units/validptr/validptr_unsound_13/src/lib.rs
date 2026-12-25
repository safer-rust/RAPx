#![feature(register_tool)]
#![register_tool(rapx)]
#![feature(core_intrinsics)]
#![allow(internal_features)]

use std::ptr;

// UNSOUND: `y` starts one element in, so the swap goes one element past the
// end of `y`.
#[rapx::verify]
pub fn unsound_swap_y_past_end(x: &mut [u8], y: &mut [u8]) {
    if x.is_empty() || x.len() != y.len() {
        return;
    }
    unsafe { ptr::swap_nonoverlapping(x.as_mut_ptr(), y.as_mut_ptr().add(1), x.len()) }
}

// UNSOUND: `dst` starts one element in, so the copy writes one element past
// the end of `dst`.
#[rapx::verify]
pub fn unsound_copy_dst_past_end(src: &[u8], dst: &mut [u8]) {
    if src.is_empty() || src.len() != dst.len() {
        return;
    }
    unsafe { std::intrinsics::copy(src.as_ptr(), dst.as_mut_ptr().add(1), src.len()) }
}

// SOUND: both slices have `x.len()` elements.
#[rapx::verify]
pub fn sound_swap_same_len(x: &mut [u8], y: &mut [u8]) {
    if x.len() != y.len() {
        return;
    }
    unsafe { ptr::swap_nonoverlapping(x.as_mut_ptr(), y.as_mut_ptr(), x.len()) }
}
