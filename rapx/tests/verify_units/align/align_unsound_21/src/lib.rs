#![feature(register_tool)]
#![register_tool(rapx)]
#![feature(core_intrinsics)]
#![allow(internal_features)]

use std::ptr;

// UNSOUND: `y` points one byte into the `u16` buffer, so it is not aligned.
#[rapx::verify]
pub fn unsound_swap_y_unaligned(x: &mut [u16], y: &mut [u16]) {
    if x.is_empty() || x.len() != y.len() {
        return;
    }
    unsafe { ptr::swap_nonoverlapping(x.as_mut_ptr(), y.as_mut_ptr().byte_add(1), x.len() - 1) }
}

// UNSOUND: `dst` points one byte into the `u16` buffer, so it is not aligned.
#[rapx::verify]
pub fn unsound_copy_dst_unaligned(src: &[u16], dst: &mut [u16]) {
    if src.is_empty() || src.len() != dst.len() {
        return;
    }
    unsafe { std::intrinsics::copy(src.as_ptr(), dst.as_mut_ptr().byte_add(1), src.len() - 1) }
}
