#![feature(register_tool)]
#![register_tool(rapx)]
#![allow(dead_code)]
#![deny(unsafe_op_in_unsafe_fn)]

use std::slice::from_raw_parts;

// SOUND: the view of `local` is only used while `local` is alive. The function
// returns a reference of the same type, but not this view.
#[rapx::verify]
pub unsafe fn sound_local_view_not_returned<'a>(s: &'a [u32]) -> &'a [u32] {
    let local = [1u32; 4];
    let view = unsafe { from_raw_parts(local.as_ptr(), s.len().min(4)) };
    let _n = view.len();
    s
}
