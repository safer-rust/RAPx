#![feature(register_tool)]
#![register_tool(rapx)]
#![allow(dead_code)]
#![deny(unsafe_op_in_unsafe_fn)]

use std::slice::from_raw_parts;

// UNSOUND: the returned slice views `local`, whose storage dies when the
// function returns. The view must be dead once its source is dead.
#[rapx::verify]
pub unsafe fn unsound_local_array_escape<'a>(s: &'a [u32]) -> &'a [u32] {
    let local = [0u32; 4];
    unsafe { from_raw_parts(local.as_ptr(), s.len().min(4)) }
}
