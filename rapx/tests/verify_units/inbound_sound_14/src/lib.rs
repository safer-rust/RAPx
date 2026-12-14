#![feature(register_tool)]
#![register_tool(rapx)]
#![feature(slice_ptr_get)]

// Regression for https://github.com/safer-rust/RAPx/issues/ISSUE

// An in-bounds index through a raw slice pointer.
#[rapx::verify]
#[rapx::requires(InBound(s, i))]
pub unsafe fn sound_raw_slice_at(s: &mut [u32], i: usize) -> &mut u32 {
    let p: *mut [u32] = s;
    unsafe { &mut *p.get_unchecked_mut(i) }
}
