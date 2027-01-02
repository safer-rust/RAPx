#![feature(register_tool)]
#![register_tool(rapx)]
#![allow(dead_code)]

#[rapx::requires(Allocated::<u32>(_ptr, 2), kind = "precond")]
unsafe fn require_two_allocated_u32(_ptr: *const u32) {}

// SOUND: the slice guard establishes that two elements are backed by the slice allocation.
#[rapx::verify]
pub fn sound_slice_prefix_allocated(data: &[u32]) {
    if data.len() >= 2 {
        let ptr = data.as_ptr();

        unsafe {
            require_two_allocated_u32(ptr);
        }
    }
}

// Both branches select live arrays covering the full two-element access.
#[rapx::verify]
pub fn sound_branch_selects_live_array(choose_left: bool) {
    let left = [1_u32, 2];
    let right = [3_u32, 4];
    let ptr = if choose_left { left.as_ptr() } else { right.as_ptr() };
    unsafe { require_two_allocated_u32(ptr) };
}
