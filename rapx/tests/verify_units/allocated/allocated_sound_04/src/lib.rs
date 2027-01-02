#![feature(register_tool)]
#![register_tool(rapx)]
#![allow(dead_code)]

#[rapx::requires(Allocated::<u32>(_ptr, 1), kind = "precond")]
unsafe fn require_allocated_u32(_ptr: *const u32) {}

// SOUND: the Box allocation is still owned by the caller when the raw pointer is checked.
#[rapx::verify]
pub fn sound_live_box_allocated(value: Box<u32>) {
    let ptr = &*value as *const u32;

    unsafe {
        require_allocated_u32(ptr);
    }
}

// SOUND: both branch targets are live stack allocations.
#[rapx::verify]
pub fn sound_branch_selects_live_local(choose_left: bool) {
    let left = 1_u32;
    let right = 2_u32;
    let ptr = if choose_left {
        &left as *const u32
    } else {
        &right as *const u32
    };

    unsafe {
        require_allocated_u32(ptr);
    }
}

// SOUND: each loop-internal pointer is guarded by `i < data.len()`.
#[rapx::verify]
pub fn sound_loop_slice_element_allocated(data: &[u32]) {
    let base = data.as_ptr();
    let mut i = 0_usize;

    while i < data.len() {
        let current = base.wrapping_add(i);

        unsafe {
            require_allocated_u32(current);
        }

        i += 1;
    }
}

fn borrow_first(data: &[u32]) -> *const u32 {
    data.as_ptr()
}

// SOUND: the intra-call returns a pointer into a slice guarded as non-empty.
#[rapx::verify]
pub fn sound_intra_returns_slice_pointer(data: &[u32]) {
    if data.len() > 0 {
        let ptr = borrow_first(data);

        unsafe {
            require_allocated_u32(ptr);
        }
    }
}
