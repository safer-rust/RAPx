#![feature(register_tool)]
#![register_tool(rapx)]
#![allow(dead_code)]

#[rapx::requires(Allocated::<u32>(_ptr, 1), kind = "precond")]
unsafe fn require_allocated_u32(_ptr: *const u32) {}

// UNSOUND: the raw pointer escapes after its stack allocation is dead.
#[rapx::verify]
pub fn unsound_stack_scope_ended() {
    let ptr: *const u32;
    {
        let value = 5_u32;
        ptr = &value as *const u32;
    }

    unsafe {
        require_allocated_u32(ptr);
    }
}

// UNSOUND: the Vec allocation is dropped before the pointer is checked.
#[rapx::verify]
pub fn unsound_vec_dropped_before_use() {
    let ptr = {
        let data = vec![1_u32];
        data.as_ptr()
    };

    unsafe {
        require_allocated_u32(ptr);
    }
}

// UNSOUND: an empty slice does not allocate one readable u32 element.
#[rapx::verify]
pub fn unsound_empty_slice_needs_one_element(data: &[u32]) {
    if data.is_empty() {
        let ptr = data.as_ptr();

        unsafe {
            require_allocated_u32(ptr);
        }
    }
}

// UNSOUND: one branch passes a null pointer to the allocated requirement.
#[rapx::verify]
pub fn unsound_branch_may_select_null(choose_live: bool) {
    let value = 9_u32;
    let live = &value as *const u32;
    let null = std::ptr::null::<u32>();
    let ptr = if choose_live { live } else { null };

    unsafe {
        require_allocated_u32(ptr);
    }
}

// UNSOUND: adjacent stack locals are still distinct objects; pointer arithmetic cannot cross them.
#[rapx::verify]
pub fn unsound_adjacent_stack_objects_do_not_merge() {
    let second = 2_u32;
    let ptr = {
        let first = 1_u32;
        (&first as *const u32).wrapping_add(1)
    };

    unsafe {
        require_allocated_u32(ptr);
    }

    let _keep_second_live = second;
}
