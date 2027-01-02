#![feature(register_tool)]
#![register_tool(rapx)]
#![allow(dead_code)]

#[rapx::requires(ValidPtr::<u32>(_ptr, 1), kind = "precond")]
unsafe fn require_valid_ptr_one(_ptr: *const u32) {}

// UNSOUND: a non-ZST dangling pointer is aligned/non-null but not allocated.
#[rapx::verify]
pub fn unsound_non_zst_dangling_not_allocated() {
    let ptr = std::ptr::NonNull::<u32>::dangling().as_ptr();

    unsafe {
        require_valid_ptr_one(ptr);
    }
}

// UNSOUND: the one-past pointer is allocated as provenance but not dereferenceable.
#[rapx::verify]
pub fn unsound_one_past_requires_one_element(data: &[u32]) {
    let ptr = unsafe { data.as_ptr().add(data.len()) };

    unsafe {
        require_valid_ptr_one(ptr);
    }
}
