#![feature(register_tool)]
#![register_tool(rapx)]
#![allow(dead_code)]

use std::ptr::NonNull;

#[rapx::requires(NonNull(_ptr), kind = "precond")]
unsafe fn require_nonnull(_ptr: *const u32) {}

// UNSOUND: the callsite receives an explicit null pointer.
#[rapx::verify]
pub fn unsound_explicit_null_constant() {
    let ptr = 0usize as *const u32;

    unsafe {
        require_nonnull(ptr);
    }
}

// UNSOUND: a raw pointer argument is not non-null by type alone.
#[rapx::verify]
pub unsafe fn unsound_raw_pointer_argument(ptr: *const u32) {
    unsafe {
        require_nonnull(ptr);
    }
}

// UNSOUND: one feasible branch selects null before the unsafe call.
#[rapx::verify]
pub fn unsound_branch_selects_null(choose_null: bool) {
    let value = 13_u32;
    let ptr = if choose_null {
        0usize as *const u32
    } else {
        &value as *const u32
    };

    unsafe {
        require_nonnull(ptr);
    }
}

// UNSOUND: a loop may overwrite the pointer with null before it escapes.
#[rapx::verify]
pub fn unsound_scc_overwrites_with_null(limit: usize) {
    let value = 17_u32;
    let mut ptr = &value as *const u32;
    let mut i = 0;

    while i < limit {
        ptr = 0usize as *const u32;
        i += 1;
    }

    unsafe {
        require_nonnull(ptr);
    }
}

// UNSOUND: the guard proves only an unrelated pointer is non-null.
#[rapx::verify]
pub unsafe fn unsound_unrelated_guard(ptr: *const u32) {
    let value = 29_u32;
    let guard = &value as *const u32;

    if (guard as usize) != 0 {
        unsafe {
            require_nonnull(ptr);
        }
    }
}

// UNSOUND: `new_unchecked` is called with null, so later `as_ptr` must not hide it.
#[rapx::verify]
pub fn unsound_nonnull_wrapper_from_null() {
    let raw = 0usize as *mut u32;
    let nn = unsafe { NonNull::new_unchecked(raw) };
    let ptr = nn.as_ptr();

    unsafe {
        require_nonnull(ptr);
    }
}
