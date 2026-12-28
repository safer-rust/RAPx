#![feature(register_tool)]
#![register_tool(rapx)]
#![allow(dead_code)]

use std::ptr::NonNull;

#[rapx::requires(NonNull(_ptr), kind = "precond")]
unsafe fn require_nonnull(_ptr: *const u32) {}

// SOUND: both branches derive the pointer from `slice.as_ptr()`.
#[rapx::verify]
pub fn sound_slice_as_ptr_branch(data: &[u32], choose_base: bool) {
    let base = data.as_ptr();
    let ptr = if choose_base {
        base
    } else {
        base.wrapping_add(0)
    };

    unsafe {
        require_nonnull(ptr);
    }
}

fn ptr_from_ref(value: &u32) -> *const u32 {
    value as *const u32
}

// SOUND: the local helper returns a pointer derived from a reference argument.
#[rapx::verify]
pub fn sound_intra_helper_from_ref() {
    let value = 9_u32;
    let ptr = ptr_from_ref(&value);

    unsafe {
        require_nonnull(ptr);
    }
}

// SOUND: the SCC mutates unrelated state and leaves the reference-derived pointer intact.
#[rapx::verify]
pub fn sound_scc_unrelated_state(limit: usize) {
    let value = 11_u32;
    let ptr = &value as *const u32;
    let mut i = 0;

    while i < limit {
        i += 1;
    }

    unsafe {
        require_nonnull(ptr);
    }
}

// SOUND: a raw pointer argument is guarded by a non-zero address check.
#[rapx::verify]
pub unsafe fn sound_raw_arg_guarded(ptr: *const u32) {
    if (ptr as usize) != 0 {
        unsafe {
            require_nonnull(ptr);
        }
    }
}

// SOUND: `NonNull::from` is built from a reference and `as_ptr` preserves non-nullness.
#[rapx::verify]
pub fn sound_nonnull_wrapper_from_ref() {
    let value = 23_u32;
    let ptr = NonNull::from(&value).as_ptr();

    unsafe {
        require_nonnull(ptr);
    }
}

// SOUND: a stack reference remains non-null through copy and cast chains.
#[rapx::verify]
pub fn sound_ref_cast_copy_chain() {
    let value = 7_u32;
    let base = &value as *const u32;
    let erased = base as *const u8;
    let restored = erased as *const u32;
    let ptr = restored;

    unsafe {
        require_nonnull(ptr);
    }
}
