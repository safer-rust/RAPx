#![feature(register_tool)]
#![register_tool(rapx)]
#![allow(dead_code)]

use std::mem::MaybeUninit;

// UNSOUND: `assume_init_read` reads a slot that was never initialized.
#[rapx::verify]
pub fn unsound_assume_init_read_without_write() -> u32 {
    let slot = MaybeUninit::<u32>::uninit();

    unsafe { slot.assume_init_read() }
}

// UNSOUND: by-value `assume_init` consumes an uninitialized slot.
#[rapx::verify]
pub fn unsound_assume_init_without_write() -> u32 {
    let slot = MaybeUninit::<u32>::uninit();

    unsafe { slot.assume_init() }
}

// UNSOUND: the write is conditional, but the read is unconditional.
#[rapx::verify]
pub fn unsound_conditional_write_then_assume(value: u32, flag: bool) -> u32 {
    let mut slot = MaybeUninit::<u32>::uninit();

    if flag {
        slot.write(value);
    }

    unsafe { slot.assume_init_read() }
}

// UNSOUND: initializing `other` does not initialize `slot`.
#[rapx::verify]
pub fn unsound_write_different_slot(value: u32) -> u32 {
    let slot = MaybeUninit::<u32>::uninit();
    let mut other = MaybeUninit::<u32>::uninit();

    other.write(value);

    unsafe { slot.assume_init_read() }
}

fn maybe_init_slot(ptr: *mut u32, value: u32, flag: bool) {
    if flag {
        unsafe {
            ptr.write(value);
        }
    }
}

// UNSOUND: the helper may skip initialization before `assume_init_read`.
#[rapx::verify]
pub fn unsound_intra_helper_maybe_initializes(value: u32, flag: bool) -> u32 {
    let mut slot = MaybeUninit::<u32>::uninit();
    let ptr = slot.as_mut_ptr();

    maybe_init_slot(ptr, value, flag);

    unsafe { slot.assume_init_read() }
}
