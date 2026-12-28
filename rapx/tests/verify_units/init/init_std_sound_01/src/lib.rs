#![feature(register_tool)]
#![register_tool(rapx)]
#![allow(dead_code)]

use std::mem::MaybeUninit;

// SOUND: `write` initializes the slot before `assume_init_read` observes it.
#[rapx::verify]
pub fn sound_assume_init_read_after_write(value: u32) -> u32 {
    let mut slot = MaybeUninit::<u32>::uninit();
    slot.write(value);

    unsafe { slot.assume_init_read() }
}

// SOUND: `write` initializes the slot before by-value `assume_init`.
#[rapx::verify]
pub fn sound_assume_init_after_write(value: u32) -> u32 {
    let mut slot = MaybeUninit::<u32>::uninit();
    slot.write(value);

    unsafe { slot.assume_init() }
}

// SOUND: the unsafe read only occurs on the branch that initialized the slot.
#[rapx::verify]
pub fn sound_branch_local_init(value: u32, flag: bool) -> u32 {
    let mut slot = MaybeUninit::<u32>::uninit();

    if flag {
        slot.write(value);
        unsafe { slot.assume_init_read() }
    } else {
        0
    }
}

fn init_slot(ptr: *mut u32, value: u32) {
    unsafe {
        ptr.write(value);
    }
}

// SOUND: the intra-procedural callee always initializes the pointee before use.
#[rapx::verify]
pub fn sound_intra_helper_initializes(value: u32) -> u32 {
    let mut slot = MaybeUninit::<u32>::uninit();
    let ptr = slot.as_mut_ptr();

    init_slot(ptr, value);

    unsafe { slot.assume_init_read() }
}
