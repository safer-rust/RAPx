#![no_std]
#![feature(register_tool)]
#![register_tool(rapx)]

use core::ptr::NonNull;

#[rapx::verify]
pub fn sound_no_std_nonnull_round_trip(ptr: NonNull<u8>) -> NonNull<u8> {
    // SAFETY: as_ptr preserves the address of the non-null pointer.
    unsafe { NonNull::new_unchecked(ptr.as_ptr()) }
}
