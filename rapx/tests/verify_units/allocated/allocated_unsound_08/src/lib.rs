#![feature(register_tool)]
#![register_tool(rapx)]
#![allow(dead_code)]

#[rapx::requires(Allocated::<u32>(_ptr, 2), kind = "precond")]
unsafe fn require_two_allocated_u32(_ptr: *const u32) {}

// UNSOUND: only one element is backed, but the precondition asks for two.
#[rapx::verify]
pub fn unsound_slice_too_short_for_requested_len() {
    let data = [1_u32];
    let ptr = data.as_ptr();

    unsafe {
        require_two_allocated_u32(ptr);
    }
}

use core::mem::MaybeUninit;

#[rapx::requires(Allocated::<T>(p, 2))]
unsafe fn require_two<T>(p: *const T) {}

#[rapx::verify]
pub fn one_generic_slot<T>(slot: &T) {
    unsafe { require_two(slot) }
}

#[rapx::verify]
pub fn one_uninit_slot(slot: &MaybeUninit<u32>) {
    unsafe { require_two_allocated_u32(slot.as_ptr()) }
}

#[rapx::verify]
pub fn two_uninit_slots(slots: &[MaybeUninit<u32>; 2]) {
    unsafe { require_two_allocated_u32(slots.as_ptr().cast()) }
}

#[rapx::verify]
pub fn second_uninit_slot(slots: &[MaybeUninit<u32>; 2]) {
    unsafe { require_two_allocated_u32(slots.as_ptr().add(1).cast()) }
}

#[rapx::verify]
#[rapx::requires(Allocated::<u32>(p, 1))]
pub unsafe fn one_external_slot(p: *const u32) {
    unsafe { require_two_allocated_u32(p) }
}

#[rapx::verify]
#[rapx::requires(Allocated::<u32>(p, 2))]
pub unsafe fn two_external_slots(p: *const u32) {
    unsafe { require_two_allocated_u32(p) }
}
