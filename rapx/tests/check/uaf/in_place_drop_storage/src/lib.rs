use std::alloc::{Layout, dealloc};
use std::ptr::drop_in_place;

pub struct Payload(u64);

impl Drop for Payload {
    fn drop(&mut self) {
        std::hint::black_box(self.0);
    }
}

#[repr(C)]
pub struct Slot {
    home: Payload,
    metadata: u64,
}

pub unsafe fn drop_member_then_read_sibling(slot: *mut Slot) -> u64 {
    unsafe {
        drop_in_place(&raw mut (*slot).home);
        (*slot).metadata
    }
}

pub fn drop_stack_member_then_read_sibling() -> u64 {
    let mut slot = std::mem::ManuallyDrop::new(Slot {
        home: Payload(1),
        metadata: 2,
    });
    let slot = &mut *slot as *mut Slot;
    unsafe {
        drop_in_place(&raw mut (*slot).home);
        (*slot).metadata
    }
}

pub unsafe fn drop_then_deallocate(payload: *mut Payload) {
    unsafe {
        drop_in_place(payload);
        dealloc(payload.cast(), Layout::new::<Payload>());
    }
}

pub unsafe fn deallocate_then_read(payload: *mut Payload) -> u64 {
    unsafe {
        dealloc(payload.cast(), Layout::new::<Payload>());
        (*payload).0
    }
}

pub unsafe fn deallocate_then_drop(payload: *mut Payload) {
    unsafe {
        dealloc(payload.cast(), Layout::new::<Payload>());
        drop_in_place(payload);
    }
}

pub unsafe fn drop_then_deallocate_then_read(payload: *mut Payload) -> u64 {
    unsafe {
        drop_in_place(payload);
        dealloc(payload.cast(), Layout::new::<Payload>());
        (*payload).0
    }
}

#[repr(C)]
pub struct OwnedSlot {
    home: Box<u64>,
    metadata: u64,
}

pub unsafe fn borrow_dropped_member(slot: *mut OwnedSlot) {
    unsafe {
        drop_in_place(&raw mut (*slot).home);
        std::hint::black_box(&(*slot).home);
    }
}

pub unsafe fn read_dropped_member(slot: *mut OwnedSlot) -> Box<u64> {
    unsafe {
        drop_in_place(&raw mut (*slot).home);
        std::ptr::read(&raw const (*slot).home)
    }
}

pub unsafe fn reinitialize_dropped_member(slot: *mut OwnedSlot, replacement: Box<u64>) {
    unsafe {
        drop_in_place(&raw mut (*slot).home);
        std::ptr::write(&raw mut (*slot).home, replacement);
        std::hint::black_box(&(*slot).home);
    }
}

pub unsafe fn write_sibling_then_borrow_dropped_member(slot: *mut OwnedSlot) {
    unsafe {
        drop_in_place(&raw mut (*slot).home);
        (*slot).metadata = 42;
        std::hint::black_box(&(*slot).home);
    }
}

#[repr(C)]
pub struct TwoOwners {
    first: Box<u64>,
    second: Box<u64>,
}

pub unsafe fn read_sibling_of_same_type(slot: *mut TwoOwners) {
    unsafe {
        drop_in_place(&raw mut (*slot).first);
        std::hint::black_box(&(*slot).second);
    }
}

pub unsafe fn drop_same_member_twice(slot: *mut OwnedSlot) {
    unsafe {
        drop_in_place(&raw mut (*slot).home);
        drop_in_place(&raw mut (*slot).home);
    }
}

pub unsafe fn reinitialize_first_and_borrow_dropped_second(
    slot: *mut TwoOwners,
    replacement: Box<u64>,
) {
    unsafe {
        drop_in_place(&raw mut (*slot).first);
        drop_in_place(&raw mut (*slot).second);
        std::ptr::write(&raw mut (*slot).first, replacement);
        std::hint::black_box(&(*slot).second);
    }
}
