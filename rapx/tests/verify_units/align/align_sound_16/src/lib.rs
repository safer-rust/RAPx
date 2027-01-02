#![feature(register_tool)]
#![register_tool(rapx)]
#![allow(dead_code)]

use std::mem::{align_of, size_of};

#[rapx::requires(Align::<u32>(_ptr), kind = "precond")]
unsafe fn require_align_u32(_ptr: *const u32) {}

#[rapx::verify]
pub fn sound_add_sub_chain(data: &[u8], add_a: usize, sub_b: usize) {
    let base = data.as_ptr();

    if (base as usize) % 4 == 0 && add_a % 4 == 0 && sub_b % 4 == 0 {
        let ptr = base.wrapping_add(add_a).wrapping_sub(sub_b) as *const u32;
        unsafe {
            require_align_u32(ptr);
        }
    }
}

#[rapx::verify]
pub fn sound_offset_zero_preserves_align(data: &[u32]) {
    let ptr = data.as_ptr();
    let shifted = ptr.wrapping_offset(0);

    unsafe {
        require_align_u32(shifted);
    }
}

#[rapx::verify]
pub fn sound_usize_round_trip(data: &[u8]) {
    let _noise = std::hint::black_box(align_of::<u8>());
    let base = data.as_ptr();
    let addr = base as usize;

    if addr % align_of::<u32>() == 0 {
        let ptr = addr as *const u32;
        unsafe {
            require_align_u32(ptr);
        }
    }
}

#[rapx::verify]
pub fn sound_usize_add_guarded(data: &[u8], offset: usize) {
    let base = data.as_ptr();
    let addr = base as usize;

    if addr % 4 == 0 && offset % 4 == 0 {
        let ptr = (addr + offset) as *const u32;
        unsafe {
            require_align_u32(ptr);
        }
    }
}

#[rapx::verify]
pub fn sound_usize_mul_div_offset(data: &[u8], units: usize) {
    let base = data.as_ptr();
    let addr = base as usize;
    let offset = (units * size_of::<u64>()) / 2;

    if addr % 4 == 0 {
        let ptr = (addr + offset) as *const u32;
        unsafe {
            require_align_u32(ptr);
        }
    }
}
