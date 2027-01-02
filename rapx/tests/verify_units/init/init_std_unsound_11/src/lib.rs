#![feature(register_tool)]
#![register_tool(rapx)]
#![allow(dead_code)]

use core::mem::MaybeUninit;

// Regression for https://github.com/safer-rust/RAPx/issues/335

#[repr(C)]
struct PrefixAndHole {
    prefix: [u8; 4096],
    hole: MaybeUninit<u8>,
}

#[repr(transparent)]
struct Nested<T>(T);

// The final byte of the aggregate is uninitialized.
#[rapx::verify]
pub fn unsound_initialized_prefix_with_one_byte_hole() -> usize {
    let data = PrefixAndHole {
        prefix: [0; 4096],
        hole: MaybeUninit::uninit(),
    };

    let ptr = core::ptr::addr_of!(data).cast::<u8>();
    let slice = unsafe { core::slice::from_raw_parts(ptr, 4097) };
    slice[4096] as usize
}

#[rapx::verify]
pub fn unsound_nested_initialized_prefix_with_one_byte_hole() -> u8 {
    let data = Nested(Nested(Nested(Nested(Nested(PrefixAndHole {
        prefix: [0; 4096],
        hole: MaybeUninit::uninit(),
    })))));
    let ptr = core::ptr::addr_of!(data).cast::<u8>();
    let slice = unsafe { core::slice::from_raw_parts(ptr, 4097) };
    slice[4096]
}

#[rapx::verify]
pub fn sound_initialized_prefix_before_hole() -> u8 {
    let data = PrefixAndHole {
        prefix: [0; 4096],
        hole: MaybeUninit::uninit(),
    };

    let ptr = core::ptr::addr_of!(data).cast::<u8>();
    let slice = unsafe { core::slice::from_raw_parts(ptr, 4096) };
    slice[4095]
}

#[rapx::verify]
pub fn sound_fully_initialized_large_array() -> u8 {
    let data = [0u8; 4097];
    let slice = unsafe { core::slice::from_raw_parts(data.as_ptr(), 4097) };
    slice[4096]
}

// Allocation capacity and the initialized prefix are independent.
#[rapx::requires(Init::<u32>(_p, _n))]
unsafe fn require_prefix(_p: *const u32, _n: usize) {}

#[rapx::verify]
#[rapx::requires(Allocated::<u32>(p, 2))]
#[rapx::requires(Init::<u32>(p))]
pub unsafe fn sound_default_prefix(p: *const u32) {
    unsafe { require_prefix(p, 1) }
}

#[rapx::verify]
#[rapx::requires(Allocated::<u32>(p, 2))]
#[rapx::requires(Init::<u32>(p))]
pub unsafe fn unsound_default_prefix_as_capacity(p: *const u32) {
    unsafe { require_prefix(p, 2) }
}
