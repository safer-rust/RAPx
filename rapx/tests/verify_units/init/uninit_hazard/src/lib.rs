#![feature(register_tool)]
#![register_tool(rapx)]
#![allow(deprecated, invalid_value, unused_assignments)]

use std::mem::{MaybeUninit, uninitialized};

#[rapx::verify]
pub fn invalid_integer() -> u32 {
    unsafe { uninitialized() }
}

#[rapx::verify]
pub fn overwritten_integer() -> u32 {
    let mut value = unsafe { uninitialized::<u32>() };
    value = 42;
    value
}

#[rapx::verify]
pub fn valid_storage() -> MaybeUninit<u32> {
    unsafe { uninitialized() }
}

#[rapx::verify]
pub fn valid_unit() {
    unsafe { uninitialized::<()>() }
}

#[rapx::verify]
pub fn generic_value<T>() -> T {
    unsafe { uninitialized() }
}
