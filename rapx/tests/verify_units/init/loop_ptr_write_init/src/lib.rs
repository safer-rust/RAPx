#![feature(register_tool)]
#![register_tool(rapx)]

use std::mem::MaybeUninit;

#[rapx::verify]
pub fn fill_two_with_ptr_write() -> u32 {
    let value = 7_u32;
    let mut data = [MaybeUninit::<u32>::uninit(); 2];
    let len = 2;
    let mut i = 0;
    loop {
        if i >= len {
            break;
        }
        if i == 0 {
            unsafe { std::ptr::write(data[0].as_mut_ptr(), value) };
        } else {
            data[1].write(value + 1);
        }
        i += 1;
    }
    let ptr = data.as_ptr() as *const u32;
    let slice = unsafe { std::slice::from_raw_parts(ptr, len) };
    slice[0] + slice[1]
}

#[rapx::verify]
pub fn fill_two_with_maybe_uninit_write() -> u32 {
    let value = 7_u32;
    let mut data = [MaybeUninit::<u32>::uninit(); 2];
    let len = 2;
    let mut i = 0;
    loop {
        if i >= len {
            break;
        }
        if i == 0 {
            data[0].write(value);
        } else {
            data[1].write(value + 1);
        }
        i += 1;
    }
    let ptr = data.as_ptr() as *const u32;
    let slice = unsafe { std::slice::from_raw_parts(ptr, len) };
    slice[0] + slice[1]
}

#[rapx::verify]
pub fn fill_two_in_reverse_order() -> u32 {
    let mut data = [MaybeUninit::<u32>::uninit(); 2];
    unsafe {
        std::ptr::write(data[1].as_mut_ptr(), 8);
        std::ptr::write(data[0].as_mut_ptr(), 7);
    }
    let slice = unsafe { std::slice::from_raw_parts(data.as_ptr() as *const u32, 2) };
    slice[0] + slice[1]
}
