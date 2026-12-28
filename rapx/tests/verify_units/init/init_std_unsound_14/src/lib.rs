#![feature(register_tool)]
#![register_tool(rapx)]
#![allow(dead_code)]

use core::mem::MaybeUninit;

// UNSOUND: odd-byte writes leave byte 0 untouched and uninitialized.
#[rapx::verify]
pub fn unsound_raw_even_zero() -> u8 {
    let mut data = [MaybeUninit::<u8>::uninit(); 8];
    let p = data.as_mut_ptr().cast::<u8>();
    unsafe {
        p.add(1).write(11);
        p.add(3).write(33);
        p.add(5).write(55);
        p.add(7).write(77);
        p.read()
    }
}

// UNSOUND: odd-byte writes leave byte 2 untouched and uninitialized.
#[rapx::verify]
pub fn unsound_raw_even_two() -> u8 {
    let mut data = [MaybeUninit::<u8>::uninit(); 8];
    let p = data.as_mut_ptr().cast::<u8>();
    unsafe {
        p.add(1).write(11);
        p.add(3).write(33);
        p.add(5).write(55);
        p.add(7).write(77);
        p.add(2).read()
    }
}

// UNSOUND: projected odd-byte stores leave byte 0 untouched and uninitialized.
#[rapx::verify]
pub fn unsound_projected_even_zero() -> u8 {
    let mut data = [MaybeUninit::<u8>::uninit(); 8];
    let p = data.as_mut_ptr().cast::<u8>();
    unsafe {
        *p.add(1) = 11;
        *p.add(3) = 33;
        *p.add(5) = 55;
        *p.add(7) = 77;
        p.read()
    }
}

// UNSOUND: index == 2 writes byte 5, leaving byte 0 untouched and uninitialized.
#[rapx::verify]
pub fn unsound_symbolic_odd_even_zero(index: usize) -> u8 {
    if index >= 4 {
        return 0;
    }
    let mut data = [MaybeUninit::<u8>::uninit(); 8];
    let p = data.as_mut_ptr().cast::<u8>();
    unsafe {
        p.add(2 * index + 1).write(7);
        p.read()
    }
}

// UNSOUND: the loop initializes only odd bytes, leaving byte 0 untouched.
#[rapx::verify]
pub fn unsound_loop_odd_even_zero() -> u8 {
    let mut data = [MaybeUninit::<u8>::uninit(); 8];
    let p = data.as_mut_ptr().cast::<u8>();
    let mut i = 1usize;
    while i < 8 {
        unsafe {
            p.add(i).write(7);
        }
        i += 2;
    }
    unsafe { p.read() }
}
