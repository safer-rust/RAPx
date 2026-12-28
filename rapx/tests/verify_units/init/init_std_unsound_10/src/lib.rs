#![feature(register_tool)]
#![register_tool(rapx)]
#![allow(dead_code)]

use core::mem::MaybeUninit;

// Regression for https://github.com/safer-rust/RAPx/issues/335

// Only the first element is initialized.
#[rapx::verify]
pub fn unsound_partial_write_then_read_two(value: u32) -> usize {
    let mut data = [MaybeUninit::<u32>::uninit(); 2];
    data[0].write(value); // initializes bytes [0, 4)

    let ptr = data.as_ptr().cast::<u32>();
    let slice = unsafe { core::slice::from_raw_parts(ptr, 2) };
    slice[1] as usize // reads uninitialized bytes [4, 8)
}

// Regression for https://github.com/safer-rust/RAPx/issues/336

// The raw write covers bytes [4, 8), but the slice also exposes [8, 12).
#[rapx::verify]
pub fn unsound_raw_write_leaves_second_element_uninitialized() -> usize {
    let mut data = [MaybeUninit::<u32>::uninit(); 3];
    let ptr = unsafe { data.as_mut_ptr().cast::<u32>().add(1) };

    unsafe { ptr.write(7) }; // initializes bytes [4, 8) only
    let slice = unsafe { core::slice::from_raw_parts(ptr, 2) };
    slice[1] as usize // reads uninitialized bytes [8, 12)
}

// Regression for https://github.com/safer-rust/RAPx/issues/336

// With index == 0, data[1] remains uninitialized.
#[rapx::verify]
pub fn unsound_symbolic_write_leaves_other_element_uninitialized(index: usize) -> u8 {
    let mut data = [MaybeUninit::<u8>::uninit(); 2];
    data[index].write(7);

    let ptr = data.as_ptr().cast::<u8>();
    let slice = unsafe { core::slice::from_raw_parts(ptr, 2) };
    slice[1]
}
