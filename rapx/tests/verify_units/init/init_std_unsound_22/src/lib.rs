#![feature(register_tool)]
#![register_tool(rapx)]
#![deny(unsafe_op_in_unsafe_fn)]

use std::mem::MaybeUninit;
use std::ptr;

// UNSOUND: the copy leaves `value` uninitialized.
#[rapx::verify]
pub fn unsound_copy_uninit_into_local() -> u32 {
    let source = MaybeUninit::<u32>::uninit();
    let mut value = 0;
    unsafe {
        ptr::copy_nonoverlapping(source.as_ptr(), &mut value, 1);
        ptr::read(&value)
    }
}

// UNSOUND: element 4 is spare capacity, only the first three are initialized.
#[rapx::verify]
pub fn unsound_copy_spare_capacity(v: Vec<u32>) -> u32 {
    assert!(v.len() == 3);
    assert!(v.capacity() >= 5);
    let mut value = 0;
    unsafe {
        ptr::copy_nonoverlapping(v.as_ptr().add(4), &mut value, 1);
        ptr::read(&value)
    }
}

// UNSOUND: the second copy carries the uninitialized value on to `y`.
#[rapx::verify]
#[rapx::requires(ValidPtr::<u32>(x))]
#[rapx::requires(Align::<u32>(x))]
#[rapx::requires(Init::<u32>(x))]
#[rapx::requires(ValidPtr::<u32>(y))]
#[rapx::requires(Align::<u32>(y))]
pub unsafe fn unsound_copy_uninit_twice(x: *mut u32, y: *mut u32) -> u32 {
    let source = MaybeUninit::<u32>::uninit();
    unsafe {
        ptr::copy(source.as_ptr(), x, 1);
        ptr::copy(x, y, 1);
        ptr::read(y)
    }
}

// UNSOUND: `x` and `y` may be the same address.
#[rapx::verify]
#[rapx::requires(ValidPtr::<u32>(x))]
#[rapx::requires(Align::<u32>(x))]
#[rapx::requires(ValidPtr::<u32>(y))]
#[rapx::requires(Align::<u32>(y))]
#[rapx::requires(Init::<u32>(y))]
pub unsafe fn unsound_copy_uninit_over_aliased_pointer(x: *mut u32, y: *mut u32) -> u32 {
    let source = MaybeUninit::<u32>::uninit();
    unsafe {
        ptr::copy(source.as_ptr(), x, 1);
        ptr::read(y)
    }
}

// UNSOUND: only the first element is initialized again.
#[rapx::verify]
#[rapx::requires(ValidPtr::<u32>(x, 2))]
#[rapx::requires(Align::<u32>(x))]
pub unsafe fn unsound_partly_restored(x: *mut u32) -> u32 {
    let source = MaybeUninit::<[u32; 2]>::uninit();
    unsafe {
        ptr::copy(source.as_ptr().cast::<u32>(), x, 2);
        ptr::write(x, 1);
        ptr::read(x.add(1))
    }
}
