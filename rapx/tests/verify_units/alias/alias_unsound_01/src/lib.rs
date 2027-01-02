#![feature(register_tool)]
#![register_tool(rapx)]
#![allow(dead_code)]

/// UNSOUND: the raw pointer mutates memory while a shared slice from the same pointer is live.
#[rapx::requires(NonNull(ptr))]
#[rapx::requires(ValidPtr::<u32>(ptr, len))]
#[rapx::requires(Align::<u32>(ptr))]
#[rapx::requires(Init::<u32>(ptr, len))]
#[rapx::requires(Owning(ptr))]
#[rapx::requires(ValidNum(size_of(u32) * len <= isize::MAX))]
#[rapx::verify]
pub unsafe fn unsound_shared_slice_then_raw_write(ptr: *mut u32, len: usize) -> u32 {
    let slice = unsafe { std::slice::from_raw_parts(ptr, len) };

    if !slice.is_empty() {
        unsafe {
            *ptr = 9;
        }
        slice[0]
    } else {
        0
    }
}

#[rapx::verify]
#[rapx::requires(ValidPtr::<u32>(ptr, 4))]
#[rapx::requires(Init::<u32>(ptr, 4))]
pub unsafe fn unsound_mut_slice_then_write_method(ptr: *mut u32) {
    let slice = unsafe { std::slice::from_raw_parts_mut(ptr, 4) };
    unsafe { ptr.write(9) };
    slice[0] = 1;
}

#[rapx::verify]
#[rapx::requires(ValidPtr::<u32>(ptr, 4))]
#[rapx::requires(Init::<u32>(ptr, 4))]
pub unsafe fn sound_write_through_slice_pointer(ptr: *mut u32) {
    let slice = unsafe { std::slice::from_raw_parts_mut(ptr, 4) };
    unsafe { slice.as_mut_ptr().write(9) };
    slice[0] = 1;
}

#[inline(never)]
#[rapx::requires(ValidPtr::<u32>(ptr, 1))]
unsafe fn write_if(ptr: *mut u32, enabled: bool) {
    if enabled {
        unsafe { ptr.write(9) };
    }
}

#[rapx::verify]
#[rapx::requires(ValidPtr::<u32>(ptr, 4))]
#[rapx::requires(Init::<u32>(ptr, 4))]
pub unsafe fn sound_disabled_write(ptr: *mut u32) -> u32 {
    let slice = unsafe { std::slice::from_raw_parts_mut(ptr, 4) };
    unsafe { write_if(ptr, false) };
    slice[0]
}

#[rapx::verify]
#[rapx::requires(ValidPtr::<u32>(ptr, 4))]
#[rapx::requires(Init::<u32>(ptr, 4))]
pub unsafe fn unsound_enabled_write(ptr: *mut u32) -> u32 {
    let slice = unsafe { std::slice::from_raw_parts_mut(ptr, 4) };
    unsafe { write_if(ptr, true) };
    slice[0]
}

#[rapx::verify]
#[rapx::requires(ValidPtr::<u32>(ptr, 4))]
#[rapx::requires(Init::<u32>(ptr, 4))]
pub unsafe fn sound_copy_zero_elements(ptr: *mut u32) -> u32 {
    let slice = unsafe { std::slice::from_raw_parts_mut(ptr, 4) };
    unsafe { std::ptr::copy(ptr, ptr, 0) };
    slice[0]
}
