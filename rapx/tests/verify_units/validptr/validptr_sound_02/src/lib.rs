#![feature(register_tool)]
#![register_tool(rapx)]
#![allow(dead_code)]

#[rapx::requires(ValidPtr::<u32>(_ptr, _len), kind = "precond")]
unsafe fn require_valid_ptr_u32(_ptr: *const u32, _len: usize) {}

// SOUND: the full stack array range is allocated and in bounds.
#[rapx::verify]
pub fn sound_stack_array_full_range() {
    let data = [1_u32, 2, 3, 4];

    unsafe {
        require_valid_ptr_u32(data.as_ptr(), data.len());
    }
}

// SOUND: branch guards establish the slice suffix range before the unsafe call.
#[rapx::verify]
pub fn sound_slice_suffix_guarded(data: &[u32], start: usize, len: usize) {
    if start <= data.len() && len <= data.len() - start {
        let ptr = unsafe { data.as_ptr().add(start) };

        unsafe {
            require_valid_ptr_u32(ptr, len);
        }
    }
}

// SOUND: signed start is lower-bounded and the remaining slice length covers len.
#[rapx::verify]
pub fn sound_signed_suffix_guarded(data: &[u32], start: isize, len: usize) {
    let data_len = data.len() as isize;

    if 0 <= start && start <= data_len && len <= (data_len - start) as usize {
        let ptr = unsafe { data.as_ptr().offset(start) };

        unsafe {
            require_valid_ptr_u32(ptr, len);
        }
    }
}
