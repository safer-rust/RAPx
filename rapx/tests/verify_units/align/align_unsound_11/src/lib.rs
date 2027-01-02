#![feature(register_tool)]
#![register_tool(rapx)]
#![allow(dead_code)]

#[rapx::requires(Align::<u32>(_ptr), kind = "precond")]
unsafe fn require_align_u32(_ptr: *const u32) {}

#[rapx::verify]
pub fn unsound_sub_missing_guard(data: &[u8], add_a: usize, sub_b: usize) {
    let base = data.as_ptr();

    if (base as usize) % 4 == 0 && add_a % 4 == 0 {
        let ptr = base.wrapping_add(add_a).wrapping_sub(sub_b) as *const u32;
        unsafe {
            require_align_u32(ptr);
        }
    }
}

#[rapx::verify]
pub fn unsound_byte_offset_one(data: &[u8]) {
    let base = data.as_ptr();

    if (base as usize) % 4 == 0 {
        let ptr = base.wrapping_add(1) as *const u32;
        unsafe {
            require_align_u32(ptr);
        }
    }
}

#[rapx::verify]
pub fn unsound_usize_add_missing_offset_guard(data: &[u8], offset: usize) {
    let base = data.as_ptr();
    let addr = base as usize;

    if addr % 4 == 0 {
        let ptr = (addr + offset) as *const u32;
        unsafe {
            require_align_u32(ptr);
        }
    }
}
