#![feature(register_tool)]
#![register_tool(rapx)]
#![allow(dead_code)]

#[derive(Clone, Copy)]
pub enum Selector {
    First,
    Second,
}

#[rapx::requires(Align::<u32>(_ptr), kind = "precond")]
unsafe fn require_align_arg0(_ptr: *const u32) {}

fn byte_add_as_u32(base: *const u8, offset: usize) -> *const u32 {
    base.wrapping_add(offset) as *const u32
}

fn maybe_unaligned(base: *const u8, choice: Selector) -> *const u32 {
    match choice {
        Selector::First => base as *const u32,
        Selector::Second => base.wrapping_add(1) as *const u32,
    }
}

fn hop2(base: *const u8, offset: usize) -> *const u32 {
    byte_add_as_u32(base, offset)
}

fn hop1(base: *const u8, offset: usize) -> *const u32 {
    hop2(base, offset)
}

#[rapx::verify]
pub fn unsound_helper_with_disjunctive_guard(data: &[u8], offset: usize) {
    let base = data.as_ptr();

    if (base as usize) % 4 == 0 || offset % 4 == 0 {
        let ptr = byte_add_as_u32(base, offset);
        unsafe {
            require_align_arg0(ptr);
        }
    }
}

#[rapx::verify]
pub fn unsound_helper_return_path_selects_bad_ptr(data: &[u8], choice: Selector) {
    let base = data.as_ptr();

    if (base as usize) % 4 == 0 {
        let ptr = maybe_unaligned(base, choice);
        unsafe {
            require_align_arg0(ptr);
        }
    }
}

#[rapx::verify]
pub fn unsound_multi_hop_missing_offset_guard(data: &[u8], offset: usize) {
    let base = data.as_ptr();

    if (base as usize) % 4 == 0 {
        let ptr = hop1(base, offset);
        unsafe {
            require_align_arg0(ptr);
        }
    }
}
