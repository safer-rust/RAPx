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
    unsafe { base.add(offset) as *const u32 }
}

fn choose_byte_ptr(base: *const u8, offset: usize, choice: Selector) -> *const u32 {
    match choice {
        Selector::First => unsafe { base.add(offset) as *const u32 },
        Selector::Second => base as *const u32,
    }
}

fn hop2(base: *const u8, offset: usize) -> *const u32 {
    byte_add_as_u32(base, offset)
}

fn hop1(base: *const u8, offset: usize) -> *const u32 {
    hop2(base, offset)
}

#[rapx::verify]
pub fn sound_helper_with_conjunctive_guard(data: &[u8], offset: usize) {
    let base = data.as_ptr();

    if (base as usize) % 4 == 0 && offset % 4 == 0 {
        let ptr = byte_add_as_u32(base, offset);
        unsafe {
            require_align_arg0(ptr);
        }
    }
}

#[rapx::verify]
pub fn sound_nested_if_before_helper(data: &[u8], offset: usize) {
    let base = data.as_ptr();

    if (base as usize) % 4 == 0 {
        if offset % 4 == 0 {
            let ptr = byte_add_as_u32(base, offset);
            unsafe {
                require_align_arg0(ptr);
            }
        }
    }
}

#[rapx::verify]
pub fn sound_helper_return_paths_all_aligned(data: &[u8], offset: usize, choice: Selector) {
    let base = data.as_ptr();

    if (base as usize) % 4 == 0 && offset % 4 == 0 {
        let ptr = choose_byte_ptr(base, offset, choice);
        unsafe {
            require_align_arg0(ptr);
        }
    }
}

#[rapx::verify]
pub fn sound_multi_hop_helper(data: &[u8], offset: usize) {
    let base = data.as_ptr();

    if (base as usize) % 4 == 0 && offset % 4 == 0 {
        let ptr = hop1(base, offset);
        unsafe {
            require_align_arg0(ptr);
        }
    }
}

#[rapx::verify]
pub fn sound_unrelated_condition_ignored(data: &[u8], offset: usize, noise: usize) {
    let base = data.as_ptr();

    if noise % 3 == 1 {
        if (base as usize) % 4 == 0 && offset % 4 == 0 {
            let ptr = byte_add_as_u32(base, offset);
            unsafe {
                require_align_arg0(ptr);
            }
        }
    }
}
