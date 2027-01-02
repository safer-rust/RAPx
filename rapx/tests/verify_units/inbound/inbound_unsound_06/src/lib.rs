#![feature(register_tool)]
#![register_tool(rapx)]
#![allow(dead_code)]

#[rapx::requires(InBound::<u32>(_ptr, 1), kind = "precond")]
unsafe fn require_scc_inbound(_ptr: *const u32) {}

// The final iteration checks a one-past pointer.
#[rapx::verify]
pub fn unsound_scc_off_by_one(data: &[u32]) {
    let ptr = data.as_ptr();
    let mut i = 0usize;
    while i < data.len() {
        let current = ptr.wrapping_add(i + 1);
        unsafe {
            require_scc_inbound(current);
        }
        i += 1;
    }
}

// The length guard delays the failing iteration until at least ten elements.
#[rapx::verify]
pub fn unsound_len_guard_off_by_one(data: &[u32]) {
    let len = data.len();
    if len < 10 {
        return;
    }
    let ptr = data.as_ptr();
    let mut i = 0usize;
    while i < len {
        let current = ptr.wrapping_add(i + 1);
        unsafe {
            require_scc_inbound(current);
        }
        i += 1;
    }
}

// Unlike wrapping_add, add also checks the offset itself.
#[rapx::verify]
pub fn unsound_ptr_add_off_by_one(data: &[u32]) {
    let ptr = data.as_ptr();
    let mut i = 0usize;
    while i < data.len() {
        let current = unsafe { ptr.add(i + 1) };
        unsafe {
            require_scc_inbound(current);
        }
        i += 1;
    }
}
