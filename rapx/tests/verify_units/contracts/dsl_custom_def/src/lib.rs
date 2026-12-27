#![feature(register_tool)]
#![register_tool(rapx)]
#![allow(dead_code)]

use safety_tags::pred as tag;

// A named contract: `p` points to `n` live, `T`-aligned, initialized elements —
// the precondition for reading a byte slice through a raw pointer.
tag!(Readable(p: Ptr, T: Ty, n: Expr = 1) -> bool {
    let a = addr(p);
    a != 0 && a % align_of(T) == 0 && Allocated(p, T, n) && Init(p, T, n)
});

#[rapx::requires(Readable(ptr, u8))]
unsafe fn read_byte(ptr: *const u8) -> u8 {
    unsafe { *ptr }
}

#[rapx::verify]
pub fn sound_read(buf: &[u8]) -> Option<u8> {
    if buf.is_empty() {
        return None;
    }
    Some(unsafe { read_byte(buf.as_ptr()) })
}

// These operations inspect the caller's allocation without creating a new one.
tag!(Covered(p: Ptr, T: Ty, n: Expr = 1) -> bool {
    let a = allocation(p);
    alive(a) && base(a) <= addr(p) && addr(p) + size_of(T) * n <= end(a)
});

#[rapx::requires(Covered(ptr, u8))]
unsafe fn require_byte(ptr: *const u8) {}

#[rapx::requires(Covered(ptr, u8, 3))]
unsafe fn require_three(ptr: *const u8) {}

#[rapx::verify]
pub fn covered_byte() {
    let buf = [0_u8; 2];
    unsafe { require_byte(buf.as_ptr()) }
}

#[rapx::verify]
pub fn short_buffer() {
    let buf = [0_u8; 2];
    unsafe { require_three(buf.as_ptr()) }
}

#[rapx::verify]
pub fn expired_storage() {
    let ptr;
    {
        let byte = 1_u8;
        ptr = &byte as *const u8;
    }
    unsafe { require_byte(ptr) }
}

#[rapx::requires(size(allocation(ptr)) >= 2)]
unsafe fn require_pair(ptr: *const i8) {}

#[rapx::verify]
pub fn unknown_extent(s: std::ffi::CString) {
    unsafe { require_pair(s.as_ptr().cast()) }
}
