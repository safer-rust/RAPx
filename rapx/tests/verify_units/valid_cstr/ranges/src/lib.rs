#![feature(register_tool)]
#![register_tool(rapx)]

use std::ffi::CStr;

#[rapx::verify]
pub fn first_terminator() {
    let bytes = b"a\0b\0";
    unsafe {
        let _ = CStr::from_ptr(bytes.as_ptr().cast());
    }
}

#[rapx::verify]
pub fn interior_only() {
    unsafe {
        let _ = CStr::from_bytes_with_nul_unchecked(b"a\0b");
    }
}

#[rapx::verify]
pub fn non_utf8() {
    unsafe {
        let _ = CStr::from_bytes_with_nul_unchecked(b"\xff\0");
    }
}

#[rapx::verify]
pub fn terminator_outside() {
    let bytes = b"xok\0";
    let sub = unsafe { std::slice::from_raw_parts(bytes.as_ptr().add(1), 2) };
    unsafe {
        let _ = CStr::from_bytes_with_nul_unchecked(sub);
    }
}

#[rapx::verify]
pub fn spare_capacity() {
    let bytes = b"xok\0a\0";
    let sub = unsafe { std::slice::from_raw_parts(bytes.as_ptr().add(1), 3) };
    unsafe {
        let _ = CStr::from_bytes_with_nul_unchecked(sub);
    }
}

#[rapx::requires(ValidCString(p, 2))]
unsafe fn expect_pair(p: *const u8) {
    let _ = p;
}

#[rapx::verify]
pub fn exact_literal() {
    unsafe {
        expect_pair(b"a\0more".as_ptr());
    }
}

#[rapx::verify]
pub fn wrong_literal() {
    unsafe {
        expect_pair(b"ab\0".as_ptr());
    }
}

#[rapx::verify]
#[rapx::requires(ValidCString(p, 3, with_nul = true))]
pub unsafe fn changed_length(p: *const u8) {
    unsafe {
        expect_pair(p);
    }
}

#[rapx::verify]
#[rapx::requires(Allocated::<u8>(p, 2))]
#[rapx::requires(ValidCString(p, 2))]
pub unsafe fn overwritten(p: *mut u8) {
    unsafe {
        p.add(1).write(1);
        expect_pair(p);
    }
}

#[rapx::verify]
pub fn appends_nul() {
    let _ = unsafe { std::ffi::CString::from_vec_unchecked(vec![1, 2]) };
}

#[rapx::verify]
pub fn already_terminated() {
    let _ = unsafe { std::ffi::CString::from_vec_unchecked(vec![1, 0]) };
}

#[rapx::verify]
pub fn no_payload() {
    let _ = unsafe { std::ffi::CString::from_vec_unchecked(Vec::new()) };
}

#[rapx::requires(ValidCString(p, n, with_nul = false))]
unsafe fn payload(p: *const u8, n: usize) {
    let _ = (p, n);
}

#[rapx::verify]
#[rapx::requires(ValidCString(p, 3))]
pub unsafe fn before_terminator(p: *const u8) {
    unsafe { payload(p, 2) }
}

#[rapx::verify]
#[rapx::requires(ValidCString(p, 3))]
pub unsafe fn includes_terminator(p: *const u8) {
    unsafe { payload(p, 3) }
}

#[rapx::verify]
#[rapx::requires(ValidCString(p, 3))]
#[rapx::requires(InBound::<u8>(p, 3))]
pub unsafe fn terminated_suffix(p: *const u8) {
    unsafe { expect_pair(p.add(1)) }
}

#[rapx::verify]
pub fn empty_by_branch(p: *const u8, n: usize) {
    if n == 0 {
        unsafe { payload(p, n) }
    }
}

#[rapx::requires(ValidCString(second, 2))]
unsafe fn check_second(first: *const u8, second: *const u8) {
    let _ = (first, second);
}

#[rapx::verify]
pub fn valid_second() {
    unsafe { check_second(b"ab".as_ptr(), b"a\0".as_ptr()) }
}

#[rapx::verify]
pub fn invalid_second() {
    unsafe { check_second(b"a\0".as_ptr(), b"ab".as_ptr()) }
}
