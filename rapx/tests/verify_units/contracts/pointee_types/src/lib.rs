#![feature(register_tool)]
#![register_tool(rapx)]
#![allow(unused)]

#[rapx::requires(Align(p))]
unsafe fn check_align(p: *const u32) {}

#[rapx::requires(Align(p, u32))]
unsafe fn check_explicit(p: *const u8) {}

#[rapx::requires(Allocated(p, _, 2))]
unsafe fn check_two(p: *const u32) {}

#[rapx::requires(ValidPtr(p))]
unsafe fn check_zst(p: *const ()) {}

#[rapx::verify]
unsafe fn bad_target(x: usize) {
    unsafe { check_bad(x) }
}

#[rapx::requires(Align(x))]
unsafe fn check_bad(x: usize) {}

#[rapx::verify]
fn implicit_alignment() {
    let x = 0u32;
    unsafe { check_align((&raw const x).byte_add(1)) }
}

#[rapx::verify]
fn explicit_alignment() {
    let x = 0u32;
    unsafe { check_explicit((&raw const x).cast::<u8>().add(1)) }
}

#[rapx::verify]
fn too_short() {
    let x = 0u32;
    unsafe { check_two(&x) }
}

#[rapx::verify]
fn zst() {
    unsafe { check_zst(std::ptr::NonNull::dangling().as_ptr()) }
}

#[rapx::verify]
#[rapx::requires(Align(value))]
unsafe fn reference(value: &u32) {
    unsafe { check_align(value) }
}

#[rapx::requires(Ptr2Ref(p))]
unsafe fn as_ref(p: *const u32) {}

#[rapx::requires(Ptr2RefUninit(p))]
unsafe fn as_uninit(p: *const u32) {}

#[rapx::requires(Drop(p))]
unsafe fn drop_value(p: *mut u32) {}

#[rapx::verify]
fn compound_types() {
    let mut value = 0u32;
    unsafe {
        as_ref(&raw const value);
        as_uninit(&raw const value);
        drop_value(&raw mut value);
    }
}
