#![feature(register_tool)]
#![register_tool(rapx)]
#![allow(dead_code, unused_variables)]

#[rapx::verify]
#[rapx::requires(Unwrap(value, Some))]
unsafe fn require_some(value: Option<u8>) {}

#[rapx::verify]
fn present() {
    unsafe { require_some(Some(1)) }
}

#[rapx::verify]
fn absent() {
    unsafe { require_some(None) }
}

#[rapx::verify]
#[rapx::requires(Unreachable())]
unsafe fn impossible() {}

#[rapx::verify]
fn reachable() {
    unsafe { impossible() }
}

#[rapx::verify]
#[rapx::requires(Opened(fd))]
unsafe fn needs_open(fd: i32) {}

#[rapx::verify]
fn invalid_fd() {
    unsafe { needs_open(-1) }
}

#[rapx::verify]
fn unknown_fd() {
    unsafe { needs_open(3) }
}

#[rapx::verify]
#[rapx::requires(Pinned(ptr, 'a))]
unsafe fn needs_pin<'a>(ptr: *const u8) {}

#[rapx::verify]
fn missing_pointee() {
    unsafe { needs_pin(0 as *const u8) }
}

#[rapx::verify]
fn unknown_pin(ptr: *const u8) {
    unsafe { needs_pin(ptr) }
}
