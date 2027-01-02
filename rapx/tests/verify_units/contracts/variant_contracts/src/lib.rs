#![feature(register_tool)]
#![register_tool(rapx)]
#![allow(dead_code, unused_variables)]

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

#[rapx::requires(Unreachable())]
unsafe fn impossible() {}

#[rapx::verify]
fn reachable() {
    unsafe { impossible() }
}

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

#[rapx::requires(any(Size::<T>(1): Option, Unreachable()))]
unsafe fn one_byte<T>() {}

#[rapx::verify]
fn met_option() {
    unsafe { one_byte::<u8>() }
}

#[rapx::verify]
fn unmet_option() {
    unsafe { one_byte::<u16>() }
}

#[rapx::hazard(ValidString(bytes))]
unsafe fn exposes_bytes(bytes: &mut [u8]) {}

#[rapx::verify]
fn mutation_hazard() {
    unsafe { exposes_bytes(&mut [b'a']) }
}

#[rapx::requires(any(Size::<T>(0): Option, Trait::<T>(Copy): Option))]
unsafe fn zero_or_copy<T>() {}

struct Empty;

#[rapx::verify]
fn size_suffices() {
    unsafe { zero_or_copy::<Empty>() }
}

#[rapx::verify]
fn copy_suffices() {
    unsafe { zero_or_copy::<u32>() }
}

#[rapx::verify]
fn neither_suffices() {
    unsafe { zero_or_copy::<String>() }
}

#[rapx::requires::any(Null(p), (Align(p), ValidPtr(p)))]
unsafe fn accept_nullable(p: *const u8) {}

#[rapx::verify]
#[rapx::ensures(any(Null(return), (Align(return), ValidPtr(return))))]
fn nullable_result() -> *const u8 {
    let ptr = std::ptr::null();
    unsafe { accept_nullable(ptr) };
    ptr
}

#[rapx::verify]
#[rapx::ensures(NonNull(return.unwrap_if_ok()))]
fn result_error() -> Result<*const u8, u8> {
    Err(1)
}

#[rapx::verify]
#[rapx::ensures(NonNull(return.unwrap_if_ok()))]
fn result_null() -> Result<*const u8, u8> {
    Ok(std::ptr::null())
}

#[rapx::verify]
#[rapx::ensures(NonNull(return.unwrap_if_some()))]
fn option_none() -> Option<*const u8> {
    None
}

#[rapx::verify]
#[rapx::ensures(NonNull(return.unwrap_if_some()))]
fn option_null() -> Option<*const u8> {
    Some(std::ptr::null())
}

#[rapx::verify]
#[rapx::ensures(NonNull(p) if return.is_ok())]
fn guarded_error(p: *const u8) -> Result<*const u8, u8> {
    Err(1)
}

#[rapx::verify]
#[rapx::ensures(NonNull(p) if return.is_some())]
fn guarded_some_null(p: *const u8) -> Option<*const u8> {
    Some(std::ptr::null())
}

#[rapx::verify]
#[rapx::ensures(NonNull(p) if return.is_none())]
fn guarded_none(p: *const u8) -> Option<u8> {
    None
}

#[rapx::verify]
#[rapx::ensures(NonNull(p) if return.is_err())]
fn guarded_ok(p: *const u8) -> Result<u8, u8> {
    Ok(1)
}

#[rapx::verify]
#[rapx::ensures(NonNull(return) if x.is_some())]
fn guarded_input(x: Option<u8>) -> *const u8 {
    if x.is_some() { &1 } else { std::ptr::null() }
}

struct Holder {
    result: Result<u8, u8>,
}

#[rapx::verify]
#[rapx::ensures(NonNull(return) if x.result.is_err())]
fn guarded_field(x: Holder) -> *const u8 {
    if x.result.is_err() {
        &1
    } else {
        std::ptr::null()
    }
}
