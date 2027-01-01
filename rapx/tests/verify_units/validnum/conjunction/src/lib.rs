#![feature(register_tool)]
#![register_tool(rapx)]

#[rapx::requires(ValidNum(n > 0, n < 4, n != 3))]
unsafe fn bounded(n: usize) {
    let _ = n;
}

#[rapx::verify]
pub fn inside() {
    unsafe { bounded(2) }
}

#[rapx::verify]
pub fn below() {
    unsafe { bounded(0) }
}

#[rapx::verify]
pub fn above() {
    unsafe { bounded(4) }
}

#[rapx::verify]
pub fn excluded_by_last_condition() {
    unsafe { bounded(3) }
}

#[rapx::requires(ValidNum(n + 1 == 0))]
unsafe fn zero_after_add(n: u8) {
    let _ = n;
}

#[rapx::requires(ValidNum(n - 1 == 255))]
unsafe fn max_after_sub(n: u8) {
    let _ = n;
}

#[rapx::requires(ValidNum(n * 2 == -128))]
unsafe fn min_after_mul(n: i8) {
    let _ = n;
}

#[rapx::requires(ValidNum((n + 1) - 1 == n))]
unsafe fn round_trip(n: u8) {
    let _ = n;
}

#[rapx::verify]
pub fn add_wrap() {
    unsafe { zero_after_add(255) }
}

#[rapx::verify]
pub fn sub_wrap() {
    unsafe { max_after_sub(0) }
}

#[rapx::verify]
pub fn mul_wrap() {
    unsafe { min_after_mul(64) }
}

#[rapx::verify]
pub fn intermediate_overflow() {
    unsafe { round_trip(255) }
}

#[rapx::verify]
pub fn guarded_round_trip(n: u8) {
    if n < u8::MAX {
        unsafe { round_trip(n) }
    }
}

#[rapx::requires(ValidNum(-n == -128))]
unsafe fn negated(n: i8) {
    let _ = n;
}

#[rapx::verify]
pub fn neg_overflow() {
    unsafe { negated(i8::MIN) }
}

#[rapx::requires(ValidNum(n + 1 > n))]
unsafe fn increasing(n: u8) {
    let _ = n;
}

#[rapx::verify]
pub fn wrap_breaks_order() {
    unsafe { increasing(u8::MAX) }
}
