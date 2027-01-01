#![feature(register_tool)]
#![register_tool(rapx)]
#![allow(unused_variables)]

#[rapx::requires(ValidNum(x / 2 == -1, x % 2 == -1))]
unsafe fn signed_ops(x: i8) {}

#[rapx::requires(ValidNum(x % 2 == 1))]
unsafe fn positive_rem(x: i8) {}

#[rapx::requires(ValidNum(!x == 255))]
unsafe fn flip(x: u8) {}

#[rapx::requires(ValidNum(x == 0 || 8 / x <= 8))]
unsafe fn guarded(x: u8) {}

#[rapx::requires(ValidNum(x == 0))]
unsafe fn zero(x: u8) {}

#[rapx::verify]
pub fn signed_div_rem() {
    unsafe { signed_ops(-3) }
}

#[rapx::verify]
pub fn wrong_remainder() {
    unsafe { positive_rem(-3) }
}

#[rapx::verify]
pub fn bitnot() {
    unsafe { flip(0) }
}

#[rapx::verify]
pub fn short_circuit(x: u8) {
    unsafe { guarded(x) }
}

// The only solution is 255. Treating the sum as unbounded would make
// the premise impossible and prove zero(x) vacuously.
#[rapx::verify]
#[rapx::requires(ValidNum(x + 1 == 0))]
pub unsafe fn assume_wrap(x: u8) {
    unsafe { zero(x) }
}
