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
