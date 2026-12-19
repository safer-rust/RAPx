#![feature(register_tool)]
#![register_tool(rapx)]
#![allow(dead_code)]

pub trait TinyElem {}
impl TinyElem for u8 {}
impl TinyElem for u16 {}

#[rapx::requires(ValidNum(size_of(T) * _len <= isize::MAX), kind = "precond")]
unsafe fn require_slice_layout_limit<T: TinyElem>(_len: usize) {}

// UNSOUND: downstream crates can implement the public trait for a larger type.
#[rapx::verify]
pub fn unsound_trait_bound_size_limit<T: TinyElem>(len: usize) {
    if len <= 1024 {
        unsafe {
            require_slice_layout_limit::<T>(len);
        }
    }
}

#[rapx::requires(ValidNum(1 / 0 == 0))]
unsafe fn invalid_division() {}

#[rapx::requires(ValidNum(1 % 0 == 0))]
unsafe fn invalid_remainder() {}

#[rapx::verify]
pub fn invalid_division_unknown() {
    unsafe { invalid_division(); }
}

#[rapx::verify]
pub fn invalid_remainder_unknown() {
    unsafe { invalid_remainder(); }
}
