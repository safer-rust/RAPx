#![feature(register_tool)]
#![register_tool(rapx)]
#![allow(dead_code, unused_assignments)]

#[rapx::requires(Align::<u32>(_ptr), kind = "precond")]
unsafe fn require_align(_ptr: *const u32) {}

pub trait Call {
    fn call(&self, data: &[u32]);
}

pub mod a {
    // The method prints as `<a::S as Call>::call`.
    pub struct S;
    impl super::Call for S {
        #[rapx::verify]
        fn call(&self, data: &[u32]) {
            unsafe {
                super::require_align(data.as_ptr());
            }
        }
    }

    #[rapx::verify]
    pub fn f(data: &[u32]) {
        let ptr = data.as_ptr();
        unsafe {
            super::require_align(ptr);
        }
    }
}

pub mod b {
    // An implicit empty invariant alone must not select this function in scan mode.
    pub fn sum(data: &[u32]) -> u32 {
        let mut total = 0u32;
        for &value in data {
            total = total.wrapping_add(value);
        }
        total
    }

    pub struct S;
    impl super::Call for S {
        #[rapx::verify]
        fn call(&self, data: &[u32]) {
            unsafe {
                super::require_align(data.as_ptr());
            }
        }
    }

    #[rapx::verify]
    pub fn g(data: &[u32]) {
        let ptr = data.as_ptr();
        unsafe {
            super::require_align(ptr);
        }
    }
}

pub mod c {
    #[rapx::verify]
    pub fn h(data: &[u32]) {
        let ptr = data.as_ptr();
        unsafe {
            super::require_align(ptr);
        }
    }
}
