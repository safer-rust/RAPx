#![feature(register_tool)]
#![register_tool(rapx)]
#![allow(unused)]

#[rapx::invariant(Align::<T>(ptr))]
#[rapx::invariant(InBound::<T>(ptr, len))]
#[rapx::invariant(Init::<T>(ptr, len))]
struct Wrapper<T> {
    ptr: *const T,
    len: usize,
}

impl<T> Wrapper<T> {
    #[rapx::verify]
    #[rapx::requires(Align::<T>(ptr), kind = "precond")]
    #[rapx::requires(InBound::<T>(ptr, len), kind = "precond")]
    #[rapx::requires(Init::<T>(ptr, len), kind = "precond")]
    unsafe fn new(ptr: *const T, len: usize) -> Self {
        Self { ptr, len }
    }

    #[rapx::verify]
    #[rapx::requires(InBound::<T>(self.ptr, len), kind = "precond")]
    #[rapx::requires(Init::<T>(self.ptr, len), kind = "precond")]
    unsafe fn set_len(&mut self, len: usize) {
        self.len = len;
    }

    #[rapx::verify]
    fn read(&self) -> Option<u32> {
        let ptr = self.ptr;

        if self.len == 0 {
            return None;
        }

        if (ptr as usize) % std::mem::align_of::<u32>() == 0 {
            unsafe {
                let p = ptr as *const u32;
                Some(p.read())
            }
        } else {
            None
        }
    }

    #[rapx::verify]
    #[rapx::requires(Align::<u32>(self.ptr), kind = "precond")]
    #[rapx::requires(InBound::<u32>(self.ptr, 1), kind = "precond")]
    #[rapx::requires(Init::<u32>(self.ptr), kind = "precond")]
    unsafe fn read_unchecked(&self) -> u32 {
        let ptr = self.ptr;

        unsafe {
            let p = ptr as *const u32;
            p.read()
        }
    }
}
