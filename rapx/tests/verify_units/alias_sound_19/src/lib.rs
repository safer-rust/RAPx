#![feature(register_tool)]
#![register_tool(rapx)]

use std::marker::PhantomData;

#[rapx::invariant(NonNull(ptr))]
#[rapx::invariant(Allocated(ptr, u32, 1))]
#[rapx::invariant(InBound(ptr, u32, 1))]
#[rapx::invariant(Align(ptr, u32))]
#[rapx::invariant(Init(ptr, u32, 1))]
pub struct ReadOnly<'a> {
    ptr: *const u32,
    owner: PhantomData<&'a u32>,
}

impl<'a> ReadOnly<'a> {
    pub fn new(value: &'a u32) -> Self {
        Self {
            ptr: value,
            owner: PhantomData,
        }
    }

    pub fn as_ptr(&self) -> *const u32 {
        self.ptr
    }

    // SOUND: as_ptr exposes only the address of the shared input. Neither
    // safe accessor can write the pointee while the returned borrow is live.
    #[rapx::verify]
    pub fn get(&self) -> &u32 {
        unsafe { &*self.ptr }
    }
}
