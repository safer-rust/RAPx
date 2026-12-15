#![feature(register_tool)]
#![register_tool(rapx)]

use std::marker::PhantomData;

#[rapx::invariant(NonNull(ptr))]
#[rapx::invariant(Allocated(ptr, u32, 2))]
#[rapx::invariant(InBound(ptr, u32, 2))]
#[rapx::invariant(Align(ptr, u32))]
#[rapx::invariant(Init(ptr, u32, 2))]
pub struct Pair<'a> {
    ptr: *mut u32,
    owner: PhantomData<&'a mut [u32; 2]>,
}

impl<'a> Pair<'a> {
    pub fn new(values: &'a mut [u32; 2]) -> Self {
        Self {
            ptr: values.as_mut_ptr(),
            owner: PhantomData,
        }
    }

    // SOUND: first borrows bytes [0, 4). The only writer uses [4, 8).
    #[rapx::verify]
    pub fn first(&self) -> &u32 {
        unsafe { &*self.ptr }
    }

    pub fn set_second(&self, value: u32) {
        // new retains the exclusive borrow of both elements for this lifetime.
        unsafe { *self.ptr.add(1) = value };
    }
}

// Example caller. The verification target is first, which must account for
// set_second even when the caller is outside this crate.
pub fn read_across_write(data: &mut [u32; 2], value: u32) -> u32 {
    let pair = Pair::new(data);
    let first = pair.first();
    pair.set_second(value);
    *first
}
