#![feature(register_tool)]
#![register_tool(rapx)]
#![allow(dead_code)]

use std::marker::PhantomData;

#[rapx::invariant(NonNull(ptr))]
#[rapx::invariant(Allocated::<u32>(ptr, 1))]
#[rapx::invariant(InBound::<u32>(ptr, 1))]
#[rapx::invariant(Align::<u32>(ptr))]
#[rapx::invariant(Init::<u32>(ptr, 1))]
#[rapx::invariant(Alive::<'a>(ptr))]
pub struct PrivateSlot<'a> {
    ptr: *mut u32,
    _marker: PhantomData<&'a mut u32>,
}

impl<'a> PrivateSlot<'a> {
    pub fn new(value: &'a mut u32) -> Self {
        Self {
            ptr: value,
            _marker: PhantomData,
        }
    }

    // SOUND: a &mut self returns a unique view through the private raw field.
    #[rapx::verify]
    pub fn as_slice_mut(&mut self) -> &mut [u32] {
        unsafe { std::slice::from_raw_parts_mut(self.ptr, 1) }
    }
}
