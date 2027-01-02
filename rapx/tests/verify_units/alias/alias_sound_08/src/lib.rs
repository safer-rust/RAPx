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
pub struct ReadOnlySlot<'a> {
    ptr: *const u32,
    _marker: PhantomData<&'a u32>,
}

impl<'a> ReadOnlySlot<'a> {
    pub fn new(value: &'a u32) -> Self {
        Self {
            ptr: value,
            _marker: PhantomData,
        }
    }

    // SOUND: the returned shared view is read-only and the struct exposes no writer.
    #[rapx::verify]
    pub fn as_slice(&self) -> &[u32] {
        unsafe { std::slice::from_raw_parts(self.ptr, 1) }
    }
}