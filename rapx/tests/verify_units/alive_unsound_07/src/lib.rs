#![feature(register_tool)]
#![register_tool(rapx)]

use std::marker::PhantomData;

#[rapx::invariant(Alive(ptr, 'a))]
pub struct Slot<'a> {
    ptr: *const u32,
    marker: PhantomData<&'a u32>,
}

impl<'a> Slot<'a> {
    pub fn new(value: &'a u32) -> Self {
        Self {
            ptr: value,
            marker: PhantomData,
        }
    }

    // SOUND: the replacement lives for the region named by the invariant.
    #[rapx::verify]
    pub fn replace_bounded(&mut self, next: &'a u32) {
        self.ptr = next;
    }

    // UNSOUND contract: 'b need not outlive 'a. Only the field is assigned,
    // so the exit invariant must be checked against next, not the old value.
    #[rapx::verify]
    pub fn replace_unbounded<'b>(&mut self, next: &'b u32) {
        self.ptr = next;
    }
}
