#![feature(register_tool)]
#![register_tool(rapx)]

use std::marker::PhantomData;

#[rapx::invariant(Alive::<'a>(ptr))]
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

    // UNSOUND contract: 'b need not outlive 'a. Only the field is assigned,
    // so the exit invariant must be checked against next, not the old value.
    #[rapx::verify]
    pub fn replace_unbounded<'b>(&mut self, next: &'b u32) {
        self.ptr = next;
    }
}
