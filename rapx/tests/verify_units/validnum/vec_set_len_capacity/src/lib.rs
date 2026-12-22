#![feature(register_tool)]
#![register_tool(rapx)]

use std::mem::ManuallyDrop;

pub trait Count {
    fn count(&self) -> usize;
}

pub struct C;

impl Count for C {
    fn count(&self) -> usize {
        5
    }
}

#[rapx::verify]
pub fn rebuild_with_set_len(c: &C) -> Vec<u32> {
    let mut v = vec![1u32, 2, 3, 4];
    v.shrink_to_fit();
    let n = c.count();
    unsafe { v.set_len(n) };
    v
}

#[rapx::verify]
pub fn set_len_at_capacity() -> Vec<u32> {
    let mut v = vec![1u32, 2, 3, 4];
    v.shrink_to_fit();
    unsafe { v.set_len(4) };
    v
}

#[rapx::verify]
pub fn rebuild_with_raw_parts(c: &C) -> Vec<u32> {
    let mut v = ManuallyDrop::new(vec![1u32, 2, 3, 4]);
    let p = v.as_mut_ptr();
    let n = c.count();
    unsafe { Vec::from_raw_parts(p, n, 4) }
}
