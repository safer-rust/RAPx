#![feature(get_disjoint_mut_helpers, register_tool)]
#![register_tool(rapx)]
#![allow(dead_code)]

use core::slice::GetDisjointMutIndex;

#[rapx::verify]
#[rapx::ensures(IndexInBound(index, len), kind = "postcond")]
pub fn guarded_index(index: &usize, len: usize) {
    assert!(index.is_in_bounds(len));
}
