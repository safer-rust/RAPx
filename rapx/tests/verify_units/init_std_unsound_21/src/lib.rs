#![feature(register_tool)]
#![register_tool(rapx)]

// The allocation covers index 4, but the input guarantees only three initialized elements.
#[rapx::verify]
pub fn param_spare_read(v: Vec<u32>) -> u32 {
    assert!(v.len() == 3);
    assert!(v.capacity() >= 5);
    unsafe { core::ptr::read(v.as_ptr().add(4)) }
}
