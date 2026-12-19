#![feature(register_tool)]
#![register_tool(rapx)]

// Dropping the input owner releases the same buffer returned by as_ptr.
#[rapx::verify]
pub fn input_drop_read(v: Vec<u32>) -> u32 {
    assert!(!v.is_empty());
    let p = v.as_ptr();
    drop(v);
    unsafe { p.read() }
}
