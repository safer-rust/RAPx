#![feature(register_tool)]
#![register_tool(rapx)]

use core::mem::MaybeUninit;

// This reads the live Vec header, including when there is no buffer.
#[rapx::verify]
pub fn header_read_inside(v: Vec<u8>) {
    let p = (&v as *const Vec<u8>).cast::<MaybeUninit<u8>>();
    unsafe { p.read() };
}
