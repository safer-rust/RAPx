use std::ptr;
pub fn owned(mut x: u32, v: u32) -> u32 { unsafe { ptr::write(&mut x, v) }; x }
pub fn borrowed<T: Copy>(x: &mut T, v: T) { unsafe { ptr::write(x, v) } }
pub fn unaligned(x: &mut u32, v: u32) { unsafe { ptr::write_unaligned(x, v) } }
pub fn noncopy(x: &mut String, v: String) { unsafe { ptr::write(x, v) } }
pub unsafe fn raw(x: *mut u32, v: u32) { unsafe { ptr::write(x, v) } }
pub fn reads_destination(mut x: u32) { unsafe { ptr::write(&mut x, x) } }
pub fn effectful(x: &mut u32, f: impl FnOnce() -> u32) { unsafe { ptr::write(x, f()) } }
#[test]
fn equivalent() { for v in [0, 7, u32::MAX] { assert_eq!(owned(1, v), v); let mut x=1; borrowed(&mut x,v); assert_eq!(x,v); unaligned(&mut x,1); assert_eq!(x,1); } }
