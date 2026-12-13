use std::ptr;
pub fn copied(x: &u32) -> u32 { unsafe { ptr::read_unaligned(x) } }
pub fn generic<T: Copy>(x: &T) -> T { unsafe { ptr::read_unaligned(x) } }
pub unsafe fn raw(x: *const u32) -> u32 { unsafe { ptr::read_unaligned(x) } }
pub unsafe fn noncopy(x: &String) -> String { unsafe { ptr::read_unaligned(x) } }
#[test]
fn equivalent() { for x in [0, 7, u32::MAX] { assert_eq!(copied(&x), x); } }
