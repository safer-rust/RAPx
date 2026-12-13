#![allow(dead_code)]
use std::ptr;
pub fn copied(x: &u32) -> u32 {
    unsafe { ptr::read(x) }
}
pub fn generic<T: Copy>(x: &T) -> T {
    unsafe { ptr::read(x) }
}
pub unsafe fn noncopy(x: &String) -> String {
    unsafe { ptr::read(x) }
}
pub unsafe fn raw(p: *const u32) -> u32 {
    unsafe { ptr::read(p) }
}
pub fn cast(x: &u32) -> u32 {
    unsafe { ptr::read(x as *const u32) }
}
#[test]
fn read_preserves_copy_values() {
    for x in [0, 7, u32::MAX] {
        assert_eq!(copied(&x), *(&x));
    }
    assert_eq!(generic(&(7, 9)), (7, 9));
}
