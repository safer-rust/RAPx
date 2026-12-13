#![allow(dead_code)]
use std::ptr;
pub fn owned(mut a: String, mut b: String) -> (String, String) {
    unsafe { ptr::swap(&mut a, &mut b) };
    (a, b)
}
pub fn borrowed(a: &mut u32, b: &mut u32) {
    unsafe { ptr::swap(a, b) }
}
pub fn same_local(mut x: u32) {
    unsafe { ptr::swap(&mut x, &mut x) }
}
pub fn indexed(mut x: [u32; 2]) {
    unsafe { ptr::swap(&mut x[0], &mut x[1]) }
}
pub unsafe fn raw(a: *mut u32, b: *mut u32) {
    unsafe { ptr::swap(a, b) }
}
#[test]
fn swap_preserves_values() {
    assert_eq!(owned("a".into(), "b".into()), ("b".into(), "a".into()));
    let (mut a, mut b) = (7, 9);
    let (mut c, mut d) = (a, b);
    borrowed(&mut a, &mut b);
    std::mem::swap(&mut c, &mut d);
    assert_eq!((a, b), (c, d));
}
