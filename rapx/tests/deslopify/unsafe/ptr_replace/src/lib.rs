#![allow(dead_code)]
use std::ptr;
pub fn owned(mut x: String, v: String) -> (String, String) {
    let old = unsafe { ptr::replace(&mut x, v) };
    (old, x)
}
pub fn borrowed(x: &mut u32, v: u32) -> u32 {
    unsafe { ptr::replace(x, v) }
}
pub unsafe fn raw(p: *mut u32, v: u32) -> u32 {
    unsafe { ptr::replace(p, v) }
}
pub fn reads_destination(mut x: u32) -> u32 {
    unsafe { ptr::replace(&mut x, x) }
}
fn next(x: &u32) -> u32 {
    *x + 1
}
pub fn complex_value(mut x: u32) -> u32 {
    unsafe { ptr::replace(&mut x, next(&x)) }
}
#[test]
fn replacement_retains_old_and_new_values() {
    assert_eq!(
        owned("old".into(), "new".into()),
        ("old".into(), "new".into())
    );
    let mut x = 7;
    let mut safe = 7;
    assert_eq!(borrowed(&mut x, 9), std::mem::replace(&mut safe, 9));
    assert_eq!(x, safe);
}
