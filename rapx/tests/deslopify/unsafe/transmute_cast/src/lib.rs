#![allow(non_upper_case_globals, dead_code)]
use std::{cell::Cell, mem::transmute};
const value: i32 = 7;
struct Guard<'a>(&'a Cell<bool>);
impl Guard<'_> {
    fn integer(&self) -> i32 {
        7
    }
    fn pointer(&self, x: &u32) -> *const u32 {
        x
    }
}
impl Drop for Guard<'_> {
    fn drop(&mut self) {
        self.0.set(true);
    }
}
pub fn temporary_integer(c: &Cell<bool>) -> (u32, bool) {
    unsafe { (transmute::<i32, u32>(Guard(c).integer()), c.get()) }
}
pub fn temporary_pointer(c: &Cell<bool>, x: &u32) -> (*const u8, bool) {
    unsafe {
        (
            transmute::<*const u32, *const u8>(Guard(c).pointer(x)),
            c.get(),
        )
    }
}
pub fn signed(x: i32) -> u32 {
    unsafe { transmute(x) }
}
pub fn unsigned(x: u64) -> i64 {
    unsafe { transmute(x) }
}
pub fn inferred() -> i64 {
    unsafe { transmute::<u64, i64>(1 << 40) }
}
pub fn pointer(x: *const u32) -> *const u8 {
    unsafe { transmute(x) }
}
pub fn mutable(x: *mut u32) -> *mut u8 {
    unsafe { transmute(x) }
}
pub fn fat(x: *const [u32]) -> *const [u8] {
    unsafe { transmute(x) }
}
pub fn pointer_integer(x: *const u8) -> usize {
    unsafe { transmute(x) }
}
pub fn float_integer(x: f32) -> i32 {
    unsafe { transmute(x) }
}
#[test]
fn equivalent() {
    for x in [i32::MIN, -1, 0, i32::MAX] {
        assert_eq!(signed(x), x as u32);
    }
    for x in [0, 1, u64::MAX] {
        assert_eq!(unsigned(x), x as i64);
    }
    assert_eq!(
        inferred(),
        (::core::convert::identity::<::core::primitive::u64>(1 << 40) as ::core::primitive::i64)
    );
    let mut x = 42u32;
    assert_eq!(pointer(&x), (&x as *const u32).cast::<u8>());
    assert_eq!(mutable(&mut x), (&mut x as *mut u32).cast::<u8>());
}

#[test]
fn replacements_preserve_temporary_lifetimes() {
    let c = Cell::new(false);
    let original = temporary_integer(&c);
    assert!(c.replace(false));
    let safe = (
        (::core::convert::identity::<::core::primitive::i32>(Guard(&c).integer())
            as ::core::primitive::u32),
        c.get(),
    );
    assert_eq!(original, (7, false));
    assert_eq!(safe, original);
    assert!(c.replace(false));
    let x = 42;
    let original = temporary_pointer(&c, &x);
    assert!(c.replace(false));
    let safe = (
        ::core::convert::identity::<*const u32>(Guard(&c).pointer(&x)).cast::<u8>(),
        c.get(),
    );
    assert_eq!(original, ((&x as *const u32).cast::<u8>(), false));
    assert_eq!(safe, original);
    assert!(c.get());
}
