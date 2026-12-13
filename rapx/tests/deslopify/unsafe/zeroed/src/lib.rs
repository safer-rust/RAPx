#![allow(dead_code)]
use std::mem;
pub fn integer() -> u32 {
    unsafe { mem::zeroed() }
}
pub fn float() -> f64 {
    unsafe { mem::zeroed() }
}
pub fn boolean() -> bool {
    unsafe { mem::zeroed() }
}
pub fn character() -> char {
    unsafe { mem::zeroed() }
}
pub fn bytes() -> [u8; 4] {
    unsafe { mem::zeroed() }
}
pub fn nested() -> [[u16; 2]; 3] {
    unsafe { mem::zeroed() }
}
#[repr(C)]
pub struct Record {
    value: u32,
}
pub fn record() -> Record {
    unsafe { mem::zeroed() }
}
pub fn pointer() -> *const u8 {
    unsafe { mem::zeroed() }
}
pub unsafe fn generic<T>() -> T {
    unsafe { mem::zeroed() }
}
#[test]
fn known_zero_values() {
    assert_eq!(integer(), 0u32);
    assert_eq!(float().to_bits(), 0.0f64.to_bits());
    assert_eq!(boolean(), false);
    assert_eq!(character(), '\0');
    assert_eq!(bytes(), [0u8; 4]);
    assert_eq!(nested(), [[0u16; 2]; 3]);
}
