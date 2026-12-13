#![allow(dead_code, unnecessary_transmutes, unused_unsafe)]
use std::mem::transmute;
pub fn u8_from_bytes(x: [u8; 1]) -> u8 {
    unsafe { transmute(x) }
}
pub fn u8_to_bytes(x: u8) -> [u8; 1] {
    unsafe { transmute(x) }
}
pub fn i8_from_bytes(x: [u8; 1]) -> i8 {
    unsafe { transmute(x) }
}
pub fn i8_to_bytes(x: i8) -> [u8; 1] {
    unsafe { transmute(x) }
}
pub fn u16_from_bytes(x: [u8; 2]) -> u16 {
    unsafe { transmute(x) }
}
pub fn u16_to_bytes(x: u16) -> [u8; 2] {
    unsafe { transmute(x) }
}
pub fn i16_from_bytes(x: [u8; 2]) -> i16 {
    unsafe { transmute(x) }
}
pub fn i16_to_bytes(x: i16) -> [u8; 2] {
    unsafe { transmute(x) }
}
pub fn u32_from_bytes(x: [u8; 4]) -> u32 {
    unsafe { transmute(x) }
}
pub fn u32_to_bytes(x: u32) -> [u8; 4] {
    unsafe { transmute(x) }
}
pub fn i32_from_bytes(x: [u8; 4]) -> i32 {
    unsafe { transmute(x) }
}
pub fn i32_to_bytes(x: i32) -> [u8; 4] {
    unsafe { transmute(x) }
}
pub fn u64_from_bytes(x: [u8; 8]) -> u64 {
    unsafe { transmute(x) }
}
pub fn u64_to_bytes(x: u64) -> [u8; 8] {
    unsafe { transmute(x) }
}
pub fn i64_from_bytes(x: [u8; 8]) -> i64 {
    unsafe { transmute(x) }
}
pub fn i64_to_bytes(x: i64) -> [u8; 8] {
    unsafe { transmute(x) }
}
pub fn u128_from_bytes(x: [u8; 16]) -> u128 {
    unsafe { transmute(x) }
}
pub fn u128_to_bytes(x: u128) -> [u8; 16] {
    unsafe { transmute(x) }
}
pub fn i128_from_bytes(x: [u8; 16]) -> i128 {
    unsafe { transmute(x) }
}
pub fn i128_to_bytes(x: i128) -> [u8; 16] {
    unsafe { transmute(x) }
}
pub fn usize_from_bytes(x: [u8; size_of::<usize>()]) -> usize {
    unsafe { transmute(x) }
}
pub fn usize_to_bytes(x: usize) -> [u8; size_of::<usize>()] {
    unsafe { transmute(x) }
}
pub fn isize_from_bytes(x: [u8; size_of::<isize>()]) -> isize {
    unsafe { transmute(x) }
}
pub fn isize_to_bytes(x: isize) -> [u8; size_of::<isize>()] {
    unsafe { transmute(x) }
}
pub fn f32_from_bytes(x: [u8; 4]) -> f32 {
    unsafe { transmute(x) }
}
pub fn f32_to_bytes(x: f32) -> [u8; 4] {
    unsafe { transmute(x) }
}
pub fn f64_from_bytes(x: [u8; 8]) -> f64 {
    unsafe { transmute(x) }
}
pub fn f64_to_bytes(x: f64) -> [u8; 8] {
    unsafe { transmute(x) }
}
pub fn f32_to_u32(x: f32) -> u32 {
    unsafe { transmute(x) }
}
pub fn u32_to_f32(x: u32) -> f32 {
    unsafe { transmute(x) }
}
pub fn f64_to_u64(x: f64) -> u64 {
    unsafe { transmute(x) }
}
pub fn u64_to_f64(x: u64) -> f64 {
    unsafe { transmute(x) }
}
pub fn literal() -> u32 {
    unsafe { transmute::<f32, u32>(1.0) }
}
type Number = f64;
pub fn alias(x: Number) -> u64 {
    unsafe { transmute(x) }
}
pub fn closure(x: f32) -> u32 {
    (|| unsafe { transmute(x) })()
}
pub const CONST_BITS: u32 = unsafe { transmute::<f32, u32>(1.0) };
pub unsafe fn unsupported_bool(x: u8) -> bool {
    unsafe { transmute(x) }
}
pub unsafe fn unsupported_lifetime<'a>(x: &'a u32) -> &'static u32 {
    unsafe { transmute(x) }
}
pub fn unsupported_copy(x: f32) -> u32 {
    unsafe { std::mem::transmute_copy(&x) }
}
macro_rules! bits {
    ($x:expr) => {
        unsafe { transmute::<f32, u32>($x) }
    };
}
pub fn from_macro(x: f32) -> u32 {
    bits!(x)
}
