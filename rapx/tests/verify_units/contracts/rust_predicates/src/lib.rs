#![feature(register_tool)]
#![register_tool(rapx)]
#![allow(dead_code)]

fn small(n: u32) -> bool {
    n <= 100
}

fn grows(n: u32, result: &u32) -> bool {
    *result > n
}

#[rapx::verify]
#[rapx::rust_requires(small)]
#[rapx::rust_ensures(grows)]
pub fn increment(n: u32) -> u32 {
    n + 1
}

#[rapx::verify]
#[rapx::rust_ensures(grows)]
pub fn wrapping_increment(n: u32) -> u32 {
    n + 1
}

#[rapx::verify]
pub fn valid_call() -> u32 {
    increment(100)
}

#[rapx::verify]
pub fn invalid_call() -> u32 {
    increment(101)
}

#[inline(never)]
fn valid_index(index: usize, len: usize) -> bool {
    index < len
}

fn in_bounds(index: &usize, len: usize, result: &bool) -> bool {
    !*result || valid_index(*index, len)
}

#[rapx::verify]
#[rapx::requires(len > 0)]
#[rapx::rust_ensures(in_bounds)]
pub fn is_in_bounds(index: &usize, len: usize) -> bool {
    *index <= len - 1
}

fn wrong_type(n: u8) -> bool {
    n != 0
}

#[rapx::verify]
#[rapx::rust_ensures(wrong_type)]
pub fn bad_signature(n: u32) -> u32 {
    n
}

#[rapx::verify]
#[rapx::rust_ensures(in_bounds)]
pub fn off_by_one(index: &usize, len: usize) -> bool {
    *index <= len
}

fn partial(n: u32) -> bool {
    100 / n > 2
}

#[rapx::verify]
#[rapx::rust_requires(partial)]
#[rapx::rust_ensures(grows)]
pub fn partial_precondition(n: u32) -> u32 {
    n + 1
}

fn unchanged(n: u32, result: &u32) -> bool {
    *result == n
}

#[rapx::verify]
#[rapx::rust_ensures(unchanged)]
pub fn overwritten_input(mut n: u32) -> u32 {
    n = n + 1;
    n
}

#[rapx::verify]
#[rapx::rust_ensures(unchanged)]
pub fn saved_input(mut n: u32) -> u32 {
    let original = n;
    n = n + 1;
    if n == 0 { u32::MAX } else { original }
}

#[inline(always)]
#[rapx::rust_requires(small)]
fn identity(n: u32) -> u32 {
    n
}

#[rapx::verify]
pub fn discarded_result() {
    let _ = identity(101);
}

fn needs_proof(n: u32, result: &u32) -> bool {
    identity(n) == *result
}

#[rapx::verify]
#[rapx::rust_ensures(needs_proof)]
pub fn unchecked_helper(n: u32) -> u32 {
    n
}

fn may_panic(n: u32, result: &u32) -> bool {
    assert!(n != 0);
    *result == n
}

#[rapx::verify]
#[rapx::rust_ensures(may_panic)]
pub fn panicking_predicate(n: u32) -> u32 {
    n
}

static mut COUNTER: u32 = 0;

fn writes_global(n: u32, result: &u32) -> bool {
    unsafe { COUNTER = n };
    *result == n
}

#[rapx::verify]
#[rapx::rust_ensures(writes_global)]
pub fn impure_predicate(n: u32) -> u32 {
    n
}

#[inline(never)]
#[rapx::rust_ensures(grows)]
fn false_claim(n: u32) -> u32 {
    n
}

#[rapx::verify]
#[rapx::rust_ensures(grows)]
pub fn unproved_callee(n: u32) -> u32 {
    false_claim(n)
}

fn ordered(low: u32, high: u32, strict: bool) -> bool {
    if strict { low < high } else { low <= high }
}

#[rapx::rust_requires(ordered)]
fn distance(low: u32, high: u32, strict: bool) -> u32 {
    high - low
}

#[rapx::verify]
pub fn reordered_arguments(high: u32, low: u32) -> u32 {
    if low <= high {
        distance(low, high, false)
    } else {
        0
    }
}

#[rapx::verify]
pub fn strict_equal(n: u32) -> u32 {
    distance(n, n, true)
}
