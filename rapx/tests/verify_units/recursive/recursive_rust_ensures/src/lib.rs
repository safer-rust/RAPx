#![feature(register_tool)]
#![register_tool(rapx)]
#![allow(dead_code, unused_variables)]

#[rapx::requires(ValidNum(n > 0))]
unsafe fn positive(n: usize) {}

#[inline(never)]
fn gcd_post(a: usize, b: usize, result: &usize) -> bool {
    let d = *result;
    ((d == 0) == (a == 0 && b == 0)) && (d == 0 || (a % d == 0 && b % d == 0))
}

#[inline(never)]
#[rapx::verify]
#[rapx::rust_ensures(gcd_post)]
const fn gcd(a: usize, b: usize) -> usize {
    if b != 0 { gcd(b, a % b) } else { a }
}

#[rapx::verify]
pub fn nonzero(a: usize, b: usize) {
    if a > 0 {
        unsafe { positive(gcd(a, b)) };
    }
}

#[rapx::requires(ValidNum(actual == expected))]
unsafe fn equal(actual: usize, expected: usize) {}

// Built-in templates cannot express this equality.
fn matches_parity(n: usize, result: &usize) -> bool {
    n % 2 == *result
}

#[inline(never)]
#[rapx::ensures(return <= n)]
#[rapx::rust_ensures(matches_parity)]
const fn parity(n: usize) -> usize {
    if n < 2 { n } else { parity(n - 2) }
}

#[rapx::verify]
pub fn correct(n: usize) {
    unsafe { equal(parity(n), n % 2) };
}

// The base cases satisfy this predicate, but n = 2 refutes it.
fn bad_parity(n: usize, result: &usize) -> bool {
    n % 3 == *result
}

#[inline(never)]
#[rapx::rust_ensures(bad_parity)]
const fn wrong(n: usize) -> usize {
    if n < 2 { n } else { wrong(n - 2) }
}

#[rapx::verify]
pub fn incorrect(n: usize) {
    unsafe { equal(wrong(n), n % 3) };
}

// The divisor may be zero. Excluding those inputs would hide a failed proof.
fn unguarded(n: usize, result: &usize) -> bool {
    n % *result == 0
}

#[inline(never)]
#[rapx::rust_ensures(unguarded)]
fn partial(n: usize) -> usize {
    if n < 2 { n } else { partial(n - 2) }
}

#[rapx::verify]
pub fn undefined_remainder(n: usize) {
    unsafe { equal(partial(n), n % 2) };
}

#[rapx::requires(ValidNum(n % d == 0))]
unsafe fn divides(n: usize, d: usize) {}

#[rapx::verify]
pub fn both_divisible(a: usize, b: usize) {
    let d = gcd(a, b);
    if d != 0 {
        unsafe {
            divides(a, d);
            divides(b, d);
        }
    }
}

#[rapx::verify]
#[rapx::rust_ensures(gcd_post)]
pub fn wrapped_gcd(a: usize, b: usize) -> usize {
    gcd(a, b)
}
