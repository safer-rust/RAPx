#![feature(register_tool)]
#![register_tool(rapx)]

#[rapx::requires(ValidNum(actual == expected))]
unsafe fn require_equal(actual: usize, expected: usize) {}

// The built-in templates do not express equality to a remainder.
#[inline(never)]
#[rapx::ensures(ValidNum(n % 2 == return))]
const fn parity(n: usize) -> usize {
    if n < 2 { n } else { parity(n - 2) }
}

#[rapx::verify]
pub fn annotated(n: usize) {
    unsafe { require_equal(parity(n), n % 2) };
}

#[rapx::verify]
pub fn inline_const<T>() {
    let result = const { parity(size_of::<T>()) };
    unsafe { require_equal(result, size_of::<T>() % 2) };
}

#[inline(never)]
const fn plain(n: usize) -> usize {
    if n < 2 { n } else { plain(n - 2) }
}

#[rapx::verify]
pub fn without_annotation(n: usize) {
    unsafe { require_equal(plain(n), n % 2) };
}

#[rapx::verify]
pub fn same_arguments(n: usize) {
    unsafe { require_equal(plain(n), plain(n)) };
}

#[rapx::verify]
pub fn independent_arguments(n: usize, m: usize) {
    unsafe { require_equal(plain(n), plain(m)) };
}

// Both base cases satisfy this claim, but the inductive step fails at n = 2.
#[inline(never)]
#[rapx::ensures(ValidNum(n % 3 == return))]
const fn wrong(n: usize) -> usize {
    if n < 2 { n } else { wrong(n - 2) }
}

#[rapx::verify]
pub fn invalid_annotation(n: usize) {
    unsafe { require_equal(wrong(n), n % 3) };
}
