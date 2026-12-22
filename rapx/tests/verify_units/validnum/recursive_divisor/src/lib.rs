#![feature(register_tool)]
#![register_tool(rapx)]

const fn reduce(a: usize, b: usize) -> usize {
    if b != 0 { reduce(b, a % b) } else { a }
}

// Same name as the standard helper, but the first recursive argument is wrong.
const fn align_to_gcd(a: usize, b: usize) -> usize {
    if b == 0 { a } else { align_to_gcd(a, a % b) }
}

#[rapx::requires(ValidNum(d > 0))]
#[rapx::requires(ValidNum(a % d == 0))]
#[rapx::requires(ValidNum(b % d == 0))]
unsafe fn require_divisor(a: usize, b: usize, d: usize) {}

#[rapx::verify]
pub fn renamed<T, U>() {
    let d = const { reduce(size_of::<T>(), size_of::<U>()) };
    if size_of::<T>() != 0 {
        unsafe { require_divisor(size_of::<T>(), size_of::<U>(), d) };
    }
}

#[rapx::verify]
pub fn wrong_recursion<T, U>() {
    let d = const { align_to_gcd(size_of::<T>(), size_of::<U>()) };
    if size_of::<T>() != 0 {
        unsafe { require_divisor(size_of::<T>(), size_of::<U>(), d) };
    }
}

const fn wrong_base(a: usize, b: usize) -> usize {
    if b == 0 { b } else { wrong_base(b, a % b) }
}

#[rapx::verify]
pub fn wrong_return<T, U>() {
    let d = const { wrong_base(size_of::<T>(), size_of::<U>()) };
    if size_of::<T>() != 0 {
        unsafe { require_divisor(size_of::<T>(), size_of::<U>(), d) };
    }
}

#[rapx::requires(ValidNum(d == 0))]
unsafe fn require_zero(d: usize) {}

#[rapx::verify]
pub fn both_empty<T, U>() {
    let d = const { reduce(size_of::<T>(), size_of::<U>()) };
    if size_of::<T>() == 0 && size_of::<U>() == 0 {
        unsafe { require_zero(d) };
    }
}
