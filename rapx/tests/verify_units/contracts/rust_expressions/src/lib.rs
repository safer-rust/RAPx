#![feature(register_tool)]
#![register_tool(rapx)]

use rapx_contracts::{ensures, requires};

#[rapx::verify]
#[requires(n < u8::MAX)]
#[ensures(|result| *result > n)]
#[ensures(|result| *result == n + 1)]
pub fn advance(mut n: u8) -> u8 {
    n += 1;
    n
}

#[rapx::verify]
#[ensures(|result| *result > n)]
pub fn overflow(n: u8) -> u8 {
    n + 1
}

#[rapx::verify]
#[ensures(|result| *result == n + 1)]
pub fn wraps(n: u8) -> u8 {
    n + 1
}

#[rapx::verify]
pub fn allowed() -> u8 {
    advance(254)
}

#[rapx::verify]
pub fn forbidden() -> u8 {
    advance(255)
}

#[rapx::verify]
#[requires(len > 0)]
#[ensures(|result| !*result || *index < len)]
pub fn is_in_bounds(index: &usize, len: usize) -> bool {
    *index <= len - 1
}

#[rapx::verify]
#[ensures(|result| *result > n)]
#[ensures(|result| *result == n)]
pub fn contradictory(n: u8) -> u8 {
    n
}

#[rapx::verify]
#[requires(100 / n > 1)]
pub fn partial(n: u8) -> u8 {
    n
}

#[requires(n > 0)]
#[requires(n < 10)]
fn single_digit(n: u8) -> u8 {
    n
}

#[rapx::verify]
pub fn below_range() -> u8 {
    single_digit(0)
}

#[rapx::verify]
pub fn above_range() -> u8 {
    single_digit(10)
}
