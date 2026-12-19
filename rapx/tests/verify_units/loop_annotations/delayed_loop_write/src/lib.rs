#![feature(register_tool, stmt_expr_attributes)]
#![register_tool(rapx)]

// The empty body isolates the RAPx contract from any runtime safety requirement.
#[rapx::requires(ValidNum(_value == 0))]
unsafe fn require_zero(_value: usize) {}

#[rapx::verify]
pub fn delayed_loop_write(rounds: usize) -> usize {
    let mut i = 0;
    let mut value = 0;
    // Both annotations hold, and 13 rounds change `value` to 1 before the call.
    #[rapx::loops::invariant(i <= rounds)]
    #[rapx::loops::ensures(i == rounds, value <= 1)]
    while i < rounds {
        if i == 12 {
            value = 1;
        }
        i += 1;
    }
    unsafe { require_zero(value) };
    value
}
