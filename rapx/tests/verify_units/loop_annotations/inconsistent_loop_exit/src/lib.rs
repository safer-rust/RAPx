#![feature(register_tool, stmt_expr_attributes)]
#![register_tool(rapx)]

// The empty body isolates the RAPx contract from any runtime safety requirement.
#[rapx::requires(ValidNum(_value == 0))]
unsafe fn require_zero(_value: usize) {}

#[rapx::verify]
pub fn inconsistent_loop_exit(rounds: usize) {
    let mut i = 0;
    #[rapx::loops::ensures(i > i)]
    while i < rounds {
        i += 1;
    }
    unsafe { require_zero(i) };
}
