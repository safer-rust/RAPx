#![feature(register_tool, stmt_expr_attributes)]
#![register_tool(rapx)]

#[rapx::requires(ValidNum(_value <= _limit))]
unsafe fn require_at_most(_value: usize, _limit: usize) {}

#[rapx::verify]
pub fn exact_loop_exit(rounds: usize) {
    let mut i = 0;
    #[rapx::loops::invariant(i <= rounds)]
    #[rapx::loops::ensures(i == rounds)]
    while i < rounds {
        i += 1;
    }
    unsafe { require_at_most(rounds, i) };
}
