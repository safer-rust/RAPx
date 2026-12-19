#![feature(register_tool, stmt_expr_attributes)]
#![register_tool(rapx)]

#[rapx::requires(ValidNum(_value <= _limit))]
unsafe fn require_at_most(_value: usize, _limit: usize) {}

#[rapx::verify]
pub fn check_inside_loop(rounds: usize, start_at_end: bool) {
    let mut i = if start_at_end { rounds } else { 0 };
    let mut value = i;
    #[rapx::loops::invariant(value == i)]
    #[rapx::loops::ensures(i == rounds)]
    while i < rounds {
        i += 1;
        value += 1;
        unsafe { require_at_most(value, rounds) };
    }
    unsafe { require_at_most(rounds, i) };
}
