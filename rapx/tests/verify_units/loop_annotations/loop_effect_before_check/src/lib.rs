#![feature(register_tool, stmt_expr_attributes)]
#![register_tool(rapx)]

#[rapx::requires(ValidNum(_value <= _limit))]
unsafe fn require_at_most(_value: usize, _limit: usize) {}

#[rapx::verify]
pub fn loop_effect_before_check(rounds: usize, observed: &usize) {
    let mut i = 0;
    #[rapx::loops::invariant(i <= rounds)]
    while i < rounds {
        i += 1;
        let value = *observed;
        unsafe { require_at_most(value, rounds) };
    }
}
