#![feature(register_tool, stmt_expr_attributes)]
#![register_tool(rapx)]

#[rapx::requires(ValidNum(_value <= _limit))]
unsafe fn return_checked_value(_value: usize, _limit: usize) -> usize {
    _value
}

#[rapx::verify]
pub fn check_before_loop_effect(rounds: usize, skip: bool, observed: &mut usize) {
    let mut i = 0;
    let mut value = 0;
    #[rapx::loops::invariant(value == i)]
    while i < rounds {
        i += 1;
        value += 1;
        if skip {
            *observed = 0;
            continue;
        }
        let checked = unsafe { return_checked_value(value, rounds) };
        *observed = checked;
    }
}
