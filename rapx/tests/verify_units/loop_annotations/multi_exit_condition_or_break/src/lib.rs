#![feature(register_tool, stmt_expr_attributes)]
#![register_tool(rapx)]

#[rapx::requires(ValidNum(_value == 0))]
unsafe fn require_zero(_value: usize) {}

#[rapx::verify]
pub fn condition_or_break(mut value: usize, stop: bool) {
    #[rapx::loops::invariant(value >= 0)]
    while value > 0 {
        if stop && value == 1 {
            value -= 1;
            break;
        }
        value -= 1;
    }
    unsafe { require_zero(value) };
}
