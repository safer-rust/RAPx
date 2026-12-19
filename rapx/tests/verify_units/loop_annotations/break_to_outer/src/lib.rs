#![feature(register_tool, stmt_expr_attributes)]
#![register_tool(rapx)]

#[rapx::requires(ValidNum(_value == 0))]
unsafe fn require_zero(_value: usize) {}

#[rapx::verify]
pub fn break_to_outer(mut rounds: usize, stop: bool) {
    let mut value = 1;
    'outer: while rounds > 0 {
        #[rapx::loops::ensures(value == 0)]
        while value > 0 {
            if stop {
                break 'outer;
            }
            value -= 1;
        }
        rounds -= 1;
    }
    unsafe { require_zero(value) };
}
