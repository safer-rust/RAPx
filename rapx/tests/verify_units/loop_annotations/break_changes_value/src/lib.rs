#![feature(register_tool, stmt_expr_attributes)]
#![register_tool(rapx)]

#[rapx::requires(ValidNum(_value == 0))]
unsafe fn require_zero(_value: usize) {}

#[rapx::verify]
pub fn break_changes_value(mut rounds: usize, stop: bool) {
    let mut value = 0;
    #[rapx::loops::ensures(value <= 1)]
    while rounds > 0 {
        if stop {
            value = 1;
            break;
        }
        rounds -= 1;
    }
    unsafe { require_zero(value) };
}
