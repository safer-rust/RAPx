#![feature(register_tool, stmt_expr_attributes)]
#![register_tool(rapx)]

#[rapx::requires(ValidNum(_value == 0))]
unsafe fn require_zero(_value: usize) {}

#[rapx::verify]
pub fn checkpoint_before_break(stop: bool, mut rounds: usize) -> usize {
    let mut value = 0;
    #[rapx::loops::ensures(value == 0)]
    while rounds > 0 {
        if stop {
            value = 1;
            unsafe { require_zero(value) };
            value = 0;
            break;
        }
        rounds -= 1;
    }
    value
}
