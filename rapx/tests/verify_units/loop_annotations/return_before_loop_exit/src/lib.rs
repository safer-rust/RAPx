#![feature(register_tool, stmt_expr_attributes)]
#![register_tool(rapx)]

#[rapx::requires(ValidNum(_value == 0))]
unsafe fn require_zero(_value: usize) {}

#[rapx::verify]
pub fn return_before_loop_exit(early: bool, mut value: usize) {
    #[rapx::loops::ensures(value == 0)]
    while value > 0 {
        if early {
            unsafe { require_zero(value) };
            return;
        }
        value -= 1;
    }
    unsafe { require_zero(value) };
}
