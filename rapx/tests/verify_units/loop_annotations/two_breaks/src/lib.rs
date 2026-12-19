#![feature(register_tool, stmt_expr_attributes)]
#![register_tool(rapx)]

#[rapx::requires(ValidNum(_value == 0))]
unsafe fn require_zero(_value: usize) {}

#[rapx::verify]
pub fn two_breaks(stop: bool) {
    let mut value = 2;
    #[rapx::loops::ensures(value == 0)]
    loop {
        if stop {
            value = 0;
            break;
        }
        value -= 1;
        if value == 0 {
            break;
        }
    }
    unsafe { require_zero(value) };
}
