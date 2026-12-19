#![feature(register_tool, stmt_expr_attributes)]
#![register_tool(rapx)]

#[rapx::requires(ValidNum(i <= 3))]
pub fn condition_or_break(mut i: usize, finish_early: bool) -> usize {
    #[rapx::loops::requires(i <= 3)]
    #[rapx::loops::invariant(i <= 3)]
    #[rapx::loops::ensures(i == 3)]
    while i < 3 {
        if finish_early {
            i = 3;
            break;
        }
        i += 1;
    }
    i
}
