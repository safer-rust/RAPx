#![feature(register_tool, stmt_expr_attributes)]
#![register_tool(rapx)]

pub fn invalid_operand(mut i: i32) {
    #[rapx::loops::invariant(i * 2 <= 4)]
    while i < 4 {
        i += 1;
    }
}
