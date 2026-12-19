#![feature(register_tool, stmt_expr_attributes)]
#![register_tool(rapx)]

pub fn false_on_entry() -> usize {
    let mut i = 0;
    #[rapx::loops::invariant(i >= 1)]
    while i < 3 {
        i += 1;
    }
    i
}
