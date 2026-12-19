#![feature(register_tool, stmt_expr_attributes)]
#![register_tool(rapx)]

pub fn malformed_contract(mut i: usize) -> usize {
    #[rapx::loops::invariant(i + 1 <= 4)]
    while i < 3 {
        i += 1;
    }
    i
}
