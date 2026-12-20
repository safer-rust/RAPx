#![feature(register_tool, stmt_expr_attributes)]
#![register_tool(rapx)]

pub fn misplaced_annotation(i: i32) -> i32 {
    #[rapx::loops::invariant(i == 0)]
    if i == 0 { 1 } else { 0 }
}
