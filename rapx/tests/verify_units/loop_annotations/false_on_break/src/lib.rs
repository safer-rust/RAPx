#![feature(register_tool, stmt_expr_attributes)]
#![register_tool(rapx)]

pub fn break_without_ensures(stop: bool) -> usize {
    let mut i = 0;
    #[rapx::loops::invariant(i <= 3)]
    while i < 3 {
        if stop {
            break;
        }
        i += 1;
    }
    i
}

pub fn false_on_break(stop: bool) -> usize {
    let mut i = 0;
    #[rapx::loops::invariant(i <= 3)]
    #[rapx::loops::ensures(i == 3)]
    while i < 3 {
        if stop {
            break;
        }
        i += 1;
    }
    i
}
