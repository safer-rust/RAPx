#![feature(register_tool, stmt_expr_attributes)]
#![register_tool(rapx)]

pub fn count_up_and_down(input: i32) -> i32 {
    let limit = input.max(0);
    let mut i = 0;
    #[rapx::loops::entry(0 <= i, ValidNum(i <= limit))]
    #[rapx::loops::exits(i == limit)]
    while i < limit {
        i += 1;
    }

    #[rapx::loops::entry(i >= 0)]
    #[rapx::loops::exits(i == 0)]
    loop {
        if i == 0 {
            break;
        }
        i -= 1;
    }
    i
}
