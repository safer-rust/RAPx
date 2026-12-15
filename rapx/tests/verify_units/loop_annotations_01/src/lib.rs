#![feature(register_tool, stmt_expr_attributes, try_trait_v2)]
#![register_tool(rapx)]

pub mod checked_index;
pub mod init_guard;
pub mod reverse_index;
pub mod shift;
pub mod subtraction;
pub mod wrapping_index;

pub fn count_up_and_down(input: i32) -> i32 {
    let limit = input.max(0);
    let mut i = 0;
    #[rapx::loop_requires(i == 0)]
    #[rapx::loop_invariant(0 <= i, ValidNum(i <= limit))]
    #[rapx::loop_ensures(i == limit)]
    while i < limit {
        i += 1;
    }

    #[rapx::loop_invariant(i >= 0)]
    #[rapx::loop_ensures(i == 0)]
    loop {
        if i == 0 {
            break;
        }
        i -= 1;
    }
    i
}

pub fn invalid_operand(mut i: i32) {
    #[rapx::loop_invariant(i + 1 <= 4)]
    while i < 4 {
        i += 1;
    }
}

pub fn misplaced_annotation(i: i32) -> i32 {
    #[rapx::loop_ensures(i == 0)]
    if i == 0 { 1 } else { 0 }
}
