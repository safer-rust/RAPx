#![feature(register_tool, stmt_expr_attributes)]
#![register_tool(rapx)]

pub fn invalid_operand(mut i: i32) {
    #[rapx::loops::invariant(i * 2 <= 4)]
    while i < 4 {
        i += 1;
    }
}

pub fn invalid_memory(x: *mut u8, y: *mut u8, n: usize) {
    #[rapx::loops::ensures(Swapped(x, y, n))]
    #[rapx::loops::invariant(Mem(x, 0..i) == Mem(y, 0..i)@unknown)]
    #[rapx::loops::invariant(Mem(x, 0..i) == Mem(y, i..n)@loop_entry)]
    for i in 0..n {
        std::hint::black_box((x, y, i));
    }
}
