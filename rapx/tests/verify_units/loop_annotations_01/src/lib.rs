#![feature(register_tool, slice_ptr_get, stmt_expr_attributes)]
#![register_tool(rapx)]

use std::mem::MaybeUninit;

pub mod disjoint_indices;
pub mod exit_effect;
pub mod induction;
pub mod init_effect;
pub mod memory_induction;
pub mod multi_exit;
pub mod reverse_index;
pub mod shift;
pub mod subtraction;
pub mod wrapping_index;

#[rapx::verify]
pub fn initialize<const N: usize>(buf: &mut [MaybeUninit<u32>; N]) {
    // On loop exit, all N slots must contain initialized u32 values.
    #[rapx::loops::ensures(Init(buf, u32, N))]
    for slot in buf.iter_mut() {
        slot.write(42);
    }
}

pub fn count_up_and_down(input: i32) -> i32 {
    let limit = input.max(0);
    let mut i = 0;
    #[rapx::loops::requires(i == 0)]
    #[rapx::loops::invariant(0 <= i, ValidNum(i <= limit))]
    #[rapx::loops::ensures(i == limit)]
    while i < limit {
        i += 1;
    }

    #[rapx::loops::invariant(i >= 0)]
    #[rapx::loops::ensures(i == 0)]
    loop {
        if i == 0 {
            break;
        }
        i -= 1;
    }
    i
}

pub fn invalid_operand(mut i: i32) {
    #[rapx::loops::invariant(i + 1 <= 4)]
    while i < 4 {
        i += 1;
    }
}

pub fn misplaced_annotation(i: i32) -> i32 {
    #[rapx::loops::ensures(i == 0)]
    if i == 0 { 1 } else { 0 }
}
