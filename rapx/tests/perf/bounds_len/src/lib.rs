#![allow(dead_code)]
#![allow(unused_variables)]
#![feature(register_tool, stmt_expr_attributes)]
#![register_tool(rapx)]

fn foo(mut a: Vec<i32>) {
    for i in 0..a.len() {
        a[i] = a[i] + 1;
    }
}

fn foo1(input: &[u8]) {
    let mut index = 0;
    let len = input.len();
    while index < len {
        let b = input[index];
        index += 1;
    }
}

pub fn proved_loop_exit(skip: bool, data: &[u8; 1]) -> u8 {
    let mut i = if skip { 80 } else { 0 };
    #[rapx::loops::invariant(i <= 80)]
    #[rapx::loops::ensures(i == 80)]
    while i < 80 {
        i += 1;
    }
    data[i - 80]
}

pub fn unannotated_loop_exit(skip: bool, data: &[u8; 1]) -> u8 {
    let mut i = if skip { 80 } else { 0 };
    while i < 80 {
        i += 1;
    }
    data[i - 80]
}

#[rapx::requires(ValidNum(i <= 80))]
pub fn exit_requires_caller_contract(mut i: usize, data: &[u8; 1]) -> u8 {
    #[rapx::loops::invariant(i <= 80)]
    #[rapx::loops::ensures(i == 80)]
    while i < 80 {
        i += 1;
    }
    data[i - 80]
}

pub fn loop_exit_with_cutoff(skip_first: bool, skip_second: bool, data: &[u8; 1]) -> u8 {
    let mut i = if skip_first { 80 } else { 0 };
    #[rapx::loops::invariant(i <= 80)]
    #[rapx::loops::ensures(i == 80)]
    while i < 80 {
        i += 1;
    }
    let mut index = i - 80;
    let mut j = if skip_second { 80 } else { 0 };
    while j < 80 {
        j += 1;
        index = 1;
    }
    data[index]
}
