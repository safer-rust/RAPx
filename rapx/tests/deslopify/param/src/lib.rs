#![allow(dead_code, unused_assignments, unused_variables)]

fn use_params(mut write_only: usize, unused: usize, read: usize) -> usize {
    write_only = 1;
    read
}

fn ignored_generic<T: Copy>(unused: T, input: usize, transform: impl Fn(usize) -> usize) -> usize {
    transform(input)
}

fn write_tuple_field(mut pair: (usize, usize), keep: usize) -> usize {
    pair.0 = 9;
    keep
}

fn write_through_ref_param(target: &mut usize) {
    *target = 1;
}

fn write_through_mut_borrow_param(mut value: usize) {
    let target = &mut value;
    *target = 1;
}
