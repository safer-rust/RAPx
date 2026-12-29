#![feature(register_tool)]
#![register_tool(rapx)]
#![allow(dead_code)]
#![allow(unused)]

fn example(x: Option<i32>) -> i32 {
    let a = match x {
        Some(_) => 1,
        None => -1,
    };
    match x {
        Some(_) => a + 1,
        None => a - 1,
    }
}

mod custom {
    pub fn branch(input: Option<bool>) -> Option<bool> {
        input.filter(|&x| x)
    }
}

fn custom_branch(value: Option<bool>) -> i32 {
    if let None = value {
        return 0;
    }
    match custom::branch(value) {
        Some(_) => 1,
        None => 2,
    }
}

// Each doubling adds one bit to the field index range. Field 256 of a
// and field 0 of b used to collide when locals were packed with 8-bit fields.
macro_rules! wide {
    ([$($fields:ty,)*]) => { struct Wide($($fields,)* usize); };
    ([$($fields:ty,)*] + $($rest:tt)*) => {
        wide!([$($fields,)* $($fields,)*] $($rest)*);
    };
}
wide!([usize,] + + + + + + + +);

fn wide_fields(a: Wide, b: Wide, limit: usize) -> u8 {
    let x = a.256;
    let y = b.0;
    if x < limit {
        if y < limit { 1 } else { 2 }
    } else {
        3
    }
}
