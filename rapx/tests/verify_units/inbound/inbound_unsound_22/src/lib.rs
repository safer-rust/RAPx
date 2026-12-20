#![feature(register_tool)]
#![register_tool(rapx)]
#![allow(dead_code)]

/// UNSOUND: `i` is checked against the number of rows, but it indexes a row.
#[rapx::verify]
pub fn unsound_index_into_row(rows: &[&[u32]; 4], i: usize) -> u32 {
    assert!(i < rows.len());
    let row = rows[1];
    unsafe { *row.get_unchecked(i) }
}
