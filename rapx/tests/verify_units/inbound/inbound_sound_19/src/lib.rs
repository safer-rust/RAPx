#![feature(register_tool)]
#![register_tool(rapx)]
#![allow(dead_code)]

/// SOUND: `i` is checked against the length of the row.
#[rapx::verify]
pub fn sound_index_into_row(a: &[u32], b: &[u32], i: usize) -> u32 {
    let rows = [a, b];
    let row = rows[1];
    if i >= row.len() {
        return 0;
    }
    unsafe { *row.get_unchecked(i) }
}
