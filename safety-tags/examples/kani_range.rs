//! Generate Kani proofs for the standard library implementation and its contract.
mod range_contract;

fn main() {
    let condition = range_contract::postcondition().expect("unresolved is_in_bounds postcondition");
    let claim = range_contract::equivalence(&condition);
    println!(
        r#"#![feature(get_disjoint_mut_helpers)]
extern crate core;
use core::slice::GetDisjointMutIndex;

#[kani::proof]
fn range_is_in_bounds_ensures_index_in_bound() {{
    let (start, end, len): (usize, usize, usize) = kani::any();
    let result = (start..end).is_in_bounds(len);
    assert!({condition});
}}

#[kani::proof]
fn range_contract() {{
    let (start, end, len, result): (usize, usize, usize, bool) = kani::any();
    assert!({claim});
}}"#
    );
}
