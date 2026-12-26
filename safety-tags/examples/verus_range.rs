//! Generate a Verus proof of the conditional range contract.
mod range_contract;

fn main() {
    let condition = range_contract::postcondition().expect("unresolved is_in_bounds postcondition");
    let claim = range_contract::equivalence(&condition);
    println!(
        r#"use vstd::prelude::*;
verus! {{
    proof fn range_contract(start: usize, end: usize, len: usize, result: bool) {{
        assert({claim});
    }}
}}
fn main() {{}}"#
    );
}
