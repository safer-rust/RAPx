#![feature(register_tool, stmt_expr_attributes)]
#![register_tool(rapx)]

#[rapx::requires(ValidNum(_i >= 1))]
unsafe fn require_positive(_i: usize) {}

pub fn refuted_assumption(rounds: usize) {
    let mut i = 0;
    #[rapx::loops::invariant(i >= 1)]
    while i < rounds {
        unsafe { require_positive(i) };
        i += 1;
    }
}
