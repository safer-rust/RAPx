#![feature(register_tool, stmt_expr_attributes)]
#![register_tool(rapx)]

/// # Safety
/// `accepted` must be at most `processed`.
#[rapx::verify]
#[rapx::requires(ValidNum(accepted <= processed), kind = "precond")]
unsafe fn skipped_count(processed: usize, accepted: usize) -> usize {
    unsafe { processed.unchecked_sub(accepted) }
}

/// Count how many records must be skipped before completing a 16-record batch.
/// Return zero if the input ends before a full batch.
#[rapx::verify]
pub fn first_batch_skips(limit: usize, skip_prefix: usize) -> usize {
    let mut read = 0usize;
    let mut kept = 0usize;
    #[rapx::loops::invariant(kept <= read)]
    while read < limit {
        read += 1;
        if read <= skip_prefix {
            continue;
        }
        kept += 1;
        if kept == 16 {
            break;
        }
    }
    if kept == 16 {
        // SAFETY: every kept record contributes to both counts.
        unsafe { skipped_count(read, kept) }
    } else {
        0
    }
}

#[test]
fn batch_boundaries() {
    assert_eq!(first_batch_skips(0, 0), 0);
    assert_eq!(first_batch_skips(22, 7), 0);
    assert_eq!(first_batch_skips(23, 7), 7);
    assert_eq!(first_batch_skips(32, 7), 7);
}
