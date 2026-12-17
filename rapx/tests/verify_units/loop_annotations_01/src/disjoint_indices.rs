use std::mem::MaybeUninit;

/// Adapted from slice::get_disjoint_unchecked_mut for single-element indices.
///
/// # Safety
/// All indices must be in bounds and pairwise distinct.
#[rapx::verify]
#[rapx::requires(InBound(values, indices))]
#[rapx::requires(NonOverlap(indices))]
pub unsafe fn get_disjoint_unchecked_mut<const N: usize>(
    values: &mut [u32],
    indices: [usize; N],
) -> [&mut u32; N] {
    let slice: *mut [u32] = values;
    let mut result = MaybeUninit::<[&mut u32; N]>::uninit();
    let dst = result.as_mut_ptr().cast::<&mut u32>();

    // At the loop head, i is the next output slot. It reaches N on exhaustion.
    #[rapx::loops::invariant(i <= N)]
    for i in 0..N {
        // SAFETY: i indexes both arrays. The caller guarantees distinct, valid indices.
        unsafe {
            let idx = *indices.get_unchecked(i);
            dst.add(i).write(&mut *slice.get_unchecked_mut(idx));
        }
    }
    // SAFETY: the loop wrote every slot exactly once, including the empty case.
    unsafe { result.assume_init() }
}

#[test]
fn returns_disjoint_references_in_index_order() {
    let mut values = [1, 2, 3];
    // SAFETY: the empty request is valid, and 2 and 0 are distinct and in bounds.
    let [] = unsafe { get_disjoint_unchecked_mut(&mut values, []) };
    let [last, first] = unsafe { get_disjoint_unchecked_mut(&mut values, [2, 0]) };
    *last = 30;
    *first = 10;
    assert_eq!(values, [10, 2, 30]);
}
