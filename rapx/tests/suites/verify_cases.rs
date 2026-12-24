// ================ mut_ptr::read precond regression ================
#[test]
fn mut_ptr_read_precond() {
    let output = run_with_args("verify_cases/contracts/mut_ptr_read_precond", CMD_VERIFY_TARGETED);
    assert_function_result(&output, "read_slot", "SOUND");
    assert_function_result(&output, "read_slot_without_init", "UNSOUND");
}

// ================ LinkedList NonNull Sound ================
#[test]
fn linked_list_nonnull() {
    let output = run_with_args("verify_cases/data_structures/linked_list_nonnull", CMD_VERIFY_TARGETED);
    for &func in &[
        "LinkedList::<T>::new",
        "LinkedList::<T>::len",
        "LinkedList::<T>::is_empty",
        "LinkedList::<T>::push_back",
        "LinkedList::<T>::pop_front",
        "LinkedList::<T>::pop_back",
        "LinkedList::<T: Copy>::front_copy",
        "LinkedList::<T: Copy>::back_copy",
        "LinkedList::<T: Copy>::front_mut_copy",
        "LinkedList::<T: Copy>::back_mut_copy",
    ] {
        assert_function_result(&output, func, "SOUND");
    }
    assert_function_result(&output, "LinkedList::<T>::clear", "SOUND");
    let clear = extract_block_after(&output, "function: LinkedList::<T>::clear");
    assert_contain(clear, "receiver invariant on backedge");
    assert_function_result(&output, "LinkedList::<T>::from_vec", "SOUND");
    let from_vec = extract_block_after(&output, "function: LinkedList::<T>::from_vec");
    assert_contain(from_vec, "exhausted, accumulator moved to return");
    let destructor = "<LinkedList<T> as std::ops::Drop>::drop";
    assert_function_result(&output, destructor, "SOUND");
    let report = extract_block_after(&output, &format!("function: {destructor}"));
    let proof = extract_block_after(report, "Typed(unwrap_if_some(mut current), Node<T>) at bb1");
    assert_contain(proof, "first entry | Proved");
    assert_contain(proof, "backedge    | Proved");
    assert_contain(report, "loop contract proof: SOUND");
    assert_not_contain(report, "1, 2, 3, 4, 5, 6, 1");
    assert_contain(report, "[hazard] Alias | Proved");
    assert_contain(report, "Ptr2Ref | Proved");
    assert_contain(report, "Owning | Proved");
}

// ================ LinkedList RawPtr Sound ================
#[test]
fn linked_list_rawptr() {
    let output = run_with_args("verify_cases/data_structures/linked_list_rawptr", CMD_VERIFY_TARGETED);
    for &func in &[
        "LinkedList::<T>::new",
        "LinkedList::<T>::len",
        "LinkedList::<T>::is_empty",
        "LinkedList::<T>::push_back",
        "LinkedList::<T>::pop_front",
        "LinkedList::<T>::pop_back",
        "LinkedList::<T: Copy>::front_copy",
        "LinkedList::<T: Copy>::back_copy",
        "LinkedList::<T: Copy>::front_mut_copy",
        "LinkedList::<T: Copy>::back_mut_copy",
    ] {
        assert_function_result(&output, func, "SOUND");
    }
    assert_function_result(&output, "LinkedList::<T>::from_vec", "LIKELY SOUND (with loop bound)");
    // `clear` is not panic-safe: if dropping a `T` panics, `self.head` still
    // points to the freed node, and dropping the list then reads it. This
    // was missed while `Node<T>` counted as a zero-sized type.
    assert_function_result(&output, "LinkedList::<T>::clear", "UNSOUND");
}

// ================ LinkedList NonNull Unsound ================
#[test]
fn linked_list_nonnull_unsound() {
    let output = run_with_args(
        "verify_cases/data_structures/linked_list_nonnull_unsound",
        CMD_VERIFY_TARGETED,
    );
    for &func in &[
        "LinkedList::<T>::pop_front",
        "LinkedList::<T>::pop_back",
        "LinkedList::<T>::front",
        "LinkedList::<T>::back",
        "LinkedList::<T>::front_mut",
        "LinkedList::<T>::back_mut",
    ] {
        assert_function_result(&output, func, "UNSOUND");
    }
}

// ================ LinkedList RawPtr Unsound ================
#[test]
fn linked_list_rawptr_unsound() {
    let output = run_with_args(
        "verify_cases/data_structures/linked_list_rawptr_unsound",
        CMD_VERIFY_TARGETED,
    );
    for &func in &["LinkedList::<T>::front", "LinkedList::<T>::back"] {
        assert_function_result(&output, func, "UNSOUND");
    }
    for &func in &["LinkedList::<T>::pop_front", "LinkedList::<T>::pop_back"] {
        assert_unproved(&output, func, "Alias");
    }
    for &func in &["LinkedList::<T>::front_mut", "LinkedList::<T>::back_mut"] {
        let block = extract_block_after(&output, &format!("function: {func}"));
        assert_property_failed(block, "Alias", func);
        assert_function_result(&output, func, "UNKNOWN");
    }
}

// ================ Std Challenge Cases ================
// TODO: temporarily disabled
#[ignore]
#[test]
fn std_challenge_01() {
    let output = run_with_args("verify_cases/std_challenges/std-challenge-01", CMD_VERIFY_TARGETED);
    // Challenge 1 (core transmuting methods): 44 functions are verified.
    // 43 are SOUND; the single UNSOUND one — `filter_map_next_chunk_ext` — is
    // asserted precisely below and correctly reports std's real soundness bug
    // rust-lang/rust#153803 (buffer overrun when N == 0).
    let sound = output.matches("result: SOUND").count();
    let unsound = output.matches("result: UNSOUND").count();
    assert_eq!(
        sound, 43,
        "expected 43 SOUND functions, got {sound}\n{output}"
    );
    assert_eq!(
        unsound, 1,
        "expected exactly 1 UNSOUND function (filter_map_next_chunk_ext)\n{output}"
    );

    let block = extract_block_after(&output, "function: filter_map_next_chunk_ext");
    assert_not_contain(&block, "Init | Unknown");
    assert_not_contain(&block, "Init | Failed");
    let in_bound_failed: usize = block
        .lines()
        .filter(|l| l.contains("InBound | Failed"))
        .map(|l| {
            l.split("(x")
                .nth(1)
                .and_then(|s| s.split(')').next())
                .and_then(|n| n.parse::<usize>().ok())
                .unwrap_or(1)
        })
        .sum();
    assert_eq!(
        in_bound_failed, 3,
        "expected exactly the 3 N == 0 first-iteration InBound failures\n{block}"
    );
}

fn assert_no_unsound(output: &str) {
    // The summary always includes the UNSOUND count, even when it is zero.
    let (details, summary) = output
        .split_once(VERIFY_SUMMARY)
        .expect("missing verification summary");
    assert_not_contain(details, "UNSOUND");
    assert_contain(summary, "UNSOUND: 0,");
}

#[test]
fn std_challenge_17() {
    let output = run_with_args("verify_cases/std_challenges/std-challenge-17", CMD_VERIFY_TARGETED);
    assert_not_contain(&output, "contract predicate not supported by grammar");
    assert_function_result(&output, "<[T] as SliceExt<T>>::get_unchecked_ext", "SOUND");
    assert_function_result(&output, "<[T] as SliceExt<T>>::get_unchecked_mut_ext", "SOUND");
    assert_no_unsound(&output);
}

#[test]
#[ignore = "long-running verifier challenge"]
fn std_challenge_18() {
    let output = run_with_args("verify_cases/std_challenges/std-challenge-18", CMD_VERIFY_TARGETED);
    assert_no_unsound(&output);
}

#[test]
#[ignore = "long-running verifier challenge"]
fn std_challenge_02() {
    let output = run_with_args("verify_cases/std_challenges/std-challenge-02", CMD_VERIFY_TARGETED);
    assert_no_unsound(&output);
}

#[test]
fn std_challenge_03() {
    let output = run_with_args("verify_cases/std_challenges/std-challenge-03", CMD_VERIFY_TARGETED);
    assert_no_unsound(&output);
}

// ================ Std Challenge 04 (BTree node) ================
// TODO: disabled. The remaining un-contracted internal functions
// (InternalNode::new / NodeRef::into_key_val_mut_at /
// correct_childrens_parent_links / push_with_handle) ultimately need their
// contracts expressed in terms of the marker types (`Leaf` / `Internal`),
// but a marker type carries no value field to bind a contract to (e.g.
// "Leaf ⇔ height == 0"), so the contract cannot be stated directly. Re-enable
// once rax can express marker-type contracts.
/*
#[test]
fn std_challenge_04() {
    let output = run_with_args("verify_cases/std_challenges/std-challenge-04", CMD_VERIFY_TARGETED);

    // Challenge 4 (`alloc::collections::btree::node`): a faithful, self-contained
    // port of `library/alloc/src/collections/btree/node.rs`. The helper slice
    // primitives / constructors / getters keep their `#[rapx::requires]`
    // contracts and are inlined at the call sites of the `#[rapx::verify]`
    // functions, which must all verify SOUND.
    assert_not_contain(&output, "result: UNSOUND");
}
*/

// ================ Std Challenge 05 (LinkedList) ================
#[test]
#[ignore = "long-running verifier challenge"]
fn std_challenge_05() {
    let output = run_with_args("verify_cases/std_challenges/std-challenge-05", CMD_VERIFY_TARGETED);

    // Challenge 5 (`alloc::collections::linked_list`): a faithful, self-contained
    // port of the doubly-linked list. The challenge functions that iterate over
    // the inductive node structure (`clear`, `contains`, `split_off`, `remove`,
    // `retain`, `extract_if`) must all verify SOUND for linked lists of arbitrary
    // shape, together with the `Iter`/`IterMut`/`CursorMut`/`ExtractIf` machinery
    // they are built from.
    assert_not_contain(&output, "result: UNSOUND");
}

// ================ Std Challenge 06 (NonNull) ================
#[test]
fn std_challenge_06() {
    let output = run_with_args("verify_cases/std_challenges/std-challenge-06", CMD_VERIFY_TARGETED);

    // Challenge 6 (`core::ptr::NonNull`): a faithful, self-contained port of
    // `library/core/src/ptr/non_null.rs`.  All 48 listed functions verify
    // SOUND for generic `T`.
    assert_not_contain(&output, "result: UNSOUND");
}

// ================ Std Challenge 19 (RawVec) ================
#[test]
#[ignore = "allocator layout-fit modeling is incomplete"]
fn std_challenge_19() {
    let output = run_with_args("verify_cases/std_challenges/std-challenge-19", CMD_VERIFY_TARGETED);

    // Challenge 19 (`alloc::raw_vec::mod`): a faithful, self-contained port of
    // `RawVec`. All 19 challenge-listed functions verify SOUND.
    assert_not_contain(&output, "result: UNSOUND");
}

// ================ Std Challenge 20 (str::pattern char searchers) ================
#[test]
#[ignore = "long-running verifier challenge"]
fn std_challenge_20() {
    let output = run_with_args("verify_cases/std_challenges/std-challenge-20", CMD_VERIFY_TARGETED);

    // Challenge 20 (`core::str::pattern` char searchers): a faithful,
    // self-contained port of the six `Searcher` types (`CharSearcher`,
    // `MultiCharEqSearcher`, `CharArraySearcher`, `CharArrayRefSearcher`,
    // `CharSliceSearcher`, `CharPredicateSearcher`). The six methods
    // (`next`, `next_match`, `next_reject`, `next_back`, `next_match_back`,
    // `next_back_reject`) plus the two `into_searcher` constructors — 38
    // functions in total — all verify SOUND.
    assert_not_contain(&output, "result: UNSOUND");
}

// ================ Std Challenge 10 (String) ================
#[test]
#[ignore = "long-running verifier challenge"]
fn std_challenge_10() {
    let output = run_with_args("verify_cases/std_challenges/std-challenge-10", CMD_VERIFY_TARGETED);

    // Challenge 10 (`alloc::string::String`): a faithful, self-contained port
    // of `library/alloc/src/string.rs` over a byte-level `Vec<u8>` buffer. The
    // 15 challenge-listed safe abstractions must all verify SOUND.
    assert_not_contain(&output, "result: UNSOUND");
}

// ================ Std Challenge 11 (Numeric Primitive Methods) ================
#[test]
fn std_challenge_11() {
    let output = run_with_args("verify_cases/std_challenges/std-challenge-11", CMD_VERIFY_TARGETED);

    let sound = output.matches("result: SOUND").count();
    assert_eq!(
        sound, 15,
        "expected 15 SOUND functions, got {sound}\n{output}"
    );
    assert_eq!(output.matches("result: UNKNOWN").count(), 2, "{output}");
    assert_not_contain(&output, "result: UNSOUND");
}

// ================ Std Challenge 12 (NonZero) ================
#[test]
#[ignore = "branch worklist makes this challenge slow"]
fn std_challenge_12() {
    let output = run_with_args("verify_cases/std_challenges/std-challenge-12", CMD_VERIFY_TARGETED);
    assert_not_contain(&output, "result: UNSOUND");
}

// ================ Std Challenge 13 (CStr) ================
#[test]
fn std_challenge_13() {
    let output = run_with_args("verify_cases/std_challenges/std-challenge-13", CMD_VERIFY_TARGETED);

    // Challenge 13 (`core::ffi::CStr`): a faithful, self-contained port of
    // `library/core/src/ffi/c_str.rs` over a local `#[repr(transparent)]`
    // `CStr { inner: [u8] }` DST. The `ValidCString` invariant is carried by the
    // unsafe constructors (`from_ptr`, `from_bytes_with_nul_unchecked`,
    // `strlen`); the nine safe accessors plus `Index<RangeFrom<usize>>` and the
    // `CloneToUninit` impl must all verify SOUND (no UB in their internal
    // reborrows / raw byte copies).
    assert_not_contain(&output, "result: UNSOUND");
}

// ================ HashMap Tests ================
#[test]
fn hashmap() {
    let output = run_with_args("verify_cases/data_structures/hashmap", CMD_VERIFY_TARGETED);
    assert_contain(&output, "result: SOUND");
    assert_not_contain(&output, "result: UNSOUND");
}

// ================ Allocator Tests ================
#[test]
fn bump_allocator() {
    let output = run_with_args("verify_cases/allocators/bump_allocator", CMD_VERIFY_TARGETED);
    assert_function_result(&output, "BumpAllocator::new", "LIKELY SOUND (with loop bound)");
    assert_function_result(&output, "BumpAllocator::alloc", "SOUND");
    assert_function_result(&output, "BumpAllocator::reset", "SOUND");
}

#[test]
fn free_list_allocator() {
    let output = run_with_args("verify_cases/allocators/free_list_allocator", CMD_VERIFY_TARGETED);
    assert_not_contain(&output, "result: UNSOUND");
}

#[test]
fn linked_list_contract_definitions() {
    let report = run_with_args(
        "verify_cases/data_structures/linked_list_nonnull",
        &["verify", "--mode", "targeted", "--debug-contracts"],
    );
    for definition in [
        "NonNull(src) && (Size(T, 0) || Deref(src, T))",
        "addr(src) % align_of(T) == 0",
        "initialized(src, T, 1) && Typed(src, T, 1)",
        "Trait(T, Copy) || Alias(self, return)",
        "Init(self.0, T, 1) && ValidPtr(self.0, T, 1) && Align(self.0, T) && Alias(self.0)",
        "type_invariant(mem(unwrap_if_some(current)), Node)",
    ] {
        assert_contain(&report, definition);
    }
    assert_not_contain(&report, "A valid pointer (valid for reads/writes)");
    assert_not_contain(&report, "any of 2 alternative(s)");
}
