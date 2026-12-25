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
    // The struct invariants do not relate `offset` to `capacity` at method entry.
    assert_function_result(&output, "BumpAllocator::alloc", "UNKNOWN");
    let alloc = extract_block_after(&output, "function: BumpAllocator::alloc");
    assert_contain(alloc, "InBound | Unknown");
    assert_contain(alloc, "ValidPtr | Unknown");
    assert_function_result(&output, "BumpAllocator::reset", "SOUND");
}

#[test]
fn free_list_allocator() {
    let output = run_with_args("verify_cases/allocators/free_list_allocator", CMD_VERIFY_TARGETED);
    assert_function_result(&output, "FreeListAllocator::new", "LIKELY SOUND (with loop bound)");
    // The head invariant covers one header, but not the claimed free-region size.
    assert_function_result(&output, "FreeListAllocator::alloc", "UNSOUND");
    let alloc = extract_block_after(&output, "function: FreeListAllocator::alloc");
    assert_contain(alloc, "ValidPtr | Failed");
    assert_function_result(&output, "FreeListAllocator::dealloc", "UNKNOWN");
    assert_function_result(&output, "FreeListAllocator::merge", "LIKELY SOUND (with loop bound)");
}
