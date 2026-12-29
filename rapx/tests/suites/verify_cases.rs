// ================ LinkedList NonNull Sound ================
#[test]
fn linked_list_nonnull() {
    let output = run_with_args("verify_cases/linked_list_nonnull", CMD_VERIFY_TARGETED);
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
    let output = run_with_args("verify_cases/linked_list_rawptr", CMD_VERIFY_TARGETED);
    for &func in &[
        "LinkedList::<T>::new",
        "LinkedList::<T>::from_vec",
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
        let block = extract_block_after(&output, &format!("function: {func}"));
        assert_contain(block, "Acyclic(head) | Proved");
        assert_contain(block, "InverseLinks(head, tail) | Proved");
    }
    let push = extract_block_after(&output, "function: LinkedList::<T>::push_back");
    assert_contain(push, "path [0, 8*, 9*] | SOUND");
    assert_contain(push, "path [0, 1, 9*] | SOUND");
    assert_contain(push, "path [0, 1, 2, 3, 4, 6, 7] | SOUND");
    assert_contain(push, "checkpoint bb9 [unwind]:");
    assert_contain(push, "checkpoint bb7:");
    for field in ["head", "tail"] {
        assert_contain(push, &format!(
            "any(Null({field}), (Align({field}, Node<T>), ValidPtr({field}, Node<T>), ...)) | Proved"
        ));
    }
    assert_not_contain(push, "Or | Proved (x2)");
    assert_eq!(push.matches("[unwind]").count(), 1);
    assert_not_contain(push, "loop induction");
    assert_contain(push, "[hazard] Writable | Proved");
    assert_not_contain(push, "[hazard] Alias");
    let from_vec = extract_block_after(&output, "function: LinkedList::<T>::from_vec");
    assert_contain(from_vec, "exhausted, accumulator moved to return");
    // `clear` is not panic-safe: if dropping a `T` panics, `self.head` still
    // points to the freed node, and dropping the list then reads it. This
    // was missed while `Node<T>` counted as a zero-sized type.
    assert_function_result(&output, "LinkedList::<T>::clear", "UNSOUND");
    for function in [
        "LinkedList::<T>::clear",
        "<LinkedList<T> as std::ops::Drop>::drop",
    ] {
        let report = extract_block_after(&output, &format!("function: {function}"));
        assert_contain(report, "path [0, (1, 2, 4)] (loop induction at bb1)");
        assert_contain(report, "Or(Null(mut current), And(");
        assert_contain(report, "Align(mut current, Node<T>)");
        assert_contain(report, "Allocated(mut current, Node<T>");
        assert_contain(report, "InBound(mut current, Node<T>");
        assert_contain(report, "Typed(mut current, Node<T>)");
        assert_contain(report, "Owning(mut current)");
        let traversal = report.split_once("Acyclic(current) at bb1").unwrap().1;
        assert_not_contain(report, "InverseLinks(current");
        if function.ends_with("::drop") {
            assert_contain(traversal, "inferred first entry | Proved");
            assert_contain(traversal, "inferred backedge | Proved");
        } else {
            assert_contain(traversal, "first entry | Proved");
            assert_contain(traversal, "backedge    | Proved");
        }
        assert_contain(report, "loop contract proof: SOUND");
        assert_contain(report, "loop induction at");
    }
    assert_function_result(&output, "<LinkedList<T> as std::ops::Drop>::drop", "SOUND");
}

#[test]
fn raw_cursor_inference() {
    let output = run_loop_case("raw_cursor_inference", CMD_VERIFY_TARGETED);
    let chain = extract_block_after(&output, "function: <Chain as std::ops::Drop>::drop");
    assert_contain(chain, "Distinct(current) at bb1");
    assert_contain(chain, "inferred first entry | Proved");
    assert_contain(chain, "inferred backedge | Proved");
    assert_contain(chain, "loop induction at");
    assert_contain(chain, "result: SOUND");

    let declared = extract_block_after(&output, "function: <Declared as std::ops::Drop>::drop");
    assert_contain(declared, "Distinct(current) at bb1");
    assert_contain(declared, "backedge    | Proved");
    assert_contain(declared, "result: SOUND");

    for name in ["Weak", "WrongEdge", "Releasing", "WrongGoal", "Rewired"] {
        let report = extract_block_after(&output, &format!("function: <{name} as std::ops::Drop>::drop"));
        assert_contain(report, "raw-ptr-deref");
        assert_not_contain(report, "loop induction at");
        assert_not_contain(report, "result: SOUND");
    }
    let weak = extract_block_after(&output, "function: <Weak as std::ops::Drop>::drop");
    assert_contain(weak, "Owning | Unknown");
}

#[test]
fn raw_cursor_rejects_cycle() {
    let output = run_loop_case("raw_cursor_cycle", CMD_VERIFY_TARGETED);
    let report = extract_block_after(&output, "function: <Chain<T> as std::ops::Drop>::drop");
    assert_contain(report, "raw-ptr-deref");
    assert_not_contain(report, "loop induction at");
    assert_not_contain(report, "result: SOUND");
}

// ================ LinkedList NonNull Unsound ================
#[test]
fn linked_list_nonnull_unsound() {
    let output = run_with_args(
        "verify_cases/linked_list_nonnull_unsound",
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
        "verify_cases/linked_list_rawptr_unsound",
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
    let output = run_with_args("verify_cases/hashmap", CMD_VERIFY_TARGETED);
    assert_contain(&output, "result: SOUND");
    assert_not_contain(&output, "result: UNSOUND");
}

// ================ Allocator Tests ================
#[test]
fn bump_allocator() {
    let output = run_with_args("verify_cases/bump_allocator", CMD_VERIFY_TARGETED);
    assert_function_result(&output, "BumpAllocator::new", "SOUND");
    assert_function_result(&output, "BumpAllocator::alloc", "SOUND");
    let alloc = extract_block_after(&output, "function: BumpAllocator::alloc");
    assert_contain(alloc, "InBound | Proved");
    assert_contain(alloc, "ValidPtr | Proved");
    assert_function_result(&output, "BumpAllocator::reset", "SOUND");
}
