#![feature(register_tool, explicit_tail_calls)]
#![allow(incomplete_features)]
#![register_tool(rapx)]

// Both functions should fail the Alias check at from_raw_parts_mut.
#[rapx::verify]
#[rapx::requires(ValidPtr::<u32>(p, 4))]
#[rapx::requires(Init::<u32>(p, 4))]
pub unsafe fn fill_tuple(p: *mut u32) -> u32 {
    let s = unsafe { std::slice::from_raw_parts_mut(p, 4) };
    unsafe {
        let t = (p,);
        *t.0 = 9;
    }
    s[0] = 1;
    0
}

#[rapx::verify]
#[rapx::requires(ValidPtr::<u32>(p, 4))]
#[rapx::requires(Init::<u32>(p, 4))]
pub unsafe fn fill(p: *mut u32) -> u32 {
    let s = unsafe { std::slice::from_raw_parts_mut(p, 4) };
    unsafe { *p = 9 };
    s[0] = 1;
    0
}

#[rapx::verify]
#[rapx::requires(ValidPtr::<u32>(p, 4))]
#[rapx::requires(Init::<u32>(p, 4))]
pub unsafe fn write_other_field(p: *mut u32) -> u32 {
    let mut other = 0;
    let s = unsafe { std::slice::from_raw_parts_mut(p, 4) };
    let t = (&raw mut other, p);
    unsafe { *t.0 = 9 };
    s[0] = 1;
    other
}

#[rapx::verify]
#[rapx::requires(ValidPtr::<u32>(p, 4))]
#[rapx::requires(Init::<u32>(p, 4))]
pub unsafe fn write_after_reassignment(p: *mut u32, branch: bool) {
    let mut q = p;
    let s = unsafe { std::slice::from_raw_parts_mut(q, 4) };
    let mut x = 0;
    let mut y = 0;
    if branch {
        q = &raw mut x;
    } else {
        q = &raw mut y;
    }
    let t = (q,);
    unsafe { *t.0 = 9 };
    s[0] = 1;
}

#[rapx::verify]
#[rapx::requires(ValidPtr::<u32>(p, 4))]
#[rapx::requires(Init::<u32>(p, 4))]
pub unsafe fn write_after_sibling_update(p: *mut u32) {
    let s = unsafe { std::slice::from_raw_parts_mut(p, 4) };
    let mut other = 0;
    let mut t = (p, &raw mut other);
    t.1 = &raw mut other;
    unsafe { *t.0 = 9 };
    s[0] = 1;
}

#[rapx::verify]
#[rapx::requires(ValidPtr::<u32>(p, 4))]
#[rapx::requires(Init::<u32>(p, 4))]
pub unsafe fn write_nested_tuple(p: *mut u32) {
    let s = unsafe { std::slice::from_raw_parts_mut(p, 4) };
    let t = ((p,),);
    unsafe { *t.0.0 = 9 };
    s[0] = 1;
}

#[rapx::verify]
#[rapx::requires(ValidPtr::<u32>(p, 4))]
#[rapx::requires(Init::<u32>(p, 4))]
pub unsafe fn write_tuple_pointer_method(p: *mut u32) {
    let s = unsafe { std::slice::from_raw_parts_mut(p, 4) };
    let t = (p,);
    unsafe { t.0.write(9) };
    s[0] = 1;
}

struct PointerField {
    ptr: *mut u32,
}

#[rapx::verify]
#[rapx::requires(ValidPtr::<u32>(p, 4))]
#[rapx::requires(Init::<u32>(p, 4))]
pub unsafe fn write_struct_field(p: *mut u32) {
    let s = unsafe { std::slice::from_raw_parts_mut(p, 4) };
    let holder = PointerField { ptr: p };
    unsafe { *holder.ptr = 9 };
    s[0] = 1;
}

#[rapx::verify]
#[rapx::requires(ValidPtr::<u32>(p, 4))]
#[rapx::requires(Init::<u32>(p, 4))]
pub unsafe fn write_array_element(p: *mut u32) {
    let s = unsafe { std::slice::from_raw_parts_mut(p, 4) };
    let pointers = [p];
    unsafe { *pointers[0] = 9 };
    s[0] = 1;
}

#[rapx::verify]
#[rapx::requires(ValidPtr::<u32>(p, 4))]
#[rapx::requires(Init::<u32>(p, 4))]
pub unsafe fn write_other_array_element(p: *mut u32) {
    let s = unsafe { std::slice::from_raw_parts_mut(p, 4) };
    let mut other = 0;
    let pointers = [p, &raw mut other];
    unsafe { *pointers[1] = 9 };
    s[0] = 1;
}

#[rapx::verify]
#[rapx::requires(ValidPtr::<u32>(p, 4))]
#[rapx::requires(Init::<u32>(p, 4))]
pub unsafe fn write_enum_payload(p: *mut u32) {
    let s = unsafe { std::slice::from_raw_parts_mut(p, 4) };
    let option = Some(p);
    if let Some(q) = option {
        unsafe { *q = 9 };
    }
    s[0] = 1;
}

#[rapx::verify]
#[rapx::requires(ValidPtr::<u32>(p, 4))]
#[rapx::requires(Init::<u32>(p, 4))]
pub unsafe fn write_after_same_assignment(p: *mut u32, branch: bool) {
    let s = unsafe { std::slice::from_raw_parts_mut(p, 4) };
    let q;
    if branch {
        q = p;
    } else {
        q = p;
    }
    let holder = (q,);
    unsafe { *holder.0 = 9 };
    s[0] = 1;
}

#[inline(never)]
fn wrap_pointer(p: *mut u32) -> (*mut u32,) {
    (p,)
}

#[rapx::verify]
#[rapx::requires(ValidPtr::<u32>(p, 4))]
#[rapx::requires(Init::<u32>(p, 4))]
pub unsafe fn write_returned_tuple_field(p: *mut u32) {
    let s = unsafe { std::slice::from_raw_parts_mut(p, 4) };
    let holder = wrap_pointer(p);
    unsafe { *holder.0 = 9 };
    s[0] = 1;
}

#[rapx::verify]
#[rapx::requires(ValidPtr::<u32>(p, 4))]
#[rapx::requires(Init::<u32>(p, 4))]
pub unsafe fn write_view_derived_field(p: *mut u32) {
    let s = unsafe { std::slice::from_raw_parts_mut(p, 4) };
    let holder = PointerField {
        ptr: s.as_mut_ptr(),
    };
    unsafe { *holder.ptr = 9 };
    s[0] = 1;
}

#[rapx::verify]
#[rapx::requires(ValidPtr::<u32>(p, 8))]
#[rapx::requires(Init::<u32>(p, 8))]
pub unsafe fn write_disjoint_offset_field(p: *mut u32) {
    let next = unsafe { p.add(4) };
    let s = unsafe { std::slice::from_raw_parts_mut(p, 4) };
    let holder = PointerField { ptr: next };
    unsafe { *holder.ptr = 9 };
    s[0] = 1;
}

#[rapx::verify]
#[rapx::requires(ValidPtr::<u32>(p, 8))]
#[rapx::requires(Init::<u32>(p, 8))]
pub unsafe fn write_overlapping_offset_field(p: *mut u32) {
    let next = unsafe { p.add(1) };
    let s = unsafe { std::slice::from_raw_parts_mut(p, 4) };
    let holder = PointerField { ptr: next };
    unsafe { *holder.ptr = 9 };
    s[0] = 1;
}

#[rapx::verify]
#[rapx::requires(ValidPtr::<u32>(p, 8))]
#[rapx::requires(Init::<u32>(p, 8))]
pub unsafe fn write_overlapping_byte_offset_field(p: *mut u32) {
    let next = unsafe { p.byte_add(4) };
    let s = unsafe { std::slice::from_raw_parts_mut(p, 4) };
    let holder = (next,);
    unsafe { holder.0.write(9) };
    s[0] = 1;
}

#[rapx::verify]
#[rapx::requires(ValidPtr::<u32>(p, 8))]
#[rapx::requires(Init::<u32>(p, 8))]
pub unsafe fn write_before_shifted_slice(p: *mut u32) {
    let next = unsafe { p.add(1) };
    let s = unsafe { std::slice::from_raw_parts_mut(next, 4) };
    let holder = (p,);
    unsafe { *holder.0 = 9 };
    s[0] = 1;
}

#[rapx::verify]
#[rapx::requires(ValidPtr::<u32>(p, 4))]
#[rapx::requires(Init::<u32>(p, 4))]
pub unsafe fn write_conditional_enum_payload(p: *mut u32, present: bool) {
    let s = unsafe { std::slice::from_raw_parts_mut(p, 4) };
    let option = if present { Some(p) } else { None };
    if let Some(q) = option {
        unsafe { *q = 9 };
    }
    s[0] = 1;
}

#[rapx::verify]
#[rapx::requires(ValidPtr::<u32>(p, 4))]
#[rapx::requires(Init::<u32>(p, 4))]
pub unsafe fn write_other_payload_of_same_variant(p: *mut u32, original: bool) {
    let s = unsafe { std::slice::from_raw_parts_mut(p, 4) };
    let mut other = 0;
    let option = if original {
        Some(p)
    } else {
        Some(&raw mut other)
    };
    if !original && let Some(q) = option {
        unsafe { *q = 9 };
    }
    s[0] = 1;
}

#[inline(never)]
fn copy_pointer(p: *mut u32) -> *mut u32 {
    p
}

#[rapx::verify]
#[rapx::requires(ValidPtr::<u32>(p, 4))]
#[rapx::requires(Init::<u32>(p, 4))]
pub unsafe fn write_copied_pointer_field(p: *mut u32) {
    let s = unsafe { std::slice::from_raw_parts_mut(p, 4) };
    let holder = PointerField {
        ptr: copy_pointer(p),
    };
    unsafe { *holder.ptr = 9 };
    s[0] = 1;
}

#[rapx::verify]
#[rapx::requires(ValidPtr::<u32>(p, 8))]
#[rapx::requires(Init::<u32>(p, 8))]
pub unsafe fn write_shifted_identity_pointer(p: *mut u32) {
    let next = unsafe { p.add(1) };
    let s = unsafe { std::slice::from_raw_parts_mut(next, 4) };
    let holder = PointerField {
        ptr: copy_pointer(next),
    };
    unsafe { *holder.ptr = 9 };
    s[0] = 1;
}

#[rapx::verify]
#[rapx::requires(ValidPtr::<u32>(p, 4))]
#[rapx::requires(Init::<u32>(p, 4))]
pub unsafe fn write_origin_payload_of_same_variant(p: *mut u32, original: bool) {
    let s = unsafe { std::slice::from_raw_parts_mut(p, 4) };
    let mut other = 0;
    let option = if original {
        Some(p)
    } else {
        Some(&raw mut other)
    };
    if original && let Some(q) = option {
        unsafe { *q = 9 };
    }
    s[0] = 1;
}

#[rapx::verify]
#[rapx::requires(ValidPtr::<u32>(p, 8))]
#[rapx::requires(Init::<u32>(p, 8))]
pub unsafe fn write_overlapping_dynamic_length(p: *mut u32, flag: bool) {
    let len = if flag { 4 } else { 3 };
    let next = unsafe { p.add(1) };
    let s = unsafe { std::slice::from_raw_parts_mut(p, len) };
    let holder = PointerField { ptr: next };
    unsafe { *holder.ptr = 9 };
    s[0] = 1;
}

#[rapx::verify]
#[rapx::requires(ValidPtr::<u32>(p, 8))]
#[rapx::requires(Init::<u32>(p, 8))]
pub unsafe fn write_disjoint_dynamic_length(p: *mut u32, flag: bool) {
    let len = if flag { 4 } else { 3 };
    let next = unsafe { p.add(4) };
    let s = unsafe { std::slice::from_raw_parts_mut(p, len) };
    let holder = PointerField { ptr: next };
    unsafe { *holder.ptr = 9 };
    s[0] = 1;
}

#[inline(never)]
fn opposite(value: bool) -> bool {
    !value
}

#[inline(never)]
fn opposite_through_wrapper(value: bool) -> bool {
    if value {
        always_false()
    } else {
        opposite(value)
    }
}

#[inline(never)]
fn always_false() -> bool {
    false
}

#[rapx::verify]
#[rapx::requires(ValidPtr::<u32>(p, 4))]
#[rapx::requires(Init::<u32>(p, 4))]
pub unsafe fn write_other_payload_via_guard_call(p: *mut u32, original: bool) {
    let s = unsafe { std::slice::from_raw_parts_mut(p, 4) };
    let mut other = 0;
    let option = if original {
        Some(p)
    } else {
        Some(&raw mut other)
    };
    if opposite_through_wrapper(original)
        && let Some(q) = option
    {
        unsafe { *q = 9 };
    }
    s[0] = 1;
}

#[inline(never)]
fn is_odd(value: usize) -> bool {
    value % 2 != 0
}

#[rapx::verify]
#[rapx::requires(ValidPtr::<u32>(p, 4))]
#[rapx::requires(Init::<u32>(p, 4))]
pub unsafe fn write_other_payload_via_numeric_guard(p: *mut u32, value: usize) {
    let view = unsafe { std::slice::from_raw_parts_mut(p, 4) };
    let mut other = 0;
    let option = if value % 2 == 0 {
        Some(p)
    } else {
        Some(&raw mut other)
    };
    if is_odd(value)
        && let Some(q) = option
    {
        unsafe { *q = 9 };
    }
    view[0] = 1;
}

#[rapx::verify]
#[rapx::requires(ValidPtr::<u32>(p, 4))]
#[rapx::requires(Init::<u32>(p, 4))]
pub unsafe fn use_copied_scalar_after_write(p: *mut u32) -> u32 {
    let view = unsafe { std::slice::from_raw_parts_mut(p, 4) };
    let value = view[0];
    let holder = (p,);
    unsafe { *holder.0 = 9 };
    value.wrapping_add(1)
}

#[rapx::verify]
#[rapx::requires(ValidPtr::<u32>(p, 8))]
#[rapx::requires(Init::<u32>(p, 8))]
pub unsafe fn write_method_overlapping_dynamic_length(p: *mut u32, long: bool) {
    let len = if long { 4 } else { 3 };
    let next = unsafe { p.add(1) };
    let s = unsafe { std::slice::from_raw_parts_mut(p, len) };
    let holder = (next,);
    unsafe { holder.0.write(9) };
    s[0] = 1;
}

#[rapx::verify]
#[rapx::requires(ValidPtr::<u32>(p, 8))]
#[rapx::requires(Init::<u32>(p, 8))]
pub unsafe fn write_bytes_overlapping_shifted_slice(p: *mut u32) {
    let next = unsafe { p.add(1) };
    let s = unsafe { std::slice::from_raw_parts_mut(next, 4) };
    let holder = (p,);
    unsafe { holder.0.write_bytes(0, 2) };
    s[0] = 1;
}

#[rapx::verify]
#[rapx::requires(ValidPtr::<u32>(p, 8))]
#[rapx::requires(Init::<u32>(p, 8))]
pub unsafe fn write_bytes_with_conditional_count(p: *mut u32, flag: bool) {
    let count = if flag { 1 } else { 2 };
    let next = unsafe { p.add(1) };
    let s = unsafe { std::slice::from_raw_parts_mut(p, 4) };
    let holder = (next,);
    unsafe { holder.0.write_bytes(0, count) };
    s[0] = 1;
}

#[rapx::verify]
#[rapx::requires(ValidPtr::<u32>(p, 4))]
#[rapx::requires(Init::<u32>(p, 4))]
pub unsafe fn write_origin_only_on_infeasible_path(p: *mut u32, flag: bool) {
    let view = unsafe { std::slice::from_raw_parts_mut(p, 4) };
    if flag && opposite(flag) {
        unsafe { *p = 9 };
    }
    view[0] = 1;
}

#[rapx::verify]
#[rapx::requires(ValidPtr::<u32>(p, 4))]
#[rapx::requires(Init::<u32>(p, 4))]
pub unsafe fn call_writer_only_on_infeasible_path(p: *mut u32, flag: bool) {
    let view = unsafe { std::slice::from_raw_parts_mut(p, 4) };
    if flag && opposite(flag) {
        unsafe { p.write(9) };
    }
    view[0] = 1;
}

#[rapx::verify]
#[rapx::requires(ValidPtr::<u32>(p, len))]
#[rapx::requires(Init::<u32>(p, len))]
#[rapx::requires(ValidNum(size_of(u32) * len <= isize::MAX))]
pub unsafe fn symbolic_length_write_on_infeasible_path(p: *mut u32, len: usize, flag: bool) -> u32 {
    let view = unsafe { std::slice::from_raw_parts(p, len) };
    if len != 0 {
        if flag && opposite(flag) {
            unsafe { p.write(9) };
        }
        view[0]
    } else {
        0
    }
}

#[rapx::verify]
#[rapx::requires(ValidPtr::<u32>(p, 4))]
#[rapx::requires(Init::<u32>(p, 4))]
pub unsafe fn write_before_reassigning_to_view(p: *mut u32) {
    let mut q = p;
    let view = unsafe { std::slice::from_raw_parts_mut(p, 4) };
    unsafe { *q = 9 };
    q = &raw mut view[0];
    std::hint::black_box(q);
    view[0] = 1;
}

#[rapx::verify]
#[rapx::requires(ValidPtr::<u32>(p, 4))]
#[rapx::requires(Init::<u32>(p, 4))]
pub unsafe fn write_after_reassigning_to_view(p: *mut u32) {
    let view = unsafe { std::slice::from_raw_parts_mut(p, 4) };
    let mut q = p;
    std::hint::black_box(q);
    q = &raw mut view[0];
    unsafe { *q = 9 };
    view[0] = 1;
}

#[inline(never)]
fn observe_slice_binding(_: &&mut [u32]) {}

#[rapx::verify]
#[rapx::requires(ValidPtr::<u32>(p, 4))]
#[rapx::requires(Init::<u32>(p, 4))]
pub unsafe fn write_after_shared_borrow_of_slice_binding(p: *mut u32) {
    let view = unsafe { std::slice::from_raw_parts_mut(p, 4) };
    observe_slice_binding(&view);
    unsafe { *p = 9 };
    view[0] = 1;
}

#[inline(never)]
fn expose_slice_binding(_: &mut &mut [u32]) {}

#[rapx::verify]
#[rapx::requires(ValidPtr::<u32>(p, 4))]
#[rapx::requires(Init::<u32>(p, 4))]
pub unsafe fn write_after_mutable_borrow_of_slice_binding(p: *mut u32) {
    let mut view = unsafe { std::slice::from_raw_parts_mut(p, 4) };
    expose_slice_binding(&mut view);
    unsafe { *p = 9 };
    view[0] = 1;
}

// The read crosses more shared copies than the former five-hop limit.
#[inline(never)]
fn read_slice_binding(binding: &&&&&&[u32]) -> u32 {
    binding[0]
}

#[rapx::verify]
#[rapx::requires(ValidPtr::<u32>(p, 4))]
#[rapx::requires(Init::<u32>(p, 4))]
pub unsafe fn write_before_reading_shared_binding(p: *mut u32) -> u32 {
    let view = unsafe { std::slice::from_raw_parts(p, 4) };
    let binding = &&&&&view;
    unsafe { *p = 9 };
    read_slice_binding(binding)
}

#[inline(never)]
fn read_or_panic(binding: &&[u32], read: bool) -> u32 {
    if !read {
        panic!("stop before reading");
    }
    binding[0]
}

#[rapx::verify]
#[rapx::requires(ValidPtr::<u32>(p, 4))]
#[rapx::requires(Init::<u32>(p, 4))]
pub unsafe fn write_before_call_that_panics_before_read(p: *mut u32) -> u32 {
    let view = unsafe { std::slice::from_raw_parts(p, 4) };
    unsafe { *p = 9 };
    read_or_panic(&view, false)
}

#[rapx::verify]
#[rapx::requires(ValidPtr::<u32>(p, 4))]
#[rapx::requires(Init::<u32>(p, 4))]
pub unsafe fn write_before_call_that_reads(p: *mut u32) -> u32 {
    let view = unsafe { std::slice::from_raw_parts(p, 4) };
    unsafe { *p = 9 };
    read_or_panic(&view, true)
}

#[inline(never)]
fn read_then_maybe_panic(binding: &&[u32], returns: bool) -> u32 {
    if returns {
        return binding[0];
    }
    let observed = binding[0];
    std::hint::black_box(observed);
    panic!("stop after reading");
}

#[rapx::verify]
#[rapx::requires(ValidPtr::<u32>(p, 4))]
#[rapx::requires(Init::<u32>(p, 4))]
pub unsafe fn write_before_call_that_reads_and_panics(p: *mut u32) -> u32 {
    let view = unsafe { std::slice::from_raw_parts(p, 4) };
    unsafe { *p = 9 };
    read_then_maybe_panic(&view, false)
}

#[inline(never)]
fn read_before_panic_without_return_path(binding: &&[u32]) -> u32 {
    std::hint::black_box(binding[0]);
    panic!("stop after reading");
}

#[rapx::verify]
#[rapx::requires(ValidPtr::<u32>(p, 4))]
#[rapx::requires(Init::<u32>(p, 4))]
pub unsafe fn write_before_call_with_no_return_path(p: *mut u32) -> u32 {
    let view = unsafe { std::slice::from_raw_parts(p, 4) };
    unsafe { *p = 9 };
    read_before_panic_without_return_path(&view)
}

#[inline(never)]
fn read_view(_: *mut u32, view: &[u32]) -> u32 {
    view[0]
}

#[rapx::verify]
#[rapx::requires(ValidPtr::<u32>(p, 4))]
#[rapx::requires(Init::<u32>(p, 4))]
pub fn write_before_tail_read(p: *mut u32, _: &[u32]) -> u32 {
    let view = unsafe { std::slice::from_raw_parts(p, 4) };
    unsafe { *p = 9 };
    become read_view(p, view)
}

#[rapx::verify]
#[rapx::requires(ValidPtr::<u32>(p, 4))]
#[rapx::requires(Init::<u32>(p, 4))]
pub fn write_before_normal_read(p: *mut u32) -> u32 {
    let view = unsafe { std::slice::from_raw_parts(p, 4) };
    unsafe { *p = 9 };
    read_view(p, view)
}

#[inline(never)]
fn read_slice_index(binding: &&[u32], index: usize) -> u32 {
    binding[index]
}

#[rapx::verify]
#[rapx::requires(ValidPtr::<u32>(p, 4))]
#[rapx::requires(Init::<u32>(p, 4))]
pub unsafe fn write_before_call_with_out_of_bounds_index(p: *mut u32) -> u32 {
    let view = unsafe { std::slice::from_raw_parts(p, 4) };
    unsafe { *p = 9 };
    read_slice_index(&view, 4)
}

#[rapx::verify]
#[rapx::requires(ValidPtr::<u32>(p, 4))]
#[rapx::requires(Init::<u32>(p, 4))]
pub unsafe fn write_before_reading_aggregate_view(p: *mut u32) -> u32 {
    let view = unsafe { std::slice::from_raw_parts(p, 4) };
    let holder = (view, 0);
    unsafe { *p = 9 };
    holder.0[holder.1]
}

#[rapx::verify]
#[rapx::requires(ValidPtr::<u32>(p, 4))]
#[rapx::requires(Init::<u32>(p, 4))]
pub unsafe fn write_before_reading_local_binding(p: *mut u32) -> u32 {
    let view = unsafe { std::slice::from_raw_parts(p, 4) };
    let binding = &view;
    unsafe { *p = 9 };
    binding[0]
}

#[rapx::verify]
#[rapx::requires(ValidPtr::<u32>(p, 4))]
#[rapx::requires(Init::<u32>(p, 4))]
pub unsafe fn write_before_reading_dynamic_slot(p: *mut u32, index: usize) -> u32 {
    let view = unsafe { std::slice::from_raw_parts(p, 4) };
    let mut slots: [&[u32]; 2] = [&[]; 2];
    if index < slots.len() {
        slots[index] = view;
        unsafe { *p = 9 };
        slots[index][0]
    } else {
        0
    }
}

#[rapx::verify]
#[rapx::requires(ValidPtr::<u32>(p, 4))]
#[rapx::requires(Init::<u32>(p, 4))]
pub unsafe fn write_before_reading_possible_dynamic_slot(p: *mut u32, index: usize) -> u32 {
    let other = [0];
    let view = unsafe { std::slice::from_raw_parts(p, 4) };
    let mut slots: [&[u32]; 2] = [&other; 2];
    if index < slots.len() {
        slots[index] = view;
        unsafe { *p = 9 };
        slots[0][0]
    } else {
        0
    }
}

#[rapx::verify]
#[rapx::requires(ValidPtr::<u32>(p, 4))]
#[rapx::requires(Init::<u32>(p, 4))]
pub unsafe fn write_after_changing_dynamic_index(p: *mut u32, mut index: usize) -> u32 {
    let other = [0];
    let view = unsafe { std::slice::from_raw_parts(p, 4) };
    let mut slots: [&[u32]; 2] = [&other; 2];
    if index < slots.len() {
        slots[index] = view;
        index = 1 - index;
        unsafe { *p = 9 };
        slots[index][0]
    } else {
        0
    }
}

#[rapx::verify]
#[rapx::requires(ValidPtr::<u32>(p, 4))]
#[rapx::requires(Init::<u32>(p, 4))]
pub unsafe fn write_before_reading_repeated_fixed_slot(p: *mut u32) -> u32 {
    let view = unsafe { std::slice::from_raw_parts(p, 4) };
    let slots = [view; 2];
    unsafe { *p = 9 };
    slots[0][0]
}

#[rapx::verify]
#[rapx::requires(ValidPtr::<u32>(p, 4))]
#[rapx::requires(Init::<u32>(p, 4))]
pub unsafe fn write_before_reading_repeated_dynamic_slot(p: *mut u32, index: usize) -> u32 {
    let view = unsafe { std::slice::from_raw_parts(p, 4) };
    let slots = [view; 2];
    if index < slots.len() {
        unsafe { *p = 9 };
        slots[index][0]
    } else {
        0
    }
}

#[rapx::verify]
#[rapx::requires(ValidPtr::<u32>(p, 4))]
#[rapx::requires(Init::<u32>(p, 4))]
pub unsafe fn write_before_reading_large_repeat(p: *mut u32) -> u32 {
    let view = unsafe { std::slice::from_raw_parts(p, 4) };
    let slots = [view; 64];
    unsafe { *p = 9 };
    slots[0][0]
}

#[rapx::verify]
#[rapx::requires(ValidPtr::<u32>(p, 4))]
#[rapx::requires(Init::<u32>(p, 4))]
pub unsafe fn check_slice_slot_via_get(p: *mut u32) -> u32 {
    let view = unsafe { std::slice::from_raw_parts(p, 4) };
    let slots = [view; 2];
    let borrowed = slots.get(0).unwrap();
    unsafe { *p = 9 };
    borrowed[0]
}

#[rapx::verify]
#[rapx::requires(ValidPtr::<u32>(p, 4))]
#[rapx::requires(Init::<u32>(p, 4))]
pub unsafe fn check_slice_slot_via_first(p: *mut u32) -> u32 {
    let view = unsafe { std::slice::from_raw_parts(p, 4) };
    let slots = [view; 2];
    let borrowed = slots.first().unwrap();
    unsafe { *p = 9 };
    borrowed[0]
}

#[inline(never)]
fn select_slot<'a, 'b>(binding: &'a [&'b [u32]; 2]) -> &'a &'b [u32] {
    &binding[0]
}

#[rapx::verify]
#[rapx::requires(ValidPtr::<u32>(p, 4))]
#[rapx::requires(Init::<u32>(p, 4))]
pub unsafe fn check_slice_slot_via_ref_return(p: *mut u32) -> u32 {
    let view = unsafe { std::slice::from_raw_parts(p, 4) };
    let slots = [view; 2];
    let borrowed = select_slot(&slots);
    unsafe { *p = 9 };
    borrowed[0]
}

#[inline(never)]
fn replace_slice<'a>(slot: &mut &'a [u32], value: &'a [u32]) {
    *slot = value;
}

#[rapx::verify]
#[rapx::requires(ValidPtr::<u32>(p, 4))]
#[rapx::requires(Init::<u32>(p, 4))]
pub unsafe fn check_write_after_call_stores_view(p: *mut u32) -> u32 {
    let view = unsafe { std::slice::from_raw_parts(p, 4) };
    let other = [0_u32; 4];
    let mut slot: &[u32] = &other;
    replace_slice(&mut slot, view);
    unsafe { *p = 9 };
    slot[0]
}

struct Wrapper<T>(T);

#[inline(never)]
fn wrap_view(view: &[u32]) -> Wrapper<Wrapper<&[u32]>> {
    Wrapper(Wrapper(view))
}

#[rapx::verify]
#[rapx::requires(ValidPtr::<u32>(p, 4))]
#[rapx::requires(Init::<u32>(p, 4))]
pub unsafe fn check_write_after_call_wraps_view(p: *mut u32) -> u32 {
    let view = unsafe { std::slice::from_raw_parts(p, 4) };
    let wrapped = wrap_view(view);
    unsafe { *p = 9 };
    (wrapped.0).0[0]
}

#[inline(never)]
fn output_slot<'a, 'b>(slots: &'a mut [&'b [u32]; 2]) -> &'a mut &'b [u32] {
    &mut slots[0]
}

#[rapx::verify]
#[rapx::requires(ValidPtr::<u32>(p, 4))]
#[rapx::requires(Init::<u32>(p, 4))]
pub unsafe fn check_write_after_call_stores_into_returned_slot(p: *mut u32) -> u32 {
    let view = unsafe { std::slice::from_raw_parts(p, 4) };
    let other = [0_u32; 4];
    let mut slots: [&[u32]; 2] = [&other; 2];
    let output = output_slot(&mut slots);
    replace_slice(output, view);
    unsafe { *p = 9 };
    slots[0][0]
}

#[rapx::verify]
#[rapx::requires(ValidPtr::<u32>(p, 4))]
#[rapx::requires(Init::<u32>(p, 4))]
pub unsafe fn check_write_after_call_stores_into_get_mut_slot(p: *mut u32) -> u32 {
    let view = unsafe { std::slice::from_raw_parts(p, 4) };
    let other = [0_u32; 4];
    let mut slots: [&[u32]; 2] = [&other; 2];
    let output = slots.get_mut(0).unwrap();
    replace_slice(output, view);
    unsafe { *p = 9 };
    slots[0][0]
}

#[rapx::verify]
#[rapx::requires(ValidPtr::<u32>(p, 4))]
#[rapx::requires(Init::<u32>(p, 4))]
pub unsafe fn check_direct_store_into_returned_slot(p: *mut u32) -> u32 {
    let view = unsafe { std::slice::from_raw_parts(p, 4) };
    let other = [0_u32; 4];
    let mut slots: [&[u32]; 2] = [&other; 2];
    let output = output_slot(&mut slots);
    *output = view;
    unsafe { *p = 9 };
    slots[0][0]
}

#[rapx::verify]
#[rapx::requires(ValidPtr::<u32>(p, 4))]
#[rapx::requires(Init::<u32>(p, 4))]
pub unsafe fn check_direct_store_into_get_mut_slot(p: *mut u32) -> u32 {
    let view = unsafe { std::slice::from_raw_parts(p, 4) };
    let other = [0_u32; 4];
    let mut slots: [&[u32]; 2] = [&other; 2];
    let output = slots.get_mut(0).unwrap();
    *output = view;
    unsafe { *p = 9 };
    slots[0][0]
}

#[rapx::verify]
#[rapx::requires(ValidPtr::<u32>(p, 4))]
#[rapx::requires(Init::<u32>(p, 4))]
pub unsafe fn write_before_reading_boxed_slice_slot(p: *mut u32) -> u32 {
    let view = unsafe { std::slice::from_raw_parts(p, 4) };
    let mut slot: Box<&[u32]> = Box::new(&[]);
    *slot = view;
    unsafe { *p = 9 };
    (*slot)[0]
}

#[rapx::verify]
#[rapx::requires(ValidPtr::<u32>(p, 4))]
#[rapx::requires(Init::<u32>(p, 4))]
pub unsafe fn write_before_reading_boxed_slice_value(p: *mut u32) -> u32 {
    let view = unsafe { std::slice::from_raw_parts(p, 4) };
    let slot = Box::new(view);
    unsafe { *p = 9 };
    (*slot)[0]
}

#[inline(never)]
fn pass_box<T>(value: Box<T>) -> Box<T> {
    value
}

#[inline(never)]
fn box_slice(value: &[u32]) -> Box<&[u32]> {
    Box::new(value)
}

#[rapx::verify]
#[rapx::requires(ValidPtr::<u32>(p, 4))]
#[rapx::requires(Init::<u32>(p, 4))]
pub unsafe fn write_before_reading_box_passed_through_call(p: *mut u32) -> u32 {
    let view = unsafe { std::slice::from_raw_parts(p, 4) };
    let slot = pass_box(Box::new(view));
    unsafe { *p = 9 };
    (*slot)[0]
}

#[rapx::verify]
#[rapx::requires(ValidPtr::<u32>(p, 4))]
#[rapx::requires(Init::<u32>(p, 4))]
pub unsafe fn write_before_reading_box_created_by_wrapper(p: *mut u32) -> u32 {
    let view = unsafe { std::slice::from_raw_parts(p, 4) };
    let slot = box_slice(view);
    unsafe { *p = 9 };
    (*slot)[0]
}

#[rapx::verify]
#[rapx::requires(ValidPtr::<u32>(p, 4))]
#[rapx::requires(Init::<u32>(p, 4))]
pub unsafe fn write_before_implicit_drop_of_boxed_reference(p: *mut u32) {
    let view = unsafe { std::slice::from_raw_parts(p, 4) };
    let _slot = Box::new(view);
    unsafe { *p = 9 };
}

#[rapx::verify]
#[rapx::requires(ValidPtr::<u32>(p, 4))]
#[rapx::requires(Init::<u32>(p, 4))]
pub unsafe fn write_before_explicit_drop_of_boxed_reference(p: *mut u32) {
    let view = unsafe { std::slice::from_raw_parts(p, 4) };
    let slot = Box::new(view);
    unsafe { *p = 9 };
    drop(slot);
}

struct ReadsSliceOnDrop<'a>(&'a [u32]);

impl Drop for ReadsSliceOnDrop<'_> {
    fn drop(&mut self) {
        std::hint::black_box(self.0[0]);
    }
}

#[rapx::verify]
#[rapx::requires(ValidPtr::<u32>(p, 4))]
#[rapx::requires(Init::<u32>(p, 4))]
pub unsafe fn write_before_drop_that_reads_slice(p: *mut u32) {
    let view = unsafe { std::slice::from_raw_parts(p, 4) };
    let _slot = Box::new(ReadsSliceOnDrop(view));
    unsafe { *p = 9 };
}

#[inline(never)]
fn ignore_slice(_: &[u32]) {}

#[rapx::verify]
#[rapx::requires(ValidPtr::<u32>(p, 4))]
#[rapx::requires(Init::<u32>(p, 4))]
pub unsafe fn write_before_passing_unused_slice(p: *mut u32) {
    let view = unsafe { std::slice::from_raw_parts(p, 4) };
    unsafe { *p = 9 };
    ignore_slice(view);
}

#[rapx::verify]
#[rapx::requires(ValidPtr::<u32>(p, 4))]
#[rapx::requires(Init::<u32>(p, 4))]
pub unsafe fn write_before_drop_of_nested_boxed_reference(p: *mut u32) {
    let view = unsafe { std::slice::from_raw_parts(p, 4) };
    let slot = Wrapper(Box::new(view));
    unsafe { *p = 9 };
    drop(slot);
}

#[rapx::verify]
#[rapx::requires(ValidPtr::<u32>(p, 4))]
#[rapx::requires(Init::<u32>(p, 4))]
pub unsafe fn write_before_moving_reference_into_box(p: *mut u32) {
    let view = unsafe { std::slice::from_raw_parts(p, 4) };
    unsafe { *p = 9 };
    let _slot = Box::new(view);
}

#[rapx::verify]
#[rapx::requires(ValidPtr::<u32>(p, 4))]
#[rapx::requires(Init::<u32>(p, 4))]
pub unsafe fn write_before_reading_through_new_box(p: *mut u32) -> u32 {
    let view = unsafe { std::slice::from_raw_parts(p, 4) };
    unsafe { *p = 9 };
    let slot = Box::new(view);
    (*slot)[0]
}

#[inline(never)]
fn box_view_without_reading(view: &[u32]) -> Box<&[u32]> {
    Box::new(view)
}

#[rapx::verify]
#[rapx::requires(ValidPtr::<u32>(p, 4))]
#[rapx::requires(Init::<u32>(p, 4))]
pub unsafe fn write_before_wrapping_unused_reference(p: *mut u32) {
    let view = unsafe { std::slice::from_raw_parts(p, 4) };
    unsafe { *p = 9 };
    let _slot = box_view_without_reading(view);
}

#[rapx::verify]
#[rapx::requires(ValidPtr::<u32>(p, 4))]
#[rapx::requires(Init::<u32>(p, 4))]
pub unsafe fn write_before_wrapping_then_reading_reference(p: *mut u32) -> u32 {
    let view = unsafe { std::slice::from_raw_parts(p, 4) };
    unsafe { *p = 9 };
    let slot = box_view_without_reading(view);
    (*slot)[0]
}

#[rapx::verify]
#[rapx::requires(ValidPtr::<u32>(p, 4))]
#[rapx::requires(Init::<u32>(p, 4))]
pub unsafe fn write_before_passing_reference_to_black_box(p: *mut u32) {
    let view = unsafe { std::slice::from_raw_parts(p, 4) };
    unsafe { *p = 9 };
    std::hint::black_box(view);
}
