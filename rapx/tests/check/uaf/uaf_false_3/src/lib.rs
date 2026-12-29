// Mark the entry point unsafe so SafeDrop analyzes the loop.
pub unsafe fn no_alias_here(s: &str, v: &Vec<usize>) {
    let mut new_v = vec![];
    for element in v {
        new_v.push(element);
    }
    print!("{s} and {new_v:?}");
    // `print!` uses `format!` which will generate a tuple of (&s, &new_v)
}

// Direct field writes must reach a suspended caller before it reads again.
struct Slot {
    ptr: *mut u8,
}

#[inline(never)]
fn replace(slot: &mut Slot, new: *mut u8) {
    slot.ptr = new;
}

#[inline(never)]
unsafe fn write_replacement(slot: &mut Slot, new: *mut u8) {
    replace(slot, new);
    unsafe { slot.ptr.write_volatile(1) };
}

pub fn use_replacement_after_realloc() {
    use std::alloc::{Layout, alloc, dealloc, realloc};

    unsafe {
        let layout = Layout::new::<u64>();
        let p = alloc(layout);
        if p.is_null() {
            return;
        }
        let mut slot = Slot { ptr: p };
        let q = realloc(p, layout, 16);
        if q.is_null() {
            dealloc(p, layout);
        } else {
            write_replacement(&mut slot, q);
            dealloc(q, Layout::new::<[u64; 2]>());
        }
    }
}
