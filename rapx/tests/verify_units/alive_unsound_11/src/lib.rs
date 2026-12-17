#![feature(register_tool)]
#![register_tool(rapx)]

// The reference in `Some` points to `local`, which dies when the function
// returns.
#[rapx::verify]
pub fn unsound_first_chunk_of_local(s: &[u32; 4]) -> Option<&[u32; 2]> {
    let local = *s;
    if local[0] == 0 {
        return None;
    }
    Some(unsafe { &*local.as_ptr().cast::<[u32; 2]>() })
}

// The same with a `&mut` in a tuple inside `Some`.
#[rapx::verify]
pub fn unsound_split_first_of_local(s: &mut [u32; 4]) -> Option<(&mut u32, usize)> {
    let mut local = *s;
    let p: *mut u32 = local.as_mut_ptr();
    Some((unsafe { &mut *p }, 3))
}

// The same with the reference in `Err`.
#[rapx::verify]
pub fn unsound_err_of_local(s: &[u32; 4]) -> Result<u32, &u32> {
    let local = *s;
    let p: *const u32 = local.as_ptr();
    if local[0] == 0 {
        Err(unsafe { &*p })
    } else {
        Ok(local[0])
    }
}

pub struct View<'a> {
    pub first: &'a u32,
    pub len: usize,
}

// The same with the reference in a struct inside `Some`.
#[rapx::verify]
pub fn unsound_view_of_local(s: &[u32; 4]) -> Option<View<'_>> {
    let local = *s;
    let p: *const u32 = local.as_ptr();
    Some(View {
        first: unsafe { &*p },
        len: 4,
    })
}

pub enum Ends<'a> {
    Both(&'a u32, &'a u32),
    Empty,
}

// The same with the reference in the second field of an enum variant.
#[rapx::verify]
pub fn unsound_ends_of_local(s: &[u32; 4]) -> Ends<'_> {
    let local = *s;
    let p: *const u32 = local.as_ptr();
    if local[0] == 0 {
        Ends::Empty
    } else {
        Ends::Both(&s[0], unsafe { &*p.add(3) })
    }
}
