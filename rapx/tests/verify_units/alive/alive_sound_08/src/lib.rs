#![feature(register_tool)]
#![register_tool(rapx)]

// `<[T]>::first_chunk_mut`: the reference in `Some` points into `s`, and
// `None` has no reference to check.
#[rapx::verify]
pub fn sound_first_chunk_mut<T, const N: usize>(s: &mut [T]) -> Option<&mut [T; N]> {
    if s.len() < N {
        None
    } else {
        Some(unsafe { &mut *s.as_mut_ptr().cast::<[T; N]>() })
    }
}

// `Err` has no reference to check.
#[rapx::verify]
pub fn sound_first_or_len<T>(s: &[T]) -> Result<(&T, usize), usize> {
    if s.is_empty() {
        Err(0)
    } else {
        Ok((unsafe { &*s.as_ptr() }, s.len()))
    }
}

// An `Option` that was not built here: the references in it are valid by their
// types.
#[rapx::verify]
pub fn sound_option_param<'a>(
    s: &[u32; 4],
    r: Option<(&'a u32, &'a [u32])>,
) -> Option<(&'a u32, &'a [u32])> {
    if unsafe { *s.as_ptr() } == 0 { None } else { r }
}

// `get` is generic over the index, so the reference it returns has the type
// `&I::Output`.
#[rapx::verify]
pub fn sound_option_from_get<T>(s: &[T], i: usize) -> Option<&T> {
    if i == 0 && !s.is_empty() {
        Some(unsafe { &*s.as_ptr() })
    } else {
        s.get(i)
    }
}

pub struct View<'a> {
    pub head: &'a [u32],
    pub tail: &'a [u32],
}

// Both references in the struct point into `s`.
#[rapx::verify]
pub fn sound_split_view(s: &[u32; 4]) -> View<'_> {
    let p = s.as_ptr();
    unsafe {
        View {
            head: std::slice::from_raw_parts(p, 1),
            tail: std::slice::from_raw_parts(p.add(1), 3),
        }
    }
}

// The slices come from a parameter and a constant, so they are valid by their
// types.
#[rapx::verify]
pub fn sound_received_slices<'a>(s: &[u32; 4], v: View<'a>) -> View<'a> {
    if unsafe { *s.as_ptr() } == 0 {
        View {
            head: v.tail,
            tail: &[1, 2],
        }
    } else {
        v
    }
}

pub enum Ends<'a> {
    Both(&'a u32, &'a u32),
    Empty,
}

// Both fields of the variant point into `s`.
#[rapx::verify]
pub fn sound_ends(s: &[u32; 4]) -> Ends<'_> {
    if s[0] == 0 {
        Ends::Empty
    } else {
        Ends::Both(&s[0], unsafe { &*s.as_ptr().add(3) })
    }
}
