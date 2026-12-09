#![allow(dead_code)]

struct Unused {
    first: usize,
    second: usize,
}

struct UnusedWithImpl { value: usize }
impl UnusedWithImpl {
    fn new() -> Self { Self { value: 1 } }
}

struct SignatureUse { first: usize, second: usize }
fn accepts_signature(_: SignatureUse) {}

struct Single { value: usize }
pub fn use_single() -> usize { Single { value: 3 }.value }

struct TupleSingle(usize);
pub fn use_tuple() -> usize { TupleSingle(4).0 }

struct Associated { value: usize }
impl Associated {
    fn new() -> Self { Self { value: 5 } }
}
pub fn use_associated() -> usize { Associated::new().value }

pub struct PublicSingle { pub value: usize }

#[repr(C)]
pub struct StableLayout { pub value: usize }

#[repr(transparent)]
pub struct Transparent(usize);

struct Marker(std::marker::PhantomData<usize>);
