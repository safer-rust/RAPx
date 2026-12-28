// SafeDrop selects functions declared unsafe or containing explicit unsafe
// operations. Mark these test entry points unsafe so their safe bodies are replayed.
pub struct Wrapper {
    data: String,
}

impl Wrapper {
    pub unsafe fn replace_with(&mut self, new_data: String) -> String {
        std::mem::replace(&mut self.data, new_data)
    }
}

#[allow(dropping_copy_types)]
pub unsafe fn tuple_transitive<T, K>(first: T, second: K) {
    drop((&first, &second));
}

pub unsafe fn clone_then_replace(v: &mut Vec<i32>) -> Vec<i32> {
    let result = v.clone();
    *v = Vec::new();
    result
}

pub unsafe fn reassign_field() {
    fn cloned(v: &Wrapper) -> String {
        v.data.clone()
    }
    let mut s = Wrapper {
        data: String::new(),
    };
    s.data = cloned(&s);
}

pub unsafe fn borrow_then_drop() {
    let s = Wrapper {
        data: String::new(),
    };
    let _ = &s;
}

#[allow(unused_assignments)]
pub unsafe fn drop_then_reinitialize() {
    let mut s = String::new();
    loop {
        drop(s);
        s = String::new();
        return;
    }
}

pub unsafe fn drop_taken_vec() {
    let mut a = vec![1, 2];
    drop(std::mem::take(&mut a));
}

struct Borrowed<'a> {
    _data: &'a str,
}

impl Drop for Borrowed<'_> {
    fn drop(&mut self) {}
}

pub unsafe fn drop_borrowed() {
    let a = String::new();
    drop(Borrowed { _data: &a });
}

pub unsafe fn loop_local(n: usize) {
    for _ in 0..n {
        let _s = "x".to_owned();
    }
}

pub unsafe fn collect(out: &mut Vec<u8>, rows: &[Vec<u8>]) {
    for row in rows {
        for byte in row.clone() {
            out.push(byte);
        }
    }
}

pub unsafe fn param_or_local(name: &String) -> usize {
    let h = String::new();
    std::cmp::max(&h, name).len()
}

pub unsafe fn two_locals() -> usize {
    let a = String::new();
    let b = String::new();
    std::cmp::max(&a, &b).len()
}

pub struct Fields {
    pub a: String,
    pub b: String,
    pub c: String,
}

pub unsafe fn partial_move(v: Fields) -> String {
    v.a
}

pub unsafe fn walk(n: usize) -> Vec<u8> {
    let mut current = Vec::new();
    for _ in 0..n {
        current = Vec::new();
    }
    current
}

pub unsafe fn pick(first: Vec<u8>) -> Vec<u8> {
    if first.is_empty() { Vec::new() } else { first }
}

pub unsafe fn total(items: &[u32]) -> u32 {
    items.iter().map(|x| x + 1).sum()
}
