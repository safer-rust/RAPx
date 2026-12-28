// Mark the entry point unsafe so SafeDrop analyzes the loop.
pub unsafe fn no_alias_here(s: &str, v: &Vec<usize>) {
    let mut new_v = vec![];
    for element in v {
        new_v.push(element);
    }
    print!("{s} and {new_v:?}");
    // `print!` uses `format!` which will generate a tuple of (&s, &new_v)
}
