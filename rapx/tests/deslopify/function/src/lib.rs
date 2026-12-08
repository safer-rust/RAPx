#![allow(dead_code)]

fn unused_private() {}

fn unused_recursive(n: usize) {
    if n > 0 { unused_recursive(n - 1); }
}

fn unused_cycle_a() { unused_cycle_b(); }
fn unused_cycle_b() { unused_cycle_a(); }

fn helper_only_in_dead_closure() {}
fn dead_closure_owner() {
    let callback = || helper_only_in_dead_closure();
    callback();
}

fn helper_in_live_closure() {}
pub fn live_closure_owner() {
    let callback = || helper_in_live_closure();
    callback();
}

pub(crate) fn unused_crate_visible() {}

pub fn public_api() {}

#[unsafe(no_mangle)]
extern "C" fn exported_function() {}

#[unsafe(export_name = "deslopify_exported_name")]
extern "C" fn renamed_function() {}

fn used_directly() {}

fn used_as_value() {}

pub fn call_local() {
    used_directly();
    let callback: fn() = used_as_value;
    callback();
}

struct Worker;

impl Worker {
    fn unused_method(&self) {}

    fn used_method(&self) {}
}

pub fn call_method() {
    Worker.used_method();
}

mod private_module {
    pub fn unused_public_inside_private_module() {}
}

macro_rules! generated_function {
    () => {
        fn macro_generated_unused() {}
    };
}
generated_function!();

trait Action {
    fn run(&self);
}

impl Action for Worker {
    fn run(&self) {}
}
