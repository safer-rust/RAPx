#![allow(dead_code, unused_assignments, unused_variables)]

#[derive(Eq, PartialEq)]
struct DerivedEq(usize);

fn use_params(mut write_only: usize, unused: usize, read: usize) -> usize {
    write_only = 1;
    read
}

pub fn public_callback_arg(_prefix: &str) {}

fn ignored_generic<T: Copy>(unused: T, input: usize, transform: impl Fn(usize) -> usize) -> usize {
    transform(input)
}

fn write_tuple_field(mut pair: (usize, usize), keep: usize) -> usize {
    pair.0 = 9;
    keep
}

fn write_through_ref_param(target: &mut usize) {
    *target = 1;
}

fn write_through_mut_borrow_param(mut value: usize) {
    let target = &mut value;
    *target = 1;
}

fn cfg_body_fallback(key: &str, fallback: &str) -> String {
    #[cfg(test)]
    { fallback.to_string() }
    #[cfg(not(test))]
    { key.to_string() }
}

fn cfg_mixed_unused(key: &str, fallback: &str, unused: usize) -> String {
    #[cfg(test)]
    { fallback.to_string() }
    #[cfg(not(test))]
    { key.to_string() }
}

#[cfg(not(test))]
fn cfg_test_seam(_value: usize) {}
#[cfg(test)]
fn cfg_test_seam(value: usize) { let _ = value; }
fn use_cfg_test_seam() { cfg_test_seam(1); }

trait UnusedParamTrait {
    fn inspect(&self, value: usize);
}

struct NoReadA;
struct NoReadB;
impl UnusedParamTrait for NoReadA {
    fn inspect(&self, _value: usize) {}
}
impl UnusedParamTrait for NoReadB {
    fn inspect(&self, _value: usize) {}
}

trait MixedParamTrait {
    fn inspect(&self, value: usize) -> usize;
}
impl MixedParamTrait for NoReadA {
    fn inspect(&self, _value: usize) -> usize { 0 }
}
impl MixedParamTrait for NoReadB {
    fn inspect(&self, value: usize) -> usize { value }
}

trait DefaultUnusedParamTrait {
    fn inspect(&self, _value: usize) {}
}
impl DefaultUnusedParamTrait for NoReadA {}

struct FromValue;
impl From<usize> for FromValue {
    fn from(_: usize) -> Self { Self }
}

type UnusedCallback = fn(usize, usize) -> usize;
fn callback_a(_: usize, value: usize) -> usize { value }
fn callback_b(_: usize, value: usize) -> usize { value + 1 }
const CALLBACKS: [UnusedCallback; 2] = [callback_a, callback_b];

type MixedCallback = fn(u64) -> u64;
fn mixed_a(_: u64) -> u64 { 0 }
fn mixed_b(value: u64) -> u64 { value }
const MIXED_CALLBACKS: [MixedCallback; 2] = [mixed_a, mixed_b];

type OpenCallback = fn(i32) -> i32;
fn open_callback(_: i32) -> i32 { 0 }
fn accepts_callback(callback: OpenCallback) -> i32 { callback(1) }
fn use_open_callback() -> i32 { accepts_callback(open_callback) }

type FieldCallback = fn(isize) -> isize;
fn field_callback(_: isize) -> isize { 0 }
pub struct CallbackHolder { pub callback: FieldCallback }
pub fn default_callback_holder() -> CallbackHolder { CallbackHolder { callback: field_callback } }

type VariantCallback = fn(i16) -> i16;
fn variant_callback(_: i16) -> i16 { 0 }
pub enum CallbackVariant { Active(VariantCallback), Empty }
pub fn default_callback_variant() -> CallbackVariant { CallbackVariant::Active(variant_callback) }

fn always_accept(_: usize, _: usize) -> bool { true }
fn run_predicate<F: FnMut(usize, usize) -> bool>(mut predicate: F) -> bool { predicate(1, 2) }
fn use_predicate() -> bool { run_predicate(&mut always_accept) }

struct Receiver;
impl Receiver {
    fn inspect(&self, _: usize) {}
}
