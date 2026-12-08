#![allow(dead_code)]

pub fn unused_public() {}

pub fn used_public() {}

fn main() {
    used_public();
}
