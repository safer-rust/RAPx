#[derive(Clone, Copy)]
struct Packet {
    tag: u32,
    value: u32,
}

fn run(input: u8) -> u32 {
    let mut owner = Box::new(Packet { tag: 31, value: 73 });
    let p: *mut Packet = &mut *owner;
    if input == 2 {
        drop(owner);
    }
    let packet = unsafe { p.read() };
    packet.tag ^ packet.value
}

fn main() {
    let input: u8 = std::env::args()
        .nth(1)
        .and_then(|s| s.parse().ok())
        .unwrap_or(2);
    println!("{}", run(input));
}
