struct Packet {
    tag: u32,
    value: u32,
}

// Both functions are marked unsafe solely to include them in SafeDrop's targets.
pub unsafe fn read_before_take(input: u8) -> u32 {
    let mut owner = Some(Box::new(Packet { tag: 31, value: 73 }));
    let packet = owner.as_deref().unwrap();
    let result = packet.tag ^ packet.value;
    if input == 2 {
        drop(owner.take());
    }
    result
}

pub unsafe fn read_if_retained(input: u8) -> u32 {
    let mut owner = Some(Box::new(Packet { tag: 31, value: 73 }));
    if input == 2 {
        drop(owner.take());
    }
    match owner.as_deref() {
        Some(packet) => packet.tag ^ packet.value,
        None => 0,
    }
}
