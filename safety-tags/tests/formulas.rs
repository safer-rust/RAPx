use safety_tags::formula::*;
use safety_tags::spec::{Allocated, InBound, Init, NonOverlap, Size, Typed};

struct Concrete;
impl Logic for Concrete {
    type Int = i128;
    type Bool = bool;
    fn zero(&self) -> i128 {
        0
    }
    fn truth(&self) -> bool {
        true
    }
    fn add(&self, a: &i128, b: &i128) -> i128 {
        a + b
    }
    fn sub(&self, a: &i128, b: &i128) -> i128 {
        a - b
    }
    fn mul(&self, a: &i128, b: &i128) -> i128 {
        a * b
    }
    fn equal(&self, a: &i128, b: &i128) -> bool {
        a == b
    }
    fn less(&self, a: &i128, b: &i128) -> bool {
        a < b
    }
    fn at_most(&self, a: &i128, b: &i128) -> bool {
        a <= b
    }
}

#[test]
fn init_checks_prefix_bounds_and_whole_object_evidence() {
    assert!(Init::prefix_len(&Concrete, &4, &3));
    assert!(!Init::prefix_len(&Concrete, &4, &5));
    assert!(Init::whole(true, false, false));
    assert!(!Init::whole(true, true, false));
    assert_eq!(safety_tags::spec::PropertyKind::Init.predicate(), None);
}

#[test]
fn sizes_and_bounds() {
    let d = &Concrete;
    assert!(Size::bytes(d, &4, &4));
    assert!(!Size::bytes(d, &4, &3));
    assert!(InBound::index(d, &3, &4));
    assert!(!InBound::index(d, &4, &4));
    assert!(InBound::range(d, &4, &4, &4));
    assert!(!InBound::range(d, &3, &2, &4));
    assert!(!InBound::range(d, &0, &5, &4));
    for p in 9..=15 {
        for n in 0..=5 {
            assert_eq!(
                InBound::within(d, &10, &4, &p, &n, false),
                p >= 10 && p + n <= 14
            );
            assert_eq!(
                InBound::within(d, &10, &4, &p, &n, true),
                p - n >= 10 && p <= 14
            );
        }
    }
}

#[test]
fn byte_ranges_match_explicit_byte_sets() {
    for a in 0..5 {
        for b in 0..5 {
            for n in 0..5 {
                for m in 0..5 {
                    let intersects = (a..a + n).any(|i| (b..b + m).contains(&i));
                    assert_eq!(NonOverlap::regions(&Concrete, &a, &n, &b, &m), !intersects);
                }
            }
        }
    }
    assert!(NonOverlap::elements(&Concrete, &0, &8, &4, &2));
    assert!(!NonOverlap::elements(&Concrete, &0, &7, &4, &2));
}

#[test]
fn index_ranges_include_open_ends_and_interior_empty_ranges() {
    let d = &Concrete;
    assert!(NonOverlap::index_overlap(d, (&0, Some(&4)), (&2, Some(&2))));
    assert!(!NonOverlap::index_overlap(d, (&0, Some(&4)), (&4, None)));
    assert!(!NonOverlap::index_overlap(d, (&4, None), (&0, Some(&4))));
    assert!(NonOverlap::index_overlap(d, (&0, None), (&4, None)));
}

#[test]
fn allocation_and_prefix_coverage_agree_for_unsigned_offsets() {
    let d = &Concrete;
    for size in [0, 1, 8, u64::MAX] {
        for offset in [0, 1, 7, 8, u64::MAX] {
            for bytes in [0, 1, 8, u64::MAX] {
                let fits = offset <= size && bytes <= size - offset;
                assert_eq!(Allocated::covers_at(size, offset, bytes), fits);
                let (size, offset, bytes) =
                    (i128::from(size), i128::from(offset), i128::from(bytes));
                assert_eq!(
                    Allocated::covers(d, &10, &size, &(10 + offset), &bytes),
                    fits
                );
                assert_eq!(Init::prefix(d, &size, &offset, &bytes), fits);
            }
        }
    }
    assert!(!Allocated::covers(d, &10, &8, &9, &2));
    assert!(!Allocated::covers(d, &10, &8, &11, &-1));
    assert!(!Init::prefix(d, &4, &-1, &2));
    assert!(!Init::prefix(d, &4, &1, &-1));
}

#[test]
fn initialized_bytes_require_whole_elements() {
    let d = &Concrete;
    assert_eq!(byte_len(d, &0, &4), 0);
    assert_eq!(byte_len(d, &3, &0), 0);
    for offset in 0..=13 {
        for count in 0..=4 {
            let fits = offset % 4 == 0 && offset / 4 + count <= 3;
            assert_eq!(
                Init::at_byte(d, &3, &offset, &count, &4, &(offset % 4)),
                fits
            );
        }
    }
}

#[test]
fn typed_requires_matching_evidence() {
    assert!(Typed::direct("u8", "u8", None, None));
    assert!(Typed::direct("u8", "[u8]", Some("u8"), None));
    assert!(Typed::direct("MaybeUninit<T>", "T", None, Some("T")));
    assert!(!Typed::direct("MaybeUninit<T>", "T", None, None));
    assert!(!Typed::direct("u8", "bool", None, Some("u8")));
    assert!(!Typed::direct("u8", "[u16]", Some("u16"), None));
}

impl safety_tags::strings::ByteLogic for Concrete {
    fn byte(&self, value: u8) -> i128 {
        i128::from(value)
    }

    fn choose(&self, test: &bool, yes: &i128, no: &i128) -> i128 {
        if *test { *yes } else { *no }
    }
}

#[test]
fn utf8_matches_rust_on_short_inputs_and_lead_boundaries() {
    fn check<const N: usize>(bytes: [u8; N]) {
        assert_eq!(
            safety_tags::spec::ValidString::valid(&Concrete, &bytes.map(i128::from)),
            std::str::from_utf8(&bytes).is_ok(),
            "{bytes:x?}"
        );
    }
    check([]);
    for first in 0..=255 {
        check([first]);
        for second in 0..=255 {
            check([first, second]);
            if first >= 0xe0 {
                check([first, second, 0x80]);
                check([first, second, 0xbf, 0xbf]);
            }
        }
    }
    check(*"aé中🦀".as_bytes().first_chunk::<10>().unwrap());
    check([0xf0, 0x90, 0x80, 0x7f]);
    check([0xe0, 0xa0, 0xc0]);
    assert!(!safety_tags::spec::ValidString::valid(&Concrete, &[-1]));
}

#[test]
fn nul_position_depends_on_the_c_string_form() {
    use safety_tags::strings::CStrMode::{Exact, Payload, Prefix};
    for len in 0..=8 {
        for mask in 0..(1 << len) {
            let bytes: Vec<u8> = (0..len)
                .map(|i| if mask & (1 << i) == 0 { 0 } else { 255 })
                .collect();
            assert_eq!(
                Payload.valid(&bytes),
                std::ffi::CString::new(bytes.clone()).is_ok()
            );
            assert_eq!(
                Prefix.valid(&bytes),
                std::ffi::CStr::from_bytes_until_nul(&bytes).is_ok()
            );
            assert_eq!(
                Exact.valid(&bytes),
                std::ffi::CStr::from_bytes_with_nul(&bytes).is_ok()
            );
        }
    }
}

#[test]
fn partial_cstr_evidence_only_constrains_selected_bytes() {
    use safety_tags::{spec::ValidCString, strings::CStrMode};
    let violates =
        |end, nul| ValidCString::violation(&Concrete, CStrMode::Exact, &end, &3, nul).unwrap();
    assert!(violates(1, true));
    assert!(!violates(2, false));
    assert!(!violates(3, true));
    assert!(violates(3, false));
    assert!(!violates(4, true));
    assert!(!violates(4, false));
}

#[test]
fn normalized_slice_bounds_agree_with_rust() {
    use safety_tags::spec::SliceSelection::{Element, Range};
    let d = &Concrete;
    for len in 0..=5 {
        let data = vec![(); len];
        let n = len as i128;
        let accepts = |selection| InBound::slice(d, &selection, &n);
        assert!(accepts(Range {
            start: 0,
            end: None
        }));
        for start in 0..=6 {
            let i = start as i128;
            assert_eq!(accepts(Element(i)), data.get(start).is_some());
            assert_eq!(
                accepts(Range {
                    start: i,
                    end: None
                }),
                data.get(start..).is_some()
            );
            assert_eq!(
                accepts(Range {
                    start: 0,
                    end: Some(i)
                }),
                data.get(..start).is_some()
            );
            assert_eq!(
                accepts(Range {
                    start: 0,
                    end: Some(i + 1)
                }),
                data.get(..=start).is_some()
            );
            assert_eq!(InBound::prefix(d, &i, &n), data.get(..start).is_some());
            assert_eq!(
                InBound::nonempty_range(d, &i, &(i + 1), &n),
                data.get(start).is_some()
            );
            for end in 0..=6 {
                let j = end as i128;
                assert_eq!(
                    accepts(Range {
                        start: i,
                        end: Some(j)
                    }),
                    data.get(start..end).is_some()
                );
                assert_eq!(
                    InBound::nonempty_range(d, &i, &j, &n),
                    start < end && data.get(start..end).is_some()
                );
                assert_eq!(
                    accepts(Range {
                        start: i,
                        end: Some(j + 1)
                    }),
                    data.get(start..=end).is_some()
                );
                if start <= end {
                    let mut exhausted = start..=end;
                    while exhausted.next().is_some() {}
                    assert_eq!(
                        accepts(Range {
                            start: j + 1,
                            end: Some(j + 1)
                        }),
                        data.get(exhausted).is_some()
                    );
                }
            }
        }
    }
}

#[test]
fn loop_init_needs_both_logical_length_and_typed_evidence() {
    let d = &Concrete;
    for len in 0..=4 {
        for n in -1..=5 {
            assert_eq!(Init::prefix_len(d, &len, &n), (0..=len).contains(&n));
            assert_eq!(Init::established(d, &len, &n, None), n == 0);
            for initialized in 0..=5 {
                assert_eq!(
                    Init::established(d, &len, &n, Some(&initialized)),
                    (0..=len.min(initialized)).contains(&n)
                );
            }
        }
    }
}

#[test]
fn typed_writes_require_an_initialized_base_and_checked_extent() {
    for initialized in [false, true] {
        for offset in [None, Some(0), Some(1)] {
            let evidence = Typed::written_at_base(initialized, offset, Some("T"));
            assert_eq!(
                Typed::direct("MaybeUninit<T>", "T", None, evidence),
                initialized && offset == Some(0)
            );
        }
    }
    assert!(Allocated::covers_at(u64::MAX, u64::MAX - 1, 1));
    assert!(!Allocated::covers_at(u64::MAX, u64::MAX - 1, 2));
}

#[test]
fn non_overlap_distinguishes_root_and_range_evidence() {
    assert!(NonOverlap::distinct_roots(Some(1), Some(2)));
    assert!(!NonOverlap::distinct_roots(Some(1), Some(1)));
    assert!(!NonOverlap::distinct_roots(Some(1), None));
    assert!(!NonOverlap::distinct_roots(None, Some(1)));
    assert!(!NonOverlap::distinct_roots::<u32>(None, None));
    let d = &Concrete;
    assert!(NonOverlap::regions(d, &0, &4, &2, &0));
    assert!(NonOverlap::index_overlap(d, (&0, Some(&4)), (&2, Some(&2))));
    assert!(NonOverlap::elements(d, &2, &2, &0, &4));
}

impl safety_tags::predicate::AddressLogic for Concrete {
    fn constant(&self, n: u64) -> i128 {
        n.into()
    }
    fn remainder(&self, address: &i128, alignment: &i128) -> i128 {
        address % alignment
    }
}

#[test]
fn address_comparisons_accept_nonzero_constants() {
    use safety_tags::predicate::{AddressPredicate, Comparison};
    let eq = AddressPredicate::Address(Comparison::Eq(8));
    let ne = AddressPredicate::Remainder(Comparison::Ne(1));
    assert_eq!(eq.evaluate(&Concrete, &8, None), Some(true));
    assert_eq!(ne.evaluate(&Concrete, &9, Some(&4)), Some(false));
    assert_eq!(ne.evaluate(&Concrete, &9, None), None);
}

#[test]
fn address_predicates_use_the_declared_comparison() {
    use safety_tags::PropertyKind::{Align, NonNull, Null};
    let d = &Concrete;
    for p in [0, 1, 4, 6, 8, i128::from(u64::MAX)] {
        assert_eq!(
            Null.predicate().unwrap().evaluate(d, &p, None),
            Some(p == 0)
        );
        assert_eq!(
            NonNull.predicate().unwrap().evaluate(d, &p, None),
            Some(p != 0)
        );
        let align = Align.predicate().unwrap();
        assert_eq!(align.evaluate(d, &p, None), None);
        assert_eq!(align.evaluate(d, &p, Some(&4)), Some(p % 4 == 0));
    }
}

#[test]
fn unknown_size_is_not_zero_or_dynamically_sized() {
    assert_eq!(Size::keyword("sized", None, false), None);
    assert_eq!(Size::keyword("sized", Some(0), false), Some(false));
    assert_eq!(Size::keyword("sized", Some(1), false), Some(true));
    assert_eq!(Size::keyword("unsized", None, false), None);
    assert_eq!(Size::keyword("unsized", None, true), Some(true));
    assert!(!Size::fits_fields(3, [None, Some(4)]));
    assert!(Size::fits_fields(4, [None, Some(4)]));
}

#[test]
fn c_string_range_evidence_matches_concrete_bytes() {
    use safety_tags::{
        spec::ValidCString,
        strings::CStrInput::{Exact, Payload, Prefix},
    };
    // Every possible location of zero bytes in and around a trusted range.
    for mask in 0..64 {
        let bytes: Vec<_> = (0..6).map(|i| ((mask >> i) & 1) as u8).collect();
        for len in 0..=5 {
            for known in [Exact(len), Payload(len), Prefix] {
                if !known.mode().valid(&bytes[1..1 + len as usize]) {
                    continue;
                }
                for start in 0..=6 {
                    for n in 0..=6 - start {
                        for request in [Exact(n), Payload(n), Prefix] {
                            let Some(result) = ValidCString::evidence(
                                &Concrete,
                                &start,
                                &request,
                                &1,
                                &known,
                                |b| b,
                            ) else {
                                continue;
                            };
                            let end = request.length().map_or(6, |len| start + len);
                            assert_eq!(
                                result,
                                request.mode().valid(&bytes[start as usize..end as usize])
                            );
                        }
                    }
                }
            }
        }
    }
    assert_eq!(
        ValidCString::evidence(&Concrete, &2, &Exact(2), &1, &Exact(3), |b| b),
        Some(true)
    );
    assert_eq!(
        ValidCString::evidence(&Concrete, &1, &Payload(3), &1, &Exact(3), |b| b),
        Some(false)
    );
    assert_eq!(
        ValidCString::evidence(&Concrete, &1, &Exact(3), &1, &Prefix, |b| b),
        None
    );
}

#[test]
fn string_inputs_do_not_guess_missing_lengths() {
    use safety_tags::spec::{ValidCString, ValidString};
    assert!(ValidCString::input(&[0, 0], |_| None::<usize>, |_| None).is_none());
    assert!(ValidCString::input(&[0, 0, 0], |_| Some(1), |_| None).is_none());
    assert!(ValidString::input(&[0, 0, 0], |_| None::<usize>).is_none());
    assert!(ValidString::same_range(&Concrete, &1, &3, &1, &3));
    assert!(!ValidString::same_range(&Concrete, &1, &2, &1, &3));
    assert!(!ValidString::same_range(&Concrete, &2, &3, &1, &3));
}

#[test]
fn bounded_byte_violations_agree_with_complete_strings() {
    use safety_tags::{
        spec::ValidCString,
        strings::CStrMode::{Exact, Payload, Prefix},
    };
    for mask in 0..64 {
        let bytes: Vec<_> = (0..6).map(|i| ((mask >> i) & 1) as u8).collect();
        for len in 1..=6 {
            for mode in [Exact, Payload] {
                let invalid = bytes.iter().enumerate().any(|(i, b)| {
                    ValidCString::violation(&Concrete, mode, &(i as i128 + 1), &len, *b == 0)
                        .unwrap()
                });
                assert_eq!(invalid, !mode.valid(&bytes[..len as usize]));
            }
        }
    }
    assert_eq!(
        ValidCString::violation(&Concrete, Prefix, &1, &3, false),
        None
    );
}

#[test]
fn index_domains_and_slice_metadata() {
    use safety_tags::spec::{IndexInBound, IndicesDisjoint, IndicesInBound, SliceOffset};
    let d = &Concrete;
    assert!(IndexInBound::range(d, &4, &4, &4, true));
    assert!(!IndexInBound::range(d, &4, &4, &4, false));
    assert!(!IndexInBound::range(d, &3, &2, &4, true));
    assert!(IndicesInBound::prefix(d, &0, &0));
    assert!(!IndicesInBound::prefix(d, &-1, &4));
    assert!(!IndicesInBound::prefix(d, &5, &4));
    assert!(IndicesInBound::member(d, &3, &4));
    assert!(!IndicesInBound::member(d, &4, &4));
    assert!(IndicesDisjoint::ranges(d, (&0, Some(&2)), (&2, None)));
    assert!(!IndicesDisjoint::ranges(d, (&0, Some(&3)), (&2, None)));
    assert!(!IndicesDisjoint::opaque(false, true));
    assert!(!IndicesDisjoint::opaque(true, false));
    assert!(IndicesDisjoint::opaque(false, false));
    assert!(SliceOffset::within(d, &4, Some(&0), &4));
    assert!(!SliceOffset::within(d, &4, None, &4));
    assert!(!SliceOffset::within(d, &0, Some(&-1), &4));
    assert!(!SliceOffset::within(d, &-1, Some(&2), &4));
    assert!(!SliceOffset::within(d, &3, Some(&2), &4));
    assert!(SliceOffset::matches(d, &10, &10, None));
    assert!(!SliceOffset::matches(d, &10, &10, Some((&1, &2))));
    assert!(!SliceOffset::matches(d, &10, &11, Some((&2, &2))));
}

#[test]
fn writes_require_permission_in_every_scope() {
    use safety_tags::spec::WriteAccess;
    assert!(WriteAccess::within(&Concrete, &2, &2, &(2..4)));
    assert!(!WriteAccess::within(&Concrete, &2, &3, &(2..4)));
    assert!(!WriteAccess::within(&Concrete, &1, &1, &(2..4)));
    assert_eq!(WriteAccess::check(true, true, [None]), Some(true));
    assert_eq!(WriteAccess::check(false, true, []), Some(false));
    assert_eq!(WriteAccess::check(false, false, [None, Some(true)]), None);
    assert_eq!(
        WriteAccess::check(false, false, [None, Some(false)]),
        Some(false)
    );
    assert_eq!(WriteAccess::check(false, false, [Some(true)]), Some(true));
}

#[test]
fn variants_and_numeric_conditions() {
    use safety_tags::spec::{Unreachable, Unwrap, ValidNum};
    assert!(!Unreachable::condition(&Concrete));
    assert!(Unwrap::matches(&Concrete, &7, &7));
    assert!(!Unwrap::matches(&Concrete, &7, &1));
    assert_eq!(ValidNum::all::<bool>([]), None);
    assert_eq!(ValidNum::all([true, false]), Some(false));
    assert_eq!(ValidNum::all([true, true]), Some(true));
}
