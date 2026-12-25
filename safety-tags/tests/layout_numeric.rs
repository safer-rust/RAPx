use safety_tags::{
    expression::{interval, term},
    layout::Bits::*,
    numeric::RelOp::*,
    spec::{NoPadding, ValidTransmute},
};

#[test]
fn comparisons_match_rust_for_equal_and_ordered_operands() {
    for a in [-1i128, 0, 1] {
        for b in [-1i128, 0, 1] {
            for (op, expected, symbol) in [
                (Eq, a == b, "=="),
                (Ne, a != b, "!="),
                (Lt, a < b, "<"),
                (Le, a <= b, "<="),
                (Gt, a > b, ">"),
                (Ge, a >= b, ">="),
            ] {
                assert_eq!(op.compare(&a, &b, i128::eq, i128::lt, i128::le), expected);
                assert_eq!(op.to_string(), symbol);
                let parsed = syn::parse_str::<syn::BinOp>(symbol).unwrap();
                assert_eq!(safety_tags::numeric::RelOp::from_binary(&parsed), Some(op));
                assert_eq!(op.for_lhs(false), op);
                assert_eq!(op.for_lhs(true), if op == Lt { Le } else { op });
            }
        }
    }
}

#[test]
fn unknown_and_zero_sizes_are_distinct() {
    let byte = (Some(1), Any);
    assert_eq!(ValidTransmute::check(false, (None, Unknown), byte), None);
    assert_eq!(
        ValidTransmute::check(false, (Some(0), Unknown), byte),
        Some(false)
    );
    assert_eq!(
        ValidTransmute::check(true, (None, Unknown), (None, Unknown)),
        Some(true)
    );
}

#[test]
fn bit_validity_is_directional() {
    let byte = (Some(1), Any);
    let boolean = (Some(1), Restricted);
    assert_eq!(ValidTransmute::check(false, byte, boolean), Some(false));
    assert_eq!(ValidTransmute::check(false, boolean, byte), Some(true));
    assert_eq!(ValidTransmute::check(false, byte, (Some(1), Unknown)), None);
}

#[test]
fn aggregate_padding_includes_nested_and_trailing_bytes() {
    let byte = (Some(1), Some(true));
    assert_eq!(NoPadding::check_fields(Some(2), [byte, byte]), Some(true));
    assert_eq!(NoPadding::check_fields(Some(4), [byte, byte]), Some(false));
    assert_eq!(
        NoPadding::check_fields(Some(4), [(Some(4), Some(false))]),
        Some(false)
    );
    assert_eq!(NoPadding::check_fields(None, [byte]), None);
    assert_eq!(NoPadding::check_fields(Some(0), [(None, Some(true))]), None);
    assert_eq!(
        NoPadding::check_fields(Some(0), [(Some(u64::MAX), Some(true)), byte]),
        None
    );
}

#[test]
fn array_padding_depends_on_presence_of_elements() {
    assert_eq!(
        NoPadding::check_array(Some(0), || unreachable!()),
        Some(true)
    );
    assert_eq!(NoPadding::check_array(Some(1), || Some(false)), Some(false));
    assert_eq!(NoPadding::check_array(None, || Some(false)), None);
    assert_eq!(NoPadding::check_array(None, || Some(true)), Some(true));
}

#[test]
fn subslice_transmute_checks_licenses_and_element_layouts() {
    use safety_tags::spec::SubsliceTransmute;
    let check = |src, dst, license| {
        SubsliceTransmute::check(
            src,
            dst,
            license,
            |_, _| false,
            |ty| *ty != "bool",
            |ty| match *ty {
                "byte" => Some(1),
                "word" => Some(4),
                "unit" => Some(0),
                _ => None,
            },
        )
    };
    assert_eq!(check(Some("byte"), Some("word"), None), Some(true));
    assert_eq!(check(Some("word"), Some("byte"), None), Some(true));
    assert_eq!(check(Some("word"), Some("unit"), None), Some(false));
    assert_eq!(check(Some("byte"), Some("bool"), Some("word")), Some(false));
    assert_eq!(check(Some("byte"), Some("bool"), Some("bool")), Some(true));
    assert_eq!(check(Some("byte"), Some("generic"), None), None);
    assert_eq!(check(Some("generic"), Some("generic"), None), Some(true));
}

#[test]
fn type_obligations_preserve_incomplete_evidence() {
    use safety_tags::spec::{
        AtomicUpdate, ContainNoType, Contains::*, NoInternalMut, NoRawPtr, RefSend, Trait,
        UniInternalMut,
    };
    let unused = || unreachable!();
    assert_eq!(Trait::check("Sized", unused, || false, unused), Some(false));
    assert_eq!(Trait::check("Copy", || false, unused, || true), Some(true));
    assert_eq!(Trait::check("Other", unused, unused, || false), None);
    assert_eq!(ContainNoType::check(Maybe.join(Yes)), Some(false));
    assert_eq!(NoRawPtr::check(Maybe.join(No)), None);
    assert_eq!(RefSend::check(No), Some(true));
    assert!(!NoInternalMut::check(true, unused));
    assert!(UniInternalMut::check(false, || true, || false));
    assert!(!UniInternalMut::check(true, unused, || true));
    assert_eq!(AtomicUpdate::check(No, unused, unused), Some(true));
    assert_eq!(AtomicUpdate::check(Maybe, unused, unused), None);
    assert_eq!(AtomicUpdate::check(Yes, || true, || true), Some(false));
    assert_eq!(AtomicUpdate::check(Yes, || true, || false), Some(true));
}

#[test]
fn numeric_forms() {
    for text in [
        "size_of(T)",
        "size_of::<T>()",
        "core::mem::size_of::<T>()",
        "std::mem::align_of::<T>()",
        "if !x.is_empty() { x.len() } else { 0 }",
        "strong_ref_count(x,strong.inner)",
        "i32::MIN",
        "T::BITS",
    ] {
        assert!(term(&syn::parse_str(text).unwrap()).is_some(), "{text}");
    }
    for text in [
        "other::size_of::<T>()",
        "size_of(T,U)",
        "size_of::<T>(x)",
        "if x<2 { 0 }",
        "if x<2 { f(); 0 } else { 1 }",
        "340282366920938463463374607431768211456",
    ] {
        assert!(term(&syn::parse_str(text).unwrap()).is_none(), "{text}");
    }
}

#[test]
fn interval_limits_and_missing_bounds() {
    let string_interval = |text: &str| interval(&syn::parse_quote!(#text));
    let i = string_interval("[min(a,b), max(c,d))").unwrap();
    assert!(matches!(i.lower, Some((_, Le))));
    assert!(matches!(i.upper, Some((_, Lt))));
    assert!(string_interval("[1,)").unwrap().upper.is_none());
    assert!(string_interval("(,5]").unwrap().lower.is_none());
    for text in ["(,)", "[1,2,3]", "[1]", "[1,2"] {
        assert!(string_interval(text).is_none());
    }
}
