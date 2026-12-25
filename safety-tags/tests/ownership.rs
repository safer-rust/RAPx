use safety_tags::ownership::*;
use safety_tags::spec::{Alive, Owning, PtrFrom};

#[test]
fn lifetime_bounds_are_queried_only_for_distinct_nonstatic_regions() {
    let unused = || unreachable!();
    assert!(Alive::check_outlives("a", "a", "static", unused));
    assert!(Alive::check_outlives("static", "a", "static", unused));
    assert!(!Alive::check_outlives("a", "static", "static", unused));
    assert!(Alive::check_outlives("a", "b", "static", || true));
    assert!(!Alive::check_outlives("b", "a", "static", || false));
}

#[test]
fn current_liveness_requires_storage_evidence() {
    assert_eq!(Alive::check(false, None), None);
    assert_eq!(Alive::check(true, None), Some(false));
    assert_eq!(Alive::check(true, Some(true)), Some(false));
    assert_eq!(Alive::check(false, Some(false)), Some(false));
    assert_eq!(Alive::check(false, Some(true)), Some(true));
}

#[test]
fn explicit_lifetime_needs_source_evidence() {
    let covers = |src, dest| Alive::check_outlives(src, dest, "static", || false);
    assert_eq!(Alive::check_lifetime(|| None, None, covers), Some(true));
    assert_eq!(Alive::check_lifetime(|| None, Some("a"), covers), None);
    assert_eq!(
        Alive::check_lifetime(|| Some("a"), Some("static"), covers),
        Some(false)
    );
    assert_eq!(
        Alive::check_lifetime(|| Some("static"), Some("a"), covers),
        Some(true)
    );
}

#[test]
fn ownership_transfer_and_reconstruction() {
    assert!(!PtrFrom::check(None, || unreachable!()));
    assert!(PtrFrom::check(Some(1), || unreachable!()));
    assert!(PtrFrom::check(Some(0), || false));
    assert!(!PtrFrom::check(Some(0), || true));
}

fn check_live_owner(facts: Ownership, competing_owner: bool) -> Option<bool> {
    Owning::check(false, || false, || (facts, competing_owner))
}

#[test]
fn competing_owner_overrides_positive_evidence() {
    let facts = Ownership {
        storage: Storage::Raw,
        origin: Origin::RawOrShared,
        field_invariant: false,
        declared_owner: false,
        manually_drop: false,
    };
    assert_eq!(check_live_owner(facts, false), None);
    for evidence in [
        Ownership {
            declared_owner: true,
            ..facts
        },
        Ownership {
            origin: Origin::Owner { standard: true },
            ..facts
        },
        Ownership {
            origin: Origin::MutableBorrow,
            field_invariant: true,
            ..facts
        },
        Ownership {
            origin: Origin::Unresolved,
            storage: Storage::Internal,
            ..facts
        },
    ] {
        assert_eq!(check_live_owner(evidence, false), Some(true));
        assert_eq!(check_live_owner(evidence, true), Some(false));
    }
}

#[test]
fn manual_drop_requires_a_local_owner_or_mutable_borrow() {
    let facts = Ownership {
        storage: Storage::Local,
        origin: Origin::MutableBorrow,
        field_invariant: false,
        declared_owner: false,
        manually_drop: true,
    };
    assert_eq!(check_live_owner(facts, false), Some(true));
    assert_eq!(
        check_live_owner(
            Ownership {
                origin: Origin::Owner { standard: false },
                ..facts
            },
            false
        ),
        Some(true)
    );
    assert_eq!(
        check_live_owner(
            Ownership {
                manually_drop: false,
                ..facts
            },
            false
        ),
        None
    );
    assert_eq!(
        check_live_owner(
            Ownership {
                storage: Storage::Raw,
                ..facts
            },
            false
        ),
        None
    );
    assert_eq!(
        check_live_owner(
            Ownership {
                origin: Origin::RawOrShared,
                ..facts
            },
            false
        ),
        None
    );
}

#[test]
fn transfer_requires_the_same_owner_and_root() {
    let lookup = |owner, root| PtrFrom::matching_shares("Rc", root, owner, 7, 2);
    assert_eq!(lookup("Rc", Some(7)), Some(2));
    assert_eq!(lookup("Arc", Some(7)), None);
    assert_eq!(lookup("Rc", Some(8)), None);
    assert_eq!(lookup("Rc", None), None);
    assert_eq!(PtrFrom::matching_shares("Rc", Some(7), "Rc", 7, 0), Some(0));
}

#[test]
fn only_a_live_dropping_local_can_compete() {
    assert!(!Owning::check_competing_owner(
        1,
        Some(1),
        true,
        || unreachable!(),
        || unreachable!()
    ));
    assert!(!Owning::check_competing_owner(
        1,
        None,
        false,
        || unreachable!(),
        || unreachable!()
    ));
    assert!(!Owning::check_competing_owner(
        1,
        None,
        true,
        || false,
        || unreachable!()
    ));
    assert!(!Owning::check_competing_owner(
        1,
        Some(2),
        true,
        || true,
        || false
    ));
    assert!(Owning::check_competing_owner(
        1,
        Some(2),
        true,
        || true,
        || true
    ));
}

#[test]
fn lifetime_evidence_distinguishes_unknown_from_failure() {
    assert_eq!(Alive::check_heap_static_lifetime(true), Some(false));
    assert_eq!(Alive::check_heap_static_lifetime(false), None);
    assert_eq!(Alive::check_external_liveness(false, false, || false), None);
    assert_eq!(
        Alive::check_external_liveness(false, false, || true),
        Some(false)
    );
    assert_eq!(
        Alive::check_external_liveness(true, false, || unreachable!()),
        Some(true)
    );
    assert_eq!(
        Alive::check_external_liveness(false, true, || unreachable!()),
        Some(true)
    );
}

#[test]
fn resource_identity_does_not_prove_temporal_properties() {
    use safety_tags::spec::{Opened, Pinned};
    assert_eq!(Opened::check(false, None), None);
    assert_eq!(Opened::check(true, None), Some(false));
    assert_eq!(Pinned::check(false, None), None);
    assert_eq!(Pinned::check(true, None), Some(false));
}

#[test]
fn returned_reference_requires_source_evidence_for_a_required_region() {
    let unused = |_: u8, _: u8| unreachable!();
    assert_eq!(
        Alive::check_lifetime(|| unreachable!(), None, unused),
        Some(true)
    );
    assert_eq!(Alive::check_lifetime(|| None, Some(1), unused), None);
    for (source, required, expected) in [(1, 2, false), (2, 1, true)] {
        assert_eq!(
            Alive::check_lifetime(|| Some(source), Some(required), |src, req| src >= req),
            Some(expected)
        );
    }
}

#[test]
fn ownership_checks_storage_before_element_and_origin_evidence() {
    let unused = || unreachable!();
    assert_eq!(Owning::check(true, || unreachable!(), unused), Some(false));
    assert_eq!(Owning::check(false, || true, unused), Some(true));
    let facts = Ownership {
        storage: Storage::Raw,
        origin: Origin::RawOrShared,
        field_invariant: false,
        declared_owner: false,
        manually_drop: false,
    };
    assert_eq!(Owning::check(false, || false, || (facts, false)), None);
    assert_eq!(
        Owning::check(false, || false, || (facts, true)),
        Some(false)
    );
}
