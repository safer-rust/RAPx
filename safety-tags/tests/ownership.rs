use safety_tags::ownership::*;
use safety_tags::spec::{Access, Alias, AliasResult, Alive, Owning, PtrFrom, ReferenceView};

#[test]
fn lifetime_bounds_are_queried_only_for_distinct_nonstatic_regions() {
    let unused = || unreachable!();
    assert!(Alive::outlives("a", "a", "static", unused));
    assert!(Alive::outlives("static", "a", "static", unused));
    assert!(!Alive::outlives("a", "static", "static", unused));
    assert!(Alive::outlives("a", "b", "static", || true));
    assert!(!Alive::outlives("b", "a", "static", || false));
}

#[test]
fn explicit_lifetime_needs_source_evidence() {
    let covers = |src, dest| Alive::outlives(src, dest, "static", || false);
    assert_eq!(Alive::covers(None, None, covers), Some(true));
    assert_eq!(Alive::covers(None, Some("a"), covers), None);
    assert_eq!(
        Alive::covers(Some("a"), Some("static"), covers),
        Some(false)
    );
    assert_eq!(Alive::covers(Some("static"), Some("a"), covers), Some(true));
}

#[test]
fn ownership_transfer_and_reconstruction() {
    assert!(!PtrFrom::check(None, || unreachable!()));
    assert!(PtrFrom::check(Some(1), || unreachable!()));
    assert!(PtrFrom::check(Some(0), || false));
    assert!(!PtrFrom::check(Some(0), || true));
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
    assert_eq!(Owning::check(facts, false), None);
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
        assert_eq!(Owning::check(evidence, false), Some(true));
        assert_eq!(Owning::check(evidence, true), Some(false));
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
    assert_eq!(Owning::check(facts, false), Some(true));
    assert_eq!(
        Owning::check(
            Ownership {
                origin: Origin::Owner { standard: false },
                ..facts
            },
            false
        ),
        Some(true)
    );
    assert_eq!(
        Owning::check(
            Ownership {
                manually_drop: false,
                ..facts
            },
            false
        ),
        None
    );
    assert_eq!(
        Owning::check(
            Ownership {
                storage: Storage::Raw,
                ..facts
            },
            false
        ),
        None
    );
    assert_eq!(
        Owning::check(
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
fn alias_checks_overlap_and_borrow_conflict_in_both_directions() {
    use Access::{Exclusive, Shared};
    use AliasResult::{Conflict, NoConflict, Unknown};
    let view = |access| ReferenceView { root: 1, access };
    assert_eq!(
        Alias::conflict(
            view(Shared),
            view(Shared),
            || unreachable!(),
            || unreachable!()
        ),
        NoConflict
    );
    for (new, live) in [
        (Exclusive, Shared),
        (Shared, Exclusive),
        (Exclusive, Exclusive),
    ] {
        let (new, live) = (view(new), view(live));
        assert_eq!(
            Alias::conflict(new, live, || Some(false), || unreachable!()),
            NoConflict
        );
        for (overlap, evidence, expected) in [
            (Some(true), Conflict, Conflict),
            (Some(true), Unknown, Unknown),
            (None, Conflict, Unknown),
            (None, Unknown, Unknown),
        ] {
            assert_eq!(
                Alias::conflict(new, live, || overlap, || evidence),
                expected
            );
        }
        if live.access == Exclusive {
            for overlap in [Some(true), None] {
                assert_eq!(
                    Alias::conflict(new, live, || overlap, || NoConflict),
                    NoConflict
                );
            }
        }
    }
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
    assert!(!Owning::competing(
        1,
        Some(1),
        true,
        || unreachable!(),
        || unreachable!()
    ));
    assert!(!Owning::competing(
        1,
        None,
        false,
        || unreachable!(),
        || unreachable!()
    ));
    assert!(!Owning::competing(
        1,
        None,
        true,
        || false,
        || unreachable!()
    ));
    assert!(!Owning::competing(1, Some(2), true, || true, || false));
    assert!(Owning::competing(1, Some(2), true, || true, || true));
}

#[test]
fn distinct_roots_skip_overlap_queries() {
    for new in [Access::Shared, Access::Exclusive] {
        for live in [Access::Shared, Access::Exclusive] {
            assert_eq!(
                Alias::conflict(
                    ReferenceView {
                        root: 1,
                        access: new
                    },
                    ReferenceView {
                        root: 2,
                        access: live
                    },
                    || unreachable!(),
                    || unreachable!(),
                ),
                AliasResult::NoConflict
            );
        }
    }
}

#[test]
fn lifetime_evidence_distinguishes_unknown_from_failure() {
    assert_eq!(Alive::static_heap(true), Some(false));
    assert_eq!(Alive::static_heap(false), None);
    assert_eq!(Alive::external(false, false, || false), None);
    assert_eq!(Alive::external(false, false, || true), Some(false));
    assert_eq!(Alive::external(true, false, || unreachable!()), Some(true));
    assert_eq!(Alive::external(false, true, || unreachable!()), Some(true));
}

#[test]
fn resource_identity_does_not_prove_temporal_properties() {
    use safety_tags::spec::{Opened, Pinned};
    assert_eq!(Opened::check(false, None), None);
    assert_eq!(Opened::check(true, None), Some(false));
    assert_eq!(Pinned::check(false, None), None);
    assert_eq!(Pinned::check(true, None), Some(false));
}
