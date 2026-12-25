use safety_tags::spec::{
    Access, Alias, AliasResult, BorrowFacts, ReadEffect, ReferenceView, TransferEffect,
};

#[test]
fn copies_require_an_accepted_hazard_or_copy_type() {
    use AliasResult::{NoConflict, Unknown};
    assert_eq!(Alias::check_copy(true, || unreachable!()), NoConflict);
    assert_eq!(Alias::check_copy(false, || true), NoConflict);
    assert_eq!(Alias::check_copy(false, || false), Unknown);
}

#[test]
fn reads_skip_unnecessary_queries() {
    assert_eq!(
        Alias::check_read(true, || unreachable!(), || unreachable!()),
        AliasResult::NoConflict
    );
    assert_eq!(
        Alias::check_read(false, || true, || unreachable!()),
        AliasResult::NoConflict
    );
}

#[test]
fn a_read_requires_evidence_about_the_source_and_result() {
    use AliasResult::{Conflict, NoConflict, Unknown};
    let check = |effect| Alias::check_read(false, || false, || effect);
    assert_eq!(check(ReadEffect::Local), NoConflict);
    assert_eq!(check(ReadEffect::SourceAbandoned), NoConflict);
    assert_eq!(check(ReadEffect::Returned), Conflict);
    assert_eq!(check(ReadEffect::BothDropped), Conflict);
    assert_eq!(check(ReadEffect::Unknown), Unknown);
}

#[test]
fn ownership_transfer_distinguishes_isolation_from_missing_evidence() {
    use AliasResult::{Conflict, NoConflict, Unknown};
    let check = Alias::check_ownership_transfer;
    assert_eq!(check(TransferEffect::Isolated), NoConflict);
    assert_eq!(check(TransferEffect::PreExistingView), Conflict);
    assert_eq!(check(TransferEffect::RawAccess), Conflict);
    assert_eq!(check(TransferEffect::PassedToCall), Conflict);
    assert_eq!(check(TransferEffect::Unknown), Unknown);
}

fn view(access: Access) -> ReferenceView<u8> {
    ReferenceView { root: 1, access }
}

fn unused_facts() -> BorrowFacts<'static> {
    BorrowFacts {
        overlaps: &|| unreachable!(),
        pointee_freeze: &|| unreachable!(),
        forwarded: false,
        derived_from_live: &|| unreachable!(),
        inactive_parent: &|| unreachable!(),
        within_parent: &|| unreachable!(),
    }
}

#[test]
fn unrelated_or_shared_views_skip_overlap_queries() {
    use Access::{Exclusive, Shared};
    for new in [Shared, Exclusive] {
        for live in [Shared, Exclusive] {
            let other = ReferenceView {
                root: 2,
                access: live,
            };
            assert_eq!(
                Alias::check_borrow(view(new), other, unused_facts()),
                AliasResult::NoConflict
            );
        }
    }
    assert_eq!(
        Alias::check_borrow(view(Shared), view(Shared), unused_facts()),
        AliasResult::NoConflict
    );
}

#[test]
fn disjoint_views_skip_borrow_queries() {
    use Access::{Exclusive, Shared};
    for (new, live) in [
        (Shared, Exclusive),
        (Exclusive, Shared),
        (Exclusive, Exclusive),
    ] {
        let facts = BorrowFacts {
            overlaps: &|| Some(false),
            ..unused_facts()
        };
        assert_eq!(
            Alias::check_borrow(view(new), view(live), facts),
            AliasResult::NoConflict
        );
    }
}

#[test]
fn exclusive_access_over_a_shared_view_requires_freeze_to_report_conflict() {
    use Access::{Exclusive, Shared};
    use AliasResult::{Conflict, Unknown};
    for (overlap, freeze, expected) in [
        (Some(true), true, Conflict),
        (Some(true), false, Unknown),
        (None, true, Unknown),
        (None, false, Unknown),
    ] {
        let facts = BorrowFacts {
            overlaps: &|| overlap,
            pointee_freeze: &|| freeze,
            ..unused_facts()
        };
        assert_eq!(
            Alias::check_borrow(view(Exclusive), view(Shared), facts),
            expected
        );
    }
}

#[test]
fn exclusive_parent_requires_a_proven_reborrow_for_either_child_access() {
    use Access::{Exclusive, Shared};
    use AliasResult::{Conflict, NoConflict, Unknown};
    for new in [Shared, Exclusive] {
        for overlap in [Some(true), None] {
            let check = |facts| Alias::check_borrow(view(new), view(Exclusive), facts);
            let incompatible = if overlap.is_some() { Conflict } else { Unknown };
            let overlaps = || overlap;
            let base = || BorrowFacts {
                overlaps: &overlaps,
                ..unused_facts()
            };
            assert_eq!(
                check(BorrowFacts {
                    forwarded: true,
                    ..base()
                }),
                incompatible
            );
            assert_eq!(
                check(BorrowFacts {
                    derived_from_live: &|| false,
                    ..base()
                }),
                incompatible
            );
            let derived = || BorrowFacts {
                derived_from_live: &|| true,
                ..base()
            };
            assert_eq!(
                check(BorrowFacts {
                    inactive_parent: &|| false,
                    ..derived()
                }),
                Unknown
            );
            let inactive = || BorrowFacts {
                inactive_parent: &|| true,
                ..derived()
            };
            assert_eq!(
                check(BorrowFacts {
                    within_parent: &|| false,
                    ..inactive()
                }),
                Unknown
            );
            assert_eq!(
                check(BorrowFacts {
                    within_parent: &|| true,
                    ..inactive()
                }),
                NoConflict
            );
        }
    }
}
