use safety_tags::{
    PropertyKind,
    formula::Logic,
    ir::{ContractExpr, Property, PropertyArg},
    spec::{
        Allocated, AllocatedArgs, AllocatedEvidence, CheckHost, CheckRequest, InBoundArgs,
        InBoundPointerEvidence, InBoundSliceEvidence, IndexInBound, IndexInBoundArgs,
        IndexInBoundEvidence, Size, SizeArgs, SizeEvidence, SliceSelection,
    },
};

struct Concrete;

impl safety_tags::strings::ByteLogic for Concrete {
    fn byte(&self, value: u8) -> i64 {
        value.into()
    }
    fn choose(&self, test: &bool, yes: &i64, no: &i64) -> i64 {
        if *test { *yes } else { *no }
    }
}

impl Logic for Concrete {
    type Int = i64;
    type Bool = bool;

    fn constant(&self, value: u64) -> Option<i64> {
        value.try_into().ok()
    }
    fn remainder(&self, address: &i64, alignment: &i64) -> Option<i64> {
        address.checked_rem(*alignment)
    }
    fn utf8_valid(&self, bytes: &[i64]) -> Option<Self::Bool> {
        Some(safety_tags::strings::valid_utf8(self, bytes))
    }
    fn zero(&self) -> i64 {
        0
    }
    fn truth(&self) -> bool {
        true
    }
    fn add(&self, a: &i64, b: &i64) -> i64 {
        a + b
    }
    fn sub(&self, a: &i64, b: &i64) -> i64 {
        a - b
    }
    fn mul(&self, a: &i64, b: &i64) -> i64 {
        a * b
    }
    fn equal(&self, a: &i64, b: &i64) -> bool {
        a == b
    }
    fn less(&self, a: &i64, b: &i64) -> bool {
        a < b
    }
    fn at_most(&self, a: &i64, b: &i64) -> bool {
        a <= b
    }
}

#[test]
fn declared_index_operands_bind_by_name() {
    let contract = Property::<u8, u8, u8>::new_atom(
        PropertyKind::IndexInBound,
        vec![
            PropertyArg::Expr(ContractExpr::Const(2)),
            PropertyArg::Expr(ContractExpr::Const(4)),
        ],
    );
    let request = CheckRequest::from_property(&contract).unwrap();
    let CheckRequest::IndexInBound(args) = &request else {
        panic!("expected IndexInBound request");
    };
    assert_eq!(args.index.expr(), Some(&ContractExpr::Const(2)));
    assert_eq!(args.len, &ContractExpr::Const(4));
    assert!(IndexInBound::check_range(&Concrete, &2, &3, &4, false));
    assert_eq!(request.check_with(&Concrete, &BufferHost), Some(true));
}

struct BufferHost;

impl CheckHost<u8, u8, u8, i64> for BufferHost {
    fn resolve_in_bound_pointer(
        &self,
        args: &InBoundArgs<'_, u8, u8, u8>,
    ) -> Option<InBoundPointerEvidence<i64>> {
        let InBoundArgs::Pointer { p, .. } = args else {
            return None;
        };
        let ContractExpr::Const(pointer) = p.expr()? else {
            return None;
        };
        Some(InBoundPointerEvidence {
            base: 100,
            size: 16,
            pointer: *pointer as i64,
            extent: 1,
            backward: false,
        })
    }

    fn resolve_in_bound_slice(
        &self,
        args: &InBoundArgs<'_, u8, u8, u8>,
    ) -> Option<InBoundSliceEvidence<i64>> {
        let InBoundArgs::Slice { slice, index, .. } = args else {
            return None;
        };
        let ContractExpr::Const(100) = slice else {
            return None;
        };
        let ContractExpr::Const(index) = index else {
            return None;
        };
        Some(InBoundSliceEvidence {
            selection: SliceSelection::Element(*index as i64),
            len: 4,
        })
    }

    fn resolve_in_bound_typed_pointer(
        &self,
        args: &InBoundArgs<'_, u8, u8, u8>,
    ) -> Option<InBoundPointerEvidence<i64>> {
        let InBoundArgs::TypedPointer {
            p,
            t,
            count,
            count_default,
            ..
        } = args
        else {
            return None;
        };
        let ContractExpr::Const(pointer) = p.expr()? else {
            return None;
        };
        let count = match count {
            Some(ContractExpr::Const(n)) => *n as i64,
            None => *count_default as i64,
            _ => return None,
        };
        Some(InBoundPointerEvidence {
            base: 100,
            size: 16,
            pointer: *pointer as i64,
            extent: count * i64::from(*t),
            backward: false,
        })
    }

    fn resolve_size(&self, args: &SizeArgs<'_, u8, u8, u8>) -> Option<SizeEvidence<i64>> {
        match args {
            SizeArgs::Sizedness { t, sizedness, .. } => {
                Size::check_keyword(sizedness, Some(*t as u64), false).map(SizeEvidence::Keyword)
            }
            SizeArgs::Bytes { t, bytes, .. } => {
                let ContractExpr::Const(expected) = bytes else {
                    return None;
                };
                Some(SizeEvidence::Bytes {
                    actual: *t as i64,
                    expected: *expected as i64,
                })
            }
        }
    }

    fn resolve_allocated(
        &self,
        args: &AllocatedArgs<'_, u8, u8, u8>,
    ) -> Option<AllocatedEvidence<i64>> {
        let ContractExpr::Const(address) = args.p.expr()? else {
            return None;
        };
        let count = match args.n {
            Some(ContractExpr::Const(n)) => *n as i64,
            None => args.n_default as i64,
            _ => return None,
        };
        if args.allocator.is_some_and(|name| name != "Global") {
            return None;
        }
        Some(AllocatedEvidence {
            storage_accepted: true,
            base: 100,
            size: 16,
            address: *address as i64,
            access_bytes: count * i64::from(args.t.unwrap_or(1)),
        })
    }

    fn resolve_index_in_bound(
        &self,
        args: &IndexInBoundArgs<'_, u8, u8, u8>,
    ) -> Option<IndexInBoundEvidence<i64>> {
        let ContractExpr::Const(index) = args.index.expr()? else {
            return None;
        };
        let ContractExpr::Const(len) = args.len else {
            return None;
        };
        Some(IndexInBoundEvidence::Element {
            index: *index as i64,
            len: *len as i64,
        })
    }
}

#[test]
fn size_signatures_generate_distinct_variants() {
    for (arg, expected) in [
        (PropertyArg::Ident("sized".into()), true),
        (PropertyArg::Expr(ContractExpr::Const(4)), true),
        (PropertyArg::Expr(ContractExpr::Const(8)), false),
    ] {
        let property =
            Property::<u8, u8, u8>::new_atom(PropertyKind::Size, vec![PropertyArg::Ty(4), arg]);
        let request = CheckRequest::from_property(&property).unwrap();
        assert_eq!(request.check_with(&Concrete, &BufferHost), Some(expected));
    }

    let mut wrong_form = Property::<u8, u8, u8>::new_atom(
        PropertyKind::Size,
        vec![
            PropertyArg::Ty(4),
            PropertyArg::Expr(ContractExpr::Const(4)),
        ],
    );
    let Property::Atom(atom) = &mut wrong_form else {
        unreachable!()
    };
    atom.declared_form = Some(0);
    assert!(CheckRequest::from_property(&wrong_form).is_none());
}

#[test]
fn inbound_index_access_recovers_the_declared_slice_form() {
    let index_access = ContractExpr::IndexAccess {
        slice: Box::new(ContractExpr::Const(100)),
        index: Box::new(ContractExpr::Const(3)),
    };
    let mut property = Property::<u8, u8, u8>::new_atom(
        PropertyKind::InBound,
        vec![PropertyArg::Expr(index_access)],
    );
    assert!(CheckRequest::from_property(&property).is_none());
    let Property::Atom(atom) = &mut property else {
        unreachable!()
    };
    atom.declared_form = Some(1);
    let request = CheckRequest::from_property(&property).unwrap();
    let CheckRequest::InBound(InBoundArgs::Slice { slice, index, .. }) = &request else {
        panic!("expected the slice form");
    };
    assert_eq!(*slice, &ContractExpr::Const(100));
    assert_eq!(*index, &ContractExpr::Const(3));
    assert_eq!(request.check_with(&Concrete, &BufferHost), Some(true));

    let pointer = Property::<u8, u8, u8>::new_atom(
        PropertyKind::InBound,
        vec![PropertyArg::Expr(ContractExpr::Const(100))],
    );
    assert_eq!(
        CheckRequest::from_property(&pointer)
            .unwrap()
            .check_with(&Concrete, &BufferHost),
        Some(true)
    );
    let typed = Property::<u8, u8, u8>::new_atom(
        PropertyKind::InBound,
        vec![
            PropertyArg::Expr(ContractExpr::Const(100)),
            PropertyArg::Ty(4),
            PropertyArg::Expr(ContractExpr::Const(5)),
        ],
    );
    assert_eq!(
        CheckRequest::from_property(&typed)
            .unwrap()
            .check_with(&Concrete, &BufferHost),
        Some(false)
    );
}

#[test]
fn binding_records_the_selected_size_signature() {
    struct SourceScope;
    impl safety_tags::bind::Numbers<u8, u8> for SourceScope {
        fn place(&self, _: &syn::Expr) -> Option<ContractExpr<u8, u8>> {
            None
        }
        fn ty(&self, _: &syn::Ident) -> Option<u8> {
            Some(4)
        }
        fn limit(&self, _: &syn::Ident, _: &syn::Ident) -> Option<ContractExpr<u8, u8>> {
            None
        }
    }

    let spec = safety_tags::spec::find_spec("Size").unwrap();
    for (source, form_index) in [("Size(T, sized)", 0), ("Size(T, n)", 1)] {
        let call: syn::ExprCall = syn::parse_str(source).unwrap();
        let exprs: Vec<_> = call.args.into_iter().collect();
        let property = safety_tags::bind::primitive::<u8, u8, u8>(
            spec,
            &exprs,
            &SourceScope,
            |_, _| true,
            |role, expr| match role {
                safety_tags::ArgKind::Ty => Some(PropertyArg::Ty(4)),
                safety_tags::ArgKind::Ident => Some(PropertyArg::Ident(match expr {
                    syn::Expr::Path(path) => path.path.get_ident()?.to_string(),
                    _ => return None,
                })),
                safety_tags::ArgKind::Expr => Some(PropertyArg::Expr(ContractExpr::Const(4))),
                _ => None,
            },
            |_, _| None,
        )
        .unwrap();
        let Property::Atom(atom) = property else {
            unreachable!()
        };
        assert_eq!(atom.declared_form, Some(form_index));
    }
}

#[test]
fn binding_records_the_lowered_inbound_signature() {
    struct SourceScope;
    impl safety_tags::bind::Numbers<u8, u8> for SourceScope {
        fn place(&self, _: &syn::Expr) -> Option<ContractExpr<u8, u8>> {
            None
        }
        fn ty(&self, _: &syn::Ident) -> Option<u8> {
            None
        }
        fn limit(&self, _: &syn::Ident, _: &syn::Ident) -> Option<ContractExpr<u8, u8>> {
            None
        }
    }

    let call: syn::ExprCall = syn::parse_str("InBound(slice, index)").unwrap();
    let exprs: Vec<_> = call.args.into_iter().collect();
    let property = safety_tags::bind::primitive::<u8, u8, u8>(
        safety_tags::spec::find_spec("InBound").unwrap(),
        &exprs,
        &SourceScope,
        |_, role| role != safety_tags::ArgKind::Ty,
        |_, _| None,
        |_, _| {
            Some(PropertyArg::Expr(ContractExpr::IndexAccess {
                slice: Box::new(ContractExpr::Const(100)),
                index: Box::new(ContractExpr::Const(3)),
            }))
        },
    )
    .unwrap();
    let Property::Atom(atom) = &property else {
        unreachable!()
    };
    assert_eq!(atom.declared_form, Some(1));
    assert!(matches!(
        CheckRequest::from_property(&property),
        Some(CheckRequest::InBound(InBoundArgs::Slice { .. }))
    ));
}

fn property(count: u128) -> Property<u8, u8, u8> {
    Property::new_atom(
        PropertyKind::Allocated,
        vec![
            PropertyArg::Expr(ContractExpr::Const(100)),
            PropertyArg::Ty(4),
            PropertyArg::Expr(ContractExpr::Const(count)),
            PropertyArg::Ident("Global".into()),
        ],
    )
}

#[test]
fn external_host_checks_declared_allocation_operands() {
    for (count, expected) in [(4, true), (5, false)] {
        let contract = property(count);
        let request = CheckRequest::from_property(&contract).unwrap();
        let CheckRequest::Allocated(args) = &request else {
            panic!("expected Allocated request");
        };
        assert_eq!(
            Allocated::check_with(&Concrete, &BufferHost, &args),
            Some(expected)
        );
        assert_eq!(request.check_with(&Concrete, &BufferHost), Some(expected));
    }
    let default_count = Property::<u8, u8, u8>::new_atom(
        PropertyKind::Allocated,
        vec![
            PropertyArg::Expr(ContractExpr::Const(100)),
            PropertyArg::Ty(4),
        ],
    );
    let args = AllocatedArgs::from_property(&default_count).unwrap();
    assert_eq!(args.n_default, 1);
    assert_eq!(
        Allocated::check_with(&Concrete, &BufferHost, &args),
        Some(true)
    );
}
