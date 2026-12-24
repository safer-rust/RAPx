use super::*;

#[test]
fn both_paths_resolve_inline_predicates_and_optional_arguments() {
    mod sample {
        safety_tags_macros::define_compounds! {
            Readable(p: Ptr, T: Ty?, n: Expr = 1) -> bool {
                let a = addr(p);
                let aligned = a % align_of(T) == 0;
                a != 0 && (size_of(T) == 0 || aligned) && Init(p, T, n)
            }
            Small(n) { n <= 8 }
        }
    }
    let parsed = parse_compounds(sample::STD_PROPERTIES).unwrap();
    let compiled = sample::definitions();
    assert_eq!(parsed, compiled);
    assert_eq!(compiled[0].required, 1);
    assert_eq!(compiled[0].defaults, [1]);
    assert_eq!(
        compound_refs(&compiled[0].body),
        ["NonNull", "Size", "Align", "Init"]
    );
    assert_eq!(compound_refs(&compiled[1].body), ["ValidNum"]);
}

#[test]
fn builtin_references_resolve_without_cycles() {
    let table: HashMap<_, _> = crate::spec::compound::definitions()
        .into_iter()
        .map(|spec| (spec.name.clone(), spec))
        .collect();
    for (name, spec) in &table {
        assert!(
            crate::spec::find_spec(name).is_none(),
            "duplicate primitive {name}"
        );
        assert_eq!(find_cycle_in(name, &table), None);
        for tag in compound_refs(&spec.body) {
            assert!(
                table.contains_key(&tag) || crate::spec::find_spec(&tag).is_some(),
                "{name} references {tag}"
            );
        }
    }
}
