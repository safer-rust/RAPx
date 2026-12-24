use crate::compound::catalog;
use quote::quote;

#[test]
fn rejects_invalid_declarations() {
    for (input, diagnostic) in [
        (
            quote!(A(p: Ptr) { Null(p) } A(p: Ptr) { NonNull(p) }),
            "duplicate compound tag",
        ),
        (
            quote!(A(n: Expr = 1, p: Ptr) { Null(p) }),
            "required parameter after optional parameter",
        ),
        (
            quote!(A(n: Expr = 1, p: Ptr?) { Null(p) }),
            "default parameters must come last",
        ),
        (
            quote!(A(T: Ty = 1) { Size(T, 1) }),
            "only Expr parameters accept integer defaults",
        ),
        (
            quote!(A(n: Expr = 1u8) { n < 5 }),
            "expected an unsuffixed integer default",
        ),
        (quote!(A(n) -> usize { n < 5 }), "expected bool return type"),
        (
            quote!(A(n) { let n = 1; n < 5 }),
            "duplicate predicate binding",
        ),
        (
            quote!(A(p) { let a = b; let b = p; Null(a) }),
            "unbound predicate operand `b`",
        ),
        (
            quote!(A(p) { let a = a; Null(a) }),
            "unbound predicate operand `a`",
        ),
        (quote!(A(p: Ptr, p: Ty) { Null(p) }), "duplicate parameter"),
        (
            quote!(A(p: Unknown) { Null(p) }),
            "unknown compound argument role",
        ),
        (
            quote!(A(p: Ptr?, t: Ty) { Typed(p, t) }),
            "required parameter after optional parameter",
        ),
        (
            quote!(A(p: Ptr) { mem(p) }),
            "expected a predicate, found a value operation",
        ),
        (
            quote!(A(p: Ptr) { Null(p) + NonNull(p) }),
            "expected a tag or comparison",
        ),
    ] {
        assert_eq!(catalog(input).unwrap_err().to_string(), diagnostic);
    }
}
