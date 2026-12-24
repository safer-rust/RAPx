use crate::compound::catalog;
use quote::quote;

#[test]
fn rejects_invalid_declarations() {
    for (input, diagnostic) in [
        (
            quote!(A(p: Ptr) { Null(p) } A(p: Ptr) { NonNull(p) }),
            "duplicate compound tag",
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
