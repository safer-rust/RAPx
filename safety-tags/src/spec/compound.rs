//! Built-in compounds share the syntax of user-defined `pred!` contracts.
//! The macro compiles the boolean tree and parameter references into Rust.
use safety_tags_macros::define_compounds;

define_compounds! {
    /// The pointer can be safely dereferenced: in-bounds and within a live allocation.
    Deref(p: Ptr, T: Ty?, n: Expr = 1) -> bool {
        Allocated(p, T, n) && InBound(p, T, n)
    }

    /// A valid pointer (valid for reads/writes): non-null, and dereferenceable
    /// (in-bounds within a live allocation) — vacuously satisfied for a ZST, where
    /// non-nullness alone suffices ("every non-null pointer is valid for size-0
    /// accesses"; a null pointer is *never* valid).
    ValidPtr(p: Ptr, T: Ty?, n: Expr = 1) -> bool {
        NonNull(p) && (Size(T, 0) || Deref(p, T, n))
    }

    /// A raw pointer meets all requirements for sound `&T`/`&mut T` conversion:
    /// initialized, valid (non-null + dereferenceable), aligned, no aliasing
    /// conflict.
    Ptr2Ref(p: Ptr, T: Ty) -> bool {
        Init(p, T, 1) && ValidPtr(p, T, 1) && Align(p, T) && Alias(p)
    }

    /// A raw pointer meets all requirements for sound `&MaybeUninit<T>` /
    /// `&mut MaybeUninit<T>` conversion: type-valid (the content need *not* be
    /// initialized — `Init` is deliberately absent), valid (non-null +
    /// dereferenceable), aligned, no aliasing conflict.
    Ptr2RefUninit(p: Ptr, T: Ty) -> bool {
        Typed(p, T) && ValidPtr(p, T, 1) && Align(p, T) && Alias(p)
    }

    /// Dropping `*p` (e.g. `ManuallyDrop::drop(&mut slot)`): the pointee is a valid
    /// value (`ValidPtr`), and after the drop the freed memory must not be used
    /// again (`Alias` hazard — the `ManuallyDrop` wrapper stays live, so a later use
    /// reads through the freed allocation).
    Drop(p: Ptr, T: Ty?) -> bool {
        ValidPtr(p, T) && Alias(p)
    }

    /// Check pointer alignment and accessible bytes required by a layout. This
    /// does not establish the allocator's full layout-fit condition.
    Layout(p: Ptr, layout: Ptr) -> bool {
        ValidNum(p % layout.align() == 0) && Allocated(p, u8, layout.size(), Global)
    }

    /// A pointer to an unsized value whose metadata is read (`size_of_val`,
    /// `align_of_val`, `for_value_raw`, `min_align_of_val`). Enforces non-null;
    /// the pointee's alignment/validity is not checked because the single-argument
    /// form carries no element type.
    ValidTraitObj(p: Ptr) -> bool {
        NonNull(p)
    }

    /// `InBound` with ZST-aware element counting: `0` elements when `T` is a
    /// zero-sized type (so the bounds check is vacuous and never divides by
    /// `size_of(T)`), otherwise `(end_or_len - ptr) / size_of(T)` elements.
    ZstAwareInBound(ptr: Ptr, T: Ty, end_or_len: Expr) -> bool {
        let n = if size_of(T) == 0 { 0 } else { (end_or_len - ptr) / size_of(T) };
        InBound(ptr, T, n)
    }

    /// `Init` with ZST-aware element counting (the slice-iterator counterpart of
    /// [`ZstAwareInBound`]): `0` elements when `T` is zero-sized, otherwise
    /// `(end_or_len - ptr) / size_of(T)` elements.
    ZstAwareInit(ptr: Ptr, T: Ty, end_or_len: Expr) -> bool {
        let n = if size_of(T) == 0 { 0 } else { (end_or_len - ptr) / size_of(T) };
        Init(ptr, T, n)
    }

    // Auto-trait contracts

    /// A raw pointer field `ptr` that is `Allocated` and `Owning` (discharged by the
    /// struct's `#[rapx::invariant(Allocated(ptr))]` / `#[rapx::invariant(Owning(ptr))]`
    /// annotations) and whose updates are read-only (`NoInternalMut`), exclusive
    /// (`UniInternalMut`), or atomic (`AtomicUpdate`).
    TamedRawPtr(T: Ty, ptr: Ptr) -> bool {
        Allocated(ptr, T, 1) && Owning(ptr) && (NoInternalMut(T) || UniInternalMut(T) || AtomicUpdate(T))
    }
}
