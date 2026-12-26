# safety-tags

This crate defines RAPx safety tags and parses Rust tool attributes on stable
Rust. It re-exports `pred!` from `safety-tags-macros`. RAPx resolves the parsed names against
Rust types and MIR, then checks proof obligations.

## Contract sources

[src/spec.rs](src/spec.rs) declares tag signatures, roles and binding rules.
[declare.rs](src/spec/declare.rs) generates the registry and marker types.
[signature.rs](src/spec/signature.rs) resolves overloaded calls.
[src/spec/compound.rs](src/spec/compound.rs) declares the built-in
compound tags.

Find a primitive's Rust methods under [src/spec](src/spec) by converting
its name to snake case, for example [InBound](src/spec/in_bound.rs),
[Init](src/spec/init.rs) or [Alias](src/spec/alias.rs). The shared helper
[`PropertyKind::addr_predicate`](src/spec/helpers.rs) maps `Align`, `Null` and
`NonNull` to address predicates.
The [logic modules](src/logic) supply operations and evidence
types that these methods can use with concrete values or symbolic terms.
[assets](assets) contains the standard library API requirements, trait contracts,
type invariants and subsumption rules.
[src/json.rs](src/json.rs) loads those JSON databases and normalizes arguments.
[safety-tags-syntax](syntax/src/lib.rs) provides the grammar shared by the
macros and the runtime loader. [src/syntax/compound.rs](src/syntax/compound.rs)
loads declarations and checks for cycles across registered definitions.
[src/syntax/expression.rs](src/syntax/expression.rs) reads numeric operations, comparisons and
intervals directly from Rust syntax trees. For example,
`ValidNum(n, "[min(a, b), limit)")` means `min(a, b) <= n && n < limit`.

## From a declaration to a proof obligation

1. [syntax](src/syntax.rs) and [loops](src/syntax/loops.rs) read attributes. JSON
   entries use the same tags and expression syntax.
2. [bind](src/bind.rs) matches arguments to signatures and builds conditions.
   [expand](src/bind/expand.rs) expands compound tags and applies one-way implications
   such as `Init(p, T, n)` implying `Typed(p, T)`.
3. [ir](src/ir.rs) represents the resulting places, expressions, properties
   and clauses. In `Property<T, D, R>`, the host supplies handles for types,
   definitions and regions. [invariants](src/bind/invariants.rs) applies invariant
   templates to these handles.
4. RAPx supplies rustc name resolution, MIR locations, concrete types and
   lifetimes. For example, RAPx locates a loop and resolves its locals.
   [BindLoop](src/bind/loops.rs) turns the resolved operands into properties.
   The verifier obtains memory facts from the VM and checks the obligations.
5. The [report renderer](src/ir/render.rs) formats these properties. RAPx
   implements `ir::Names` to supply local, field and method names.

To combine existing tags, see [Defining a compound predicate](#defining-a-compound-predicate). For a new
primitive, start with a signature in [spec](src/spec.rs). Map address checks in
`PropertyKind::addr_predicate`. For other primitives, implement the rule in Rust
in the appropriate [spec module](src/spec) and connect the verifier's
operands through `native_check`.

Run `cargo +stable test -p safety-tags -p safety-tags-macros -p safety-tags-syntax` from the workspace
root. [The IR tests](tests/ir.rs) use simple handles and need no rustc internals.

## Tags and value operations

A tag such as `NonNull(p)` is a predicate and can stand alone in a contract.
Value operations use lowercase names. A read such as `mem(slot)` must appear
inside a predicate, for example `NonNull(mem(slot))`. Other projections
include `unwrap_if_some(x)` and `iter(xs)`. The compound tag `Deref(p, T)`
asserts allocation and bounds.

Function attributes accept these equivalent forms. Address checks against
zero use the declared predicates. Ordered comparisons of addresses and
allocation bounds use the `ValidNum` binder.

| Tag | Inline predicate |
| --- | --- |
| `Null(p)` | `addr(p) == 0` |
| `NonNull(p)` | `addr(p) != 0` |
| `Align(p, T)` | `addr(p) % align_of(T) == 0` |
| `Size(T, n)` | `size_of(T) == n` |
| `ValidNum(n <= len)` | `n <= len` |

Tags and inline comparisons can also be mixed in a disjunction, for example
`#[rapx::requires::any(addr(p) == 0, Align(p, u32))]`. An unconstrained
pointer alone does not prove `Null(p)`. The address must equal zero on
every path reaching the check.

Snapshot comparisons have specific scopes. An inherited method can promise
`return = mem(self)@fn_entry`. A loop invariant can compare a current range
with its entry contents using `mem(x, 0..i) == mem(y, 0..i)@loop_entry`.
The range bounds and pointer types must match.
The verifier calls native Rust methods internally. Attributes can use
the public tag names and supported expression operators.

## Where to add a tag

Edit the `define_properties!` invocation in [src/spec.rs](src/spec.rs).
For example, these declarations define the address checks used by RAPx.

```rust,ignore
Null(p: Target): Precond => check(NullEvidence<I>);
NonNull(p: Target): Precond => check(NonNullEvidence<I>);
Align(p: Target, T: Ty): Precond => check(AlignEvidence<I>);
```

Every overload shares the roles after the signature. The first role is the
default. For example, `Init` declares `Precond | Hazard | Option`.
Each signature ends with a semicolon. Implement the checks as ordinary
Rust methods on the tag type. For example, [Init](src/spec/init.rs)
combines integer bounds with evidence about writes.

| Attribute | Meaning |
| --- | --- |
| `#[rapx::requires(Init(p, T))]` | The caller must establish initialization. |
| `#[rapx::hazard(ValidString(bytes))]` | Subsequent mutation could invalidate UTF-8. |
| `#[rapx::ensures(Init(p, T))]` | The function promises initialization on return. |

Use `Option` only inside `any` alongside at least one other alternative.
For example, the following contract requires a successful alias check
when the verifier cannot prove that `T` implements `Copy`.

```rust,ignore
#[rapx::requires::any(Alias(src): Hazard, Trait(T, Copy): Option)]
```

In JSON, put `"kind": "option"` on the corresponding branch of `"any"`.
Both forms reject standalone options. All alternatives may be optional.

```rust,ignore
#[rapx::requires::any(Size(T, 0): Option, Trait(T, Copy): Option)]
```

Either property suffices. If neither can be proved, the group yields
`UNKNOWN` because these conditions need not cover every safe case.
A failed mandatory alternative can still produce `UNSOUND` in a mixed group.

An explicit role must be supported by every primitive it applies to.
Omitting the role preserves mixed roles within a compound tag.
An `ensures` clause separately promotes its guarantees to postconditions.
RAPx reports `UNKNOWN` for `Init` and `ValidString` hazards until it can prove
the required property at subsequent uses.

A function can then use `#[rapx::requires(Align(ptr, u32))]`. The declaration
generates a `PropertyKind` and its argument forms. The Rust method
`PropertyKind::addr_predicate` selects an [address comparison](src/logic/predicate.rs)
for `Align`, `Null` and `NonNull`. RAPx uses the same comparison when assuming
and checking a contract. No runtime call is inserted.

RAPx checks at compile time that each declared tag has exactly one verification
path, either an address predicate or a native checker. The lookup functions still
recognize `TobeSpecified` in the standard library data. It maps to the internal
`PropertyKind::Unknown` and has no entry in `SPECS`.

## Overloading a tag

Write each overload as a complete declaration in `spec.rs`. Group the
signatures under one doc comment. Repeat the tag name and roles in the
same order and declare the evidence type on every signature. The macro
checks the declarations and registers a single tag.

```rust,ignore
/// The selected bytes form valid UTF-8.
ValidString(p: Target, T: Ty, n: Expr): Precond | Hazard => check(ValidStringBytesEvidence<I>);
ValidString(p: Target): Precond | Hazard => check(ValidStringIteratorEvidence<I>);
```

Name each evidence type `<Tag><Variant>Evidence`. The macro derives the
argument type and resolver from this name. For example, `ValidStringBytesEvidence`
generates `ValidStringBytesArgs` and `CheckHost::resolve_valid_string_bytes`.
Forms that use the same evidence name share a resolver. A Rust type alias
can give a shared evidence layout a distinct resolver for each form.

```rust,ignore
/// Check the pointer extent or a slice selection.
InBound(p: Target): Precond => check(InBoundPointerEvidence<I>);
InBound(slice: Target, index: Expr): Precond [index_access] => check(InBoundSliceEvidence<I>);
InBound(p: Target, T: Ty, count: Expr = 1): Precond => check(InBoundTypedPointerEvidence<I>);
```

After overload resolution, [InBound](src/spec/in_bound.rs) treats the
`(Target, Expr)` form as a slice access, including range selections.
[SubsliceTransmute](src/spec/subslice_transmute.rs) accepts two `Ty` operands
and resolves the element type of each slice.

Omitting the pointer count selects one
element. An explicit zero remains zero. A signature can declare one integer or boolean
default, including before a named allocator in `Allocated`.

| Call | Selected interpretation |
| --- | --- |
| `InBound(ptr, u32)` | Pointer bounds for the type `u32` |
| `InBound(slice, i)` | Slice bounds for the index value `i` |
| `InBound(ptr, u32, n)` | Pointer bounds for `n` elements |
| `Size(T, sized)` | Keyword form |
| `Size(T, n)` | Byte count expression |

`PropertySpec::select_form` matches arity and the argument roles supplied by
the caller. `select_call` handles keywords and named allocators and consults
the host for type and value names. Multiple matches are ambiguous regardless
of declaration order. RAPx checks the selected operands during binding.
Two signatures with identical roles cannot dispatch on distinct concrete
Rust types such as `u8` and `u32`.

A trailing `, ...` repeats the preceding parameter one or more times.
For example, `ContainNoType(T: Ty, excluded: Ident, ...)` requires a type
and at least one excluded name. `ValidNum(condition: Expr, ...)` requires
at least one condition. `ValidNum(a < b, b < c, c < d)` checks all three
comparisons. The interval spelling `ValidNum(n, "[0,len)")` is still accepted.
`ContainNoType(T, Rc, Cell)` checks each excluded type. The selected form
describes the minimum signature. Use `spec.roles(form, args.len())` to
iterate over the actual arguments, including the repeated ones.

## Bounds and allocation

[src/spec.rs](src/spec.rs) lists the public signatures for
`InBound` and `Allocated`. [in_bound.rs](src/spec/in_bound.rs) selects a rule for
each index shape and pointer direction. [allocated.rs](src/spec/allocated.rs)
handles concrete offsets and checks coverage for subranges.
`Allocated(p, T, allocator = A)` inserts a count of one before `A`.

[Property::memory_access](src/ir.rs) binds the element type and count for
`Allocated`, `Init`, `Typed` and pointer forms of `InBound`. Omitting the count
means one element. An explicit zero stays zero. If a supplied count cannot be
resolved, the access has no known extent. The caller and callee supply their
own operand resolution.

RAPx reads a scalar or range from MIR and supplies a `SliceSelection` to
`InBound::check_slice`. An element at `len` is out of bounds. A range starting at
`len` with no explicit end selects an empty slice. Inclusive ends are converted
to exclusive ends before the check. An exhausted inclusive iterator selects
`end + 1..end + 1`.

| Bound operands | Method | Condition |
| --- | --- | --- |
| Slice access | `InBound::check_slice` | Apply the same rule to a caller obligation and a callee assumption. |
| Unsigned index | `InBound::check_index` | `i < len` |
| Half-open range | `InBound::check_range` | `start <= end && end <= len` |
| Nonempty span with exclusive end | `InBound::check_nonempty_range` | `start < end && end <= len` |
| Prefix | `InBound::check_prefix` | `end <= len` |
| Forward movement | `InBound::check_forward` | `base <= p && p + extent <= limit` |
| Backward movement | `InBound::check_backward` | `base <= p - extent && p <= limit` |
| Known range and requested subrange | `Allocated::check_subrange` | The access fits within the supplied range in the same units. |
| Concrete unsigned offset | `Allocated::check_offset_range` | Adding the extent to the offset succeeds and the end fits. |

RAPx supplies the direction, element layout, pointer provenance and allocation
liveness. It handles zero-sized accesses and missing allocation facts before
requesting a coverage proof. Both the checker and the VM use the shared
methods for symbolic bounds.

### Querying the host memory model

The [`MemoryLogic` trait](src/logic/formula.rs) extends `Logic` with the
operations used by built-in predicates. RAPx implements it on `VmExecutor`.
The host resolves a pointer once it has selected the relevant MIR value.

| Operation | Result |
| --- | --- |
| `d.allocation(p)` | An allocation identifier from pointer provenance, if available. |
| `d.addr(p)` | The address term, even when provenance is missing. |
| `d.alive(a)` | Whether the storage and its enclosing allocations are still live in the VM. |
| `d.base(a)` | The allocation's first byte address. |
| `d.size(a)` | Its byte extent, or `None` when unknown. |
| `d.end(a)` | The exclusive endpoint `base + size`, or `None` when unknown. |

`Allocated::check_subrange` checks spatial coverage after RAPx resolves the allocation
and storage evidence. `InBound::check_between` checks forward or backward movement
independently of storage lifetime. The separate `Alive` tag also checks
lifetime requirements such as outliving a return value.

Source contracts and [crate-local predicates](#crate-local-predicates) can
query the same facts. For example, `#[rapx::requires(size(allocation(ptr)) >= 2)]`
requires a total allocation size of at least two bytes. The remaining space
at an interior pointer can be smaller.

### Reading a built-in formula

[Allocated::check_subrange](src/spec/allocated.rs) checks a resolved byte range.

```rust,ignore
pub fn check_subrange<D: Logic>(
    logic: &D,
    range_start: &D::Int,
    range_len: &D::Int,
    access_start: &D::Int,
    access_len: &D::Int,
) -> D::Bool {
    let range_end = logic.add(range_start, range_len);
    logic.at_most(&logic.zero(), access_len)
        & InBound::check_forward(logic, range_start, &range_end, access_start, access_len)
}
```

`InBound::check_forward` checks that the pointer and the end of the access fit
inside the allocation. RAPx resolves the type, count and
slice metadata before passing the byte extent to the rule. For example,
three `u32` elements require twelve bytes. The public contract remains
`Allocated(p, u32, 3)`.

Every signature with operands declares its evidence type. Each checked
property generates a typed operand view and a `CheckRequest` variant. Its
`CheckHost` resolvers return `Option<Evidence>`.
For example, `InBound(slice, index)` uses `InBoundSliceEvidence` with
the `[index_access]` marker. The
binding step recovers the slice and index from the combined IR expression.
A host receives both fields directly.

```rust,ignore
fn resolve_in_bound_slice(
    &self,
    args: &InBoundSliceArgs<'_, T, D, R>,
) -> Option<InBoundSliceEvidence<I>> {
    Some(InBoundSliceEvidence {
        selection: self.selection(args.index)?,
        len: self.slice_len(args.slice)?,
    })
}
```

Here `I` is the host's integer term type. `T`, `D` and `R` identify types,
definitions and regions. Implement only the resolvers you support. Missing
evidence leaves the obligation unresolved. `Unreachable()` has no operands
and yields a false condition to prove under the path constraints.

When migrating a host, split a resolver that matched an argument enum into
one method per named form. For example, `SizeBytesArgs` requires
`SizeBytesEvidence` with actual and expected byte counts. `SizeSizednessArgs`
requires `SizeSizednessEvidence` with layout facts. The library interprets
the keyword. A host can implement just one of these methods.

Separate forms can reuse the same evidence layout. For example, both
`ValidString` resolvers supply bytes in read order. The bounded `ValidCString` signature
declares `with_nul: Bool = true`. Its resolver receives a `bool` in
`ValidCStringBytesArgs::with_nul`, including when the caller omits the flag.

The IR retains the selected signature. When a signature is missing and more
than one form matches, the request remains unresolved. Generic hosts can use
`PropertySpec::bind_args` to inspect parameter names. The
[standalone host example](tests/check_host.rs) demonstrates these paths without RAPx.
The unresolved placeholder `TobeSpecified` and verifier-internal obligations
have no public check request.

### Checking a property

Use the same entry point for an expanded atom, conjunction or disjunction.

```rust,ignore
let condition = property.check_with(logic, host)?;
```

Use `Property::conjunction(properties)` for a list of expanded properties.
An unresolved atom returns `None` for the entire tree, including alternatives.
Use `CheckRequest::from_property` to inspect a single atom's arguments.

Implement [`Logic`](src/logic/formula.rs) for your expressions and `CheckHost`
for the evidence you can resolve. The dispatcher requires boolean negation
and `Copy + Eq` type identities.

`Align` uses `Logic::remainder` and `ValidString` uses `Logic::utf8_valid`.
Both operations default to `None`. If you omit an operation, you can also
omit its resolver to avoid collecting unused evidence. The default
`Logic::constant` supports zero, which suffices for the built-in address
comparisons.

Treat `None` as unresolved. A symbolic condition still needs to be proved
under the applicable entry premises and current path constraints.

#### Checking a range contract

The [range host](examples/range_contract/mod.rs) reads the postcondition of
`GetDisjointMutIndex::is_in_bounds` from the standard library contract database.
It supplies the endpoints of `self`, the slice length and the boolean return value.
[Rendering the formula](examples/range_contract/logic.rs) produces a Rust expression.

The [Kani example](examples/kani_range.rs) checks the generated condition
against the actual `Range<usize>` implementation in Kani's toolchain using
`get_disjoint_mut_helpers`. A second proof checks the formula for arbitrary
return values.

The [Verus example](examples/verus_range.rs) verifies the formula for arbitrary
endpoints, lengths and return values. It does not call the standard library method.

Run either CI job locally with `safety-tags/tests/range_contract.sh kani` or
`safety-tags/tests/range_contract.sh verus`. Omit the argument to run both.

#### Evidence by declaration

| Declaration | Host method | Evidence |
| --- | --- | --- |
| `Alias(p)` | `resolve_alias` | Read, copy, ownership transfer or live borrow evidence |
| `Align(p, T)` | `resolve_align` | Address of `args.p` and positive alignment of `args.t` |
| `Alive(p)` | `resolve_alive_storage` | Dangling and storage facts for `args.p` |
| `Alive(p, lifetime)` | `resolve_alive_lifetime` | Storage facts and whether the source outlives the requested lifetime |
| `Allocated(p)` | `resolve_allocated_pointer` | Storage acceptance, allocation base and size, address and inferred access size in bytes |
| `Allocated(p, T[, n])` | `resolve_allocated_elements` | Same range facts for `n` elements of `T`, defaulting to one |
| `Allocated(p, T[, n], allocator)` | `resolve_allocated_allocator` | Same range facts with storage acceptance for the named allocator |
| `AtomicUpdate(T)` | `resolve_atomic_update` | Unsynchronized fields, atomic updates and plain writes |
| `ContainNoType(T, excluded, ...)` | `resolve_contain_no_type` | Whether any excluded type occurs, including nested fields |
| `InBound(p)` | `resolve_in_bound_pointer` | Allocation base and size, pointer, extent and direction |
| `InBound(p, T[, count])` | `resolve_in_bound_typed_pointer` | Same region facts, with extent computed from the type and count |
| `InBound(slice, index)` | `resolve_in_bound_slice` | Element or range selection and slice length |
| `IndexInBound(index, len)` | `resolve_index_in_bound` | Element or normalized range, length and whether the range may be empty |
| `IndicesDisjoint(left, right)` | `resolve_indices_disjoint` | Two ranges in the same index domain, with exclusive ends |
| `IndicesInBound(indices, len)` | `resolve_indices_in_bound` | Every selection in the array and the indexed slice length |
| `Init(p)` | `resolve_init_pointer` | Liveness, slot kind, initialized prefix, offset and inferred count in the same unit |
| `Init(p, T[, n])` | `resolve_init_elements` | Prefix valid for `T` and the requested element range |
| `NoInternalMut(T)` | `resolve_no_internal_mut` | Plain writes and atomic updates |
| `NoPadding(T)` | `resolve_no_padding` | Scalar, field layout or array element facts |
| `NoRawPtr(T)` | `resolve_no_raw_ptr` | Whether the type contains a raw pointer |
| `NonNull(p)` | `resolve_non_null` | Address of `args.p` |
| `NonOverlap(indices)` | `resolve_non_overlap_indices` | All index ranges or all reference ranges as (address, byte length) pairs |
| `NonOverlap(left, right)` | `resolve_non_overlap_pointers` | Both addresses and the inferred element size |
| `NonOverlap(left, right, T)` | `resolve_non_overlap_typed_pointers` | Both addresses and the size of `T` |
| `NonOverlap(left, right, T, n)` | `resolve_non_overlap_elements` | Both addresses, the size of `T` and the element count |
| `NonVolatile(p[, T, n])` | `resolve_non_volatile` | Volatility of the requested range |
| `Null(p)` | `resolve_null` | Address of `args.p` |
| `Opened(fd)` | `resolve_opened` | Descriptor sign and known open state |
| `Owning(p)` | `resolve_owning_pointer` | Storage, origin and competing owners |
| `Owning(p, T)` | `resolve_owning_typed_pointer` | Ownership facts for the specified pointee type |
| `Owning(p, T, n)` | `resolve_owning_elements` | Ownership facts for the requested elements |
| `Pinned(p, lifetime)` | `resolve_pinned` | Nullness and address stability for the requested lifetime |
| `PtrFrom(p, T)` | `resolve_ptr_from` | Matching transfer shares and whether the operation reconstructs an owner |
| `RefSend(T)` | `resolve_ref_send` | Whether any shared mutation is unsynchronized |
| `Size(T, sizedness)` | `resolve_size_sizedness` | Known byte size and whether the type is dynamically sized |
| `Size(T, bytes)` | `resolve_size_bytes` | Actual and expected byte counts |
| `SliceOffset(result, slice, index)` | `resolve_slice_offset` | Addresses in the same allocation, normalized start, element stride and result shape |
| `SubsliceTransmute(From, To)` | `resolve_subslice_transmute` | Element types, licensed destination, SIMD relation, layouts and bit validity |
| `Trait(T, bound)` | `resolve_trait` | Copy, Sized and declared bound facts |
| `Typed(p)` | `resolve_typed_pointer` | [TypedEvidence](src/spec/typed.rs) for the inferred pointee |
| `Typed(p, T[, n])` | `resolve_typed_elements` | Type evidence for the requested elements of `T` |
| `UniInternalMut(T)` | `resolve_uni_internal_mut` | Plain writes, atomic updates and clonability |
| `Unreachable()` | None | No operands |
| `Unwrap(value, variant)` | `resolve_unwrap` | Actual discriminant of `args.value` and expected discriminant of `args.variant` |
| `ValidCString(p)` | `resolve_valid_c_string_scan` | Readable prefix through the first NUL |
| `ValidCString(p, n[, with_nul])` | `resolve_valid_c_string_bytes` | Complete requested byte sequence |
| `ValidNum(condition, ...)` | `resolve_valid_num` | One pair of evaluated operands per lowered comparison, in order |
| `ValidString(p)` | `resolve_valid_string_iterator` | Complete byte sequence in iterator order |
| `ValidString(p, T, n)` | `resolve_valid_string_bytes` | Complete byte sequence in address order |
| `ValidTransmute(From, To)` | `resolve_valid_transmute` | Type identity, layouts and allowed bit patterns |

The [incomplete checks](src/spec/todo.rs) depend on the host's evidence.
RAPx currently assumes `NonVolatile`. The generic dispatcher requires
explicit volatility evidence. For `ValidNum`, evaluate each side with the
source type's arithmetic semantics. Set `ComparisonOperands::exclusive_end`
only when the left operand represents a range's exclusive end. In that
case `index < len` checks `end <= len`.
For strings, supply exactly the requested bytes, returning `None` if a
length or a required byte cannot be resolved.

For array checks, return `None` when any selection is unresolved. Only an
empty array can supply an empty list. A missing `IndexRange::end` denotes
the end of the slice. Use `IndicesDisjoint::check_opaque` directly when
the host models overlap in both directions without concrete ranges.

For `SliceOffset`, return `None` if a common allocation cannot be established.
Use `SliceShape::Thin` only for a known thin result. A slice requires both
the actual and expected lengths. Bounds are checked separately.

`AliveLifetimeArgs::lifetime` is a `LifetimeArg::Region` or
`LifetimeArg::Named`. If its relation
to the source is unknown, return `outlives: None`. Live storage alone cannot
establish the requested lifetime.

The verifier handles zero-sized accesses, concrete offsets, typed storage
and recorded subranges separately. A known dead allocation fails the rule
even if its size is unknown. A live allocation with an unknown extent
needs independent evidence of coverage.

[InBound](src/spec/in_bound.rs) defines its checks over the host's integer type.

```rust,ignore
pub fn index<D: Logic>(d: &D, i: &D::Int, len: &D::Int) -> D::Bool {
    d.less(i, len)
}
```

```rust,ignore
pub fn range<D: Logic>(d: &D, start: &D::Int, end: &D::Int, len: &D::Int) -> D::Bool {
    d.at_most(start, end) & Self::check_prefix(d, end, len)
}
```

For `InBound(slice, i)`, both the caller and callee pass a `SliceSelection`
to `InBound::check_slice`. It dispatches to `index`, `range` or `prefix`. For
pointer movement, `InBound::check_within` and `InBound::check_between` use the same
directional rules. The limit is the exclusive allocation endpoint.

Use [`Logic`](src/logic/formula.rs) operations for comparisons and arithmetic.
Combine `D::Bool` terms with `&` and `|`. Rust control flow can select a
branch when the verifier already has a concrete fact.
The RAPx VM builds Z3 expressions. A concrete
`alive(a)` guard can decide the result before the endpoint is queried.

`Allocated::check_subrange` requires a nonnegative access length and reuses
`InBound::check_forward`. Together they check
`0 <= access_len && range_start <= access_start && access_start + access_len <= range_start + range_len`.
When the allocation size is unknown, RAPx looks for a recorded subrange.
Without sufficient evidence, the range check returns `UNKNOWN`.
For a crate-local predicate, use `pred!` and call `Allocated` or `InBound`
to obtain the corresponding checks.

## Slice index contracts

A third-party backend can implement [`SliceLogic`](src/logic/slice.rs) over
its concrete values or symbolic terms. Supply mathematical integers so that
an inclusive end at `usize::MAX` can advance by one without wrapping.
`slice::normalize` reads the operands listed by `SliceIndexKind` and returns
a scalar index or a half-open range. For example, the operands of `2..=4`
are `[2, 4]`, and the resulting selection starts at 2 and has length 3.

Use `InBound::check_slice` to check that selection and `slice::output_len` to
compute its expected metadata. A missing operand makes normalization
unresolved. An explicitly open end such as `2..` needs the input length
only when computing the output length. A missing length cannot justify
treating a slice result as a thin pointer.

For an iterator-backed inclusive range, pass its exhaustion flag as the
third operand. An exhausted iterator selects an empty tail for access.
`slice::stored_bounds` ignores that flag when comparing stored indices for
disjointness.

`IndexInBound::check_range` checks a normalized span. An exclusive range can be
empty at the end of the slice. Scalars and inclusive ranges must advance.
`IndicesInBound::check_prefix` checks the prefix against the array capacity and
`IndicesInBound::check_member` bounds each quantified position. RAPx expands small
arrays or quantifies the element checks. `IndicesDisjoint::check_ranges` uses the
same index overlap rule as `NonOverlap`. For opaque indices, both
orientations of the overlap relation must be false.

[`InBound::check_slice_span`](src/spec/in_bound.rs) checks that a selection fits in the input
slice. It measures `offset`, `count` and `slice_len` in elements, even for
zero-sized types. At `offset = slice_len = 4`, `count = Some(0)` selects a
valid empty slice. The same offset is invalid for `count = None`, which
selects one element.

`SliceOffset::check_condition` requires evidence that the returned pointer and the
input share an allocation. The expected address is the input address plus
the start index times the element size. A slice result also carries the
normalized range length in elements, even when the stride is zero. Unknown
provenance or missing slice metadata leaves the proof unresolved. Only
`SliceResult::Thin` uses the address-only comparison. Index validity is
a separate `InBound` obligation.

RAPx uses the same element address and range length formulas to model
calls and to check implementations. At a return, it checks the actual
result against the formula without applying the postcondition first.

A result of length zero matches an empty range but fails for `1..3`.
To check such a counterexample, RAPx fixes the selected start, selected
length, input length and available generic element size. It checks that
the input is feasible and asks whether any matching result remains possible
on this path. The returned address and length stay free of model bindings.
An unresolved result can therefore remain `UNKNOWN`.

## Using the rules in another verifier

The verifier resolves operands, collects facts from its execution state and
proves symbolic expressions. The property implementation decides how facts
combine, which evidence takes precedence and when to query more facts.

Use `check` for a primary verdict and `check_*` for a specific obligation.
Formula builders and operand resolvers have descriptive names such as
`InBound::check_range` and `ValidStringArgs::input`.

Concrete checks that return `Option<bool>` use `Some(true)` for a
successful check, `Some(false)` for a failed check and `None` for missing
evidence. For a partial check, continue with the remaining obligations.
A successful storage check alone does not establish bounds or initialization.

| Operation | Rule | Evidence supplied by the verifier |
| --- | --- | --- |
| Access tracked storage | `Allocated::check_storage`, `Init::check_storage` | Storage liveness, slot type and parameter origin where applicable |
| Check current storage liveness | `Alive::check` | Dangling flag and storage liveness evidence |
| Check an explicit or return lifetime | `Alive::check_lifetime` | Source region lookup, required region and outlives relation |
| Access a typed value | `Typed::check` | `TypedEvidence` with the requested type, element count, byte extent and queries for storage, fields, alignment and sizes |
| Inspect slot initialization | `Init::check_maybe_uninit` | Complete byte writes and unwritten origins |
| Validate a byte range | `ValidString::check_range`, `ValidCString::check_range` | Liveness, byte order for UTF-8 or recorded contracts for C strings |
| Reduce a SIMD mask | `ValidNum::mask_lane` | Lane value and the all-ones value in its integer representation |

Formula builders use the caller's `Logic` implementation. For example,
`ValidNum::mask_lane` yields a boolean for concrete integers or a constraint
for symbolic integers. The host decides how to prove the constraint.

## Typed ranges

For `Typed(p, T, n)`, classify `n` using constants and facts proved on the
current path. Use `ElementCount::Zero` for an empty selection, `One` for a
single element, `Many` for at least two elements, and `Unknown` if the path
does not determine a category. A zero byte length alone cannot establish an
empty selection because `T` may have zero size.

Keep any exact count proved on the path when computing the byte extent.
For a tracked range with multiple or an unknown number of elements, supply
`symbolic_range` when the extent or offset is symbolic. Return `Some(true)`
if the range always fits, `Some(false)` if it always exceeds the bounds, and
`None` if coverage is unresolved.

The `fields` query supplies a direct projection or the declared field types,
wrapper identities and byte offsets of a struct. `Typed::check_fields` uses
storage initialization for a single `ManuallyDrop<T>` or `UnsafeCell<T>`
payload. For several elements, `Typed::check_field_range` requires a direct
type match at each offset without gaps. Union offsets alone cannot establish
which field is initialized.

## Ownership evidence

[Owning::check](src/spec/owning.rs) rejects dead allocations
before consulting a container's element ownership contract. For ordinary
live allocations its final callback supplies `(Ownership, competing_owner)`.
A competing owner overrides a declaration. Without a competing owner or
evidence of ownership, the result is `None`.

A Rust method can query a solver through a callback. For example, RAPx
supplies the overlap check to `Alias::check_borrow`, which combines the result
with borrow evidence.

## Initialization, type evidence and disjointness

[Init::check_established_prefix](src/spec/init.rs) selects a condition based on
the available initialization evidence.

```rust,ignore
pub fn check_established_prefix<D: Logic>(
    d: &D,
    len: &D::Int,
    count: &D::Int,
    prefix: Option<&D::Int>,
) -> D::Bool {
    Self::check_prefix_len(d, len, count)
        & match prefix {
            Some(initialized) => d.at_most(count, initialized),
            None => d.equal(count, &d.zero()),
        }
}
```

Here the presence of a prefix is known at verification time. Its length
can be symbolic. For example, a buffer of length eight with three elements
known initialized permits a request for three elements. With no prefix
evidence, this rule can prove only a request for zero elements.

- `Init::check_prefix` checks that the requested elements fit in an initialized
  prefix. `Init::check_at_byte` also requires a whole-element offset. Loop
  assumptions and proof obligations share `Init::check_prefix_len`. The proof
  uses `Init::check_established_prefix` to require a matching typed prefix for a
  nonempty request.
- `Typed::check` checks the concrete extent before consulting recorded facts.
  A matching field with known initialization decides the check before any
  reinterpretation. Equal sizes alone cannot establish type validity.
  Unknown sizes remain unresolved. A mismatch of nonzero sizes can refute a
  tracked access. A wrapper size alone cannot refute an untracked pointer.
  Use `Typed::check_maybe_uninit` for the payload obligation alone.
- `NonOverlap::check_distinct_roots` requires two known and different allocation
  roots. Otherwise `NonOverlap::check_regions` and `NonOverlap::check_elements` check
  memory ranges. Empty memory regions are disjoint. For slice indices,
  `NonOverlap::check_index_overlap` counts an empty range strictly inside another
  range as an intersection.

RAPx tracks writes, resolves types and projections, and constructs the pairs
to check. [src/logic/formula.rs](src/logic/formula.rs) supplies the shared arithmetic
interface and conversion from elements to bytes.

## Numeric and layout rules

[Size::bytes](src/spec/size.rs) compares an exact layout with the requested byte count.
`Size::check_fields` rejects counts smaller than any known field.
The historical `Size(T, sized)` spelling requires a known nonzero size.
A zero-sized type can implement Rust's `Sized` trait. Missing layout information
does not establish either zero size or dynamic sizing.

[ValidNum](src/spec/valid_num.rs) uses [numeric](src/logic/numeric.rs), which defines the six `ValidNum` relations and
their spelling. When the left operand is a range represented by its exclusive
end, `index < capacity` becomes `end <= capacity`.

`NoPadding::check_fields` and `NoPadding::check_array` check layouts supplied recursively
by RAPx. [src/logic/layout.rs](src/logic/layout.rs) defines the representation evidence. An empty array contains no padding bytes.
`ValidTransmute(T, U)` requires equal sizes and every valid representation of a
single `T` to be valid for `U`. For example,
every valid `bool` fits in a `u8`, while a `u8` can contain an invalid `bool`.
Unknown layouts and unsupported representations can leave the result
undecided. Identity conversions need no concrete layout.

`SubsliceTransmute([T], [U])` checks the validity of chunks of `size_of::<U>()`
bytes from a source slice. The element sizes may differ. For example,
`align_to` can group four `u32` elements into a `Simd<u32, 4>` value.
Alignment and the handling of prefix and suffix elements are separate obligations.
`SubsliceTransmute::check` recognizes a matching allocation contract, equal
element types and matching SIMD lanes. Its general rule requires nonzero
element sizes and a destination that accepts every bit pattern.

## Types and control flow

[Trait::check](src/spec/trait.rs) uses compiler evidence for `Copy`, `Sized` and declared bounds.
`ContainNoType`, `NoRawPtr` and `RefSend` use three possible structural
findings. An unresolved generic component keeps the result unknown unless
a forbidden component has already been found. `NoInternalMut`,
`UniInternalMut` and `AtomicUpdate` combine evidence about writes, atomic
operations, synchronization and cloning.

`Unwrap(value, Some)` compares the enum discriminant with the value rustc
assigns to the named variant. `Unreachable()` requires an infeasible path.
`ValidNum::all` combines comparisons and rejects empty input.

## Byte strings

[src/spec.rs](src/spec.rs) declares the input forms.
[ValidCString](src/spec/valid_c_string.rs) and [ValidString](src/spec/valid_string.rs) check ranges and select the evidence to reuse. [src/logic/strings.rs](src/logic/strings.rs) implements
UTF-8 decoding and C string termination for concrete bytes and symbolic terms.

Implement `Logic::utf8_valid` with a native predicate over the entire sequence,
including the last byte, or delegate to the reference decoder as RAPx does.
The decoder requires `ByteLogic` and cloneable, negatable boolean terms.

```rust,ignore
fn utf8_valid(&self, bytes: &[Self::Int]) -> Option<Self::Bool> {
    Some(safety_tags::strings::valid_utf8(self, bytes))
}
```

The checker and VM use `ValidCStringArgs::input` for the termination mode and
`ValidStringArgs::input` for iterator or byte-count selection.
An unresolved length leaves the obligation open.

| Contract | Required bytes |
| --- | --- |
| `ValidString(iter)` | Bytes in iteration order form a complete UTF-8 sequence. |
| `ValidString(p, u8, n)` | The selected bytes form complete UTF-8 sequences. |
| `ValidCString(p)` | Scanning from `p` reaches a NUL. Bytes after it are irrelevant. |
| `ValidCString(p, n)` | The range contains exactly one NUL at offset `n - 1`. |
| `ValidCString(p, n, with_nul = false)` | None of the selected bytes are NUL. An empty payload is allowed. |

With a length, omitting `with_nul` is equivalent to writing
`ValidCString(p, n, with_nul = true)`. A positional boolean literal is
also accepted. Existing `ValidCStr` annotations remain valid.

Use `with_nul = false` for `CString::from_vec_unchecked`, which appends
a terminator. Use `with_nul = true` for `CString::from_vec_with_nul_unchecked`,
which expects an existing terminator.

A C string can contain non-UTF-8 bytes. An empty UTF-8 range is valid.
An exact C string needs at least one byte for its terminator. RAPx tracks
the start and length of trusted ranges and clears that evidence on writes.

For example, `ValidCString(p, 3)` proves that the first two bytes contain
no NUL. Starting at the second byte gives an exact two-byte string with
the same terminator. A pointer scan alone supplies no exact length.
A UTF-8 subrange can cut through a character, so `ValidString` reuses
evidence only for the same forward byte range.

## Lifetime and ownership rules

[src/spec.rs](src/spec.rs) declares the ownership tags.
[Owning](src/spec/owning.rs) evaluates ownership evidence, while RAPx identifies competing owners.
[PtrFrom](src/spec/ptr_from.rs) matches transfer records.
[src/logic/ownership.rs](src/logic/ownership.rs) defines the evidence types.

- [Alive](src/spec/alive.rs) checks liveness. `Alive(p, 'a)` also requires the source lifetime
  to cover `'a`. The lifetime is independent of a value parameter named `a`.
- `Owning::check` uses ownership evidence, including whether RAPx found another
  live owner of the same allocation.
- `PtrFrom::matching_shares` matches the allocation root and owner type.
  `PtrFrom::check` checks transfer evidence for owner reconstruction.
- `Alias(p)` names the source of an aliasing hazard. For example, use
  `Alias(src)` for `dst.copy_from(src, count)` and `Alias(self)` for
  `self.copy_to(dst, count)`. RAPx uses the operation and live references
  to check the hazard. [`Alias::check_borrow`](src/spec/alias.rs) compares the new
  [`ReferenceView`](src/spec/alias.rs) with each live view. Different
  allocations, two shared views, disjoint ranges, and proven compatible
  reborrows yield `AliasResult::NoConflict`. An incompatible pair that
  can overlap yields `Conflict`. Insufficient evidence yields `Unknown`.
  A conflict takes precedence over an unknown result for another pair.
  For a read, call `Alias::check_read` with a lazy `ReadEffect` query.
  For a memory copy, call `Alias::check_copy`. Both accept a declared
  source hazard or a `Copy` pointee. Otherwise a read consults its effect
  and a copy yields `Unknown`.
  For ownership reconstruction, pass a `TransferEffect` to
  `Alias::check_ownership_transfer`. A pre-existing view, later raw access
  or passing the old pointer to another call yields `Conflict`. Use
  `Unknown` when the source cannot be tracked.

RAPx identifies live references and owners in MIR, resolves lifetime bounds
with rustc and queries byte overlap only when the rule needs it.

## Resources and write permissions

- `Opened(fd)` rejects a provably negative signed Unix descriptor.
  The VM has no descriptor table, so a nonnegative number leaves the
  open state unknown.
- `Pinned(p, 'a)` rejects a provably null raw pointer. The VM lacks
  movement history for the lifetime, so a non-null address alone leaves
  the result unknown.
- `NonVolatile::check_nothing()` always returns `true`. RAPx uses this
  placeholder until it can track volatile accesses. A passing result for
  this property represents an assumption.
- RAPx synthesizes `WriteAccess` internally. A nonempty write requires a
  writable pointer and permission from every enclosing shared borrow.
  A definite denial overrides an unresolved scope.

## Defining a compound predicate

Both `define_compounds!` and `pred!` accept tag calls, inline comparisons and
nested `&&` and `||` expressions. For example, the predicate catalog maps
`addr(p) != 0` to `NonNull(p)` and `addr(p) % align_of(T) == 0` to `Align(p, T)`.
Parameter roles are optional. When specified, use `Ptr`, `Ty`, `Expr` or `Ident`.
Within one block, tag names must be unique and required parameters must
precede optional ones. The return type is always boolean. You may omit
`-> bool` for compatibility with earlier declarations.

Use `?` to omit an argument from nested calls, or `= 1` to supply a value.
Only trailing `Expr` parameters accept defaults, which must be unsuffixed
nonnegative integer literals. An explicit zero overrides the default.
If every leaf in a group is omitted, the group disappears from both the
obligations and the report. A leaf that reaches the binder must produce at
least one property. An empty binding returns an error.

A body may start with immutable `let` bindings followed by one boolean
expression. Each binding can use parameters and earlier bindings. Names
cannot be reused. The parser substitutes these expressions before expanding
tags, so only operations supported by the contract language are available.

### Built-in tags

Add a declaration to `define_compounds!` in
[src/spec/compound.rs](src/spec/compound.rs). For example, `ValidPtr(src, T)`
expands to `NonNull(src) && (Size(T, 0) || Deref(src, T, 1))`.
With `ValidPtr(src)`, the omitted type leaves a gap before the count.
Expansion keeps the shorter form `NonNull(src) && Deref(src)`.

```rust,ignore
ValidPtr(p: Ptr, T: Ty?, n: Expr = 1) -> bool {
    NonNull(p) && (Size(T, 0) || Deref(p, T, n))
}
```

The macro builds the boolean tree and records positional parameter references
at compile time. The registry loads those definitions directly. Expressions
inside arguments, such as `layout.size()`, are parsed and bound when the
compound expands. RAPx uses `spec.expand(args, bind, warn, display)` to bind
the leaves and retain the original call for reporting. Default arguments
are inserted during binding and omitted from the displayed call.
The public `compound::STD_PROPERTIES` constant exposes the
generated source text for tooling.

Both the macro and the runtime parser store the resolved declaration in
`CompoundSpec(Declaration<String>)`. Field reads such as `spec.params` and
calls to `spec.expand` work directly on the wrapper. Callers upgrading from
0.8.82 pass a fourth argument, `display(role, expr)`, to format each supplied
operand. The returned properties already carry their origin.
Use `property.contract_call(names)` for the call with contract roles.
Reports no longer generate separate explanations or store them in
`PropertySpec` or `ContractOrigin`. If you previously
constructed or destructured `CompoundSpec { ... }`, use
`CompoundSpec(Declaration { ... })` with both names imported from
`safety_tags::compound`. Set `defaults: vec![]` for declarations
without defaults. Use `spec.0` to mutate or move declaration fields.

### Crate-local predicates

For a definition local to a crate, depend on `safety-tags` alone. The parser builds on stable Rust. Using `pred!`
in an annotated crate requires nightly Rust to register the `rapx` tool.

```rust
#![feature(register_tool)]
#![register_tool(rapx)]

use safety_tags::pred;

pred!(Readable(p: Ptr, T: Ty, n: Expr = 1) -> bool {
    let a = addr(p);
    a != 0 && a % align_of(T) == 0 && Allocated(p, T, n) && Init(p, T, n)
});
```

Use `#[rapx::requires(Readable(ptr, u8))]` for one byte or
`#[rapx::requires(Readable(ptr, u8, len))]` for an explicit count.
The macro checks the declaration syntax at compile time. RAPx resolves the
predicate names and expands the definition during analysis.

For a sized element type and an unsigned count, a predicate can query
allocation metadata directly.

```rust,ignore
pred!(Covered(p: Ptr, T: Ty, n: Expr = 1) -> bool {
    let a = allocation(p);
    alive(a) && base(a) <= addr(p) && addr(p) + size_of(T) * n <= end(a)
});
```

`Covered(ptr, u8, 3)` checks whether three bytes starting at `ptr` fit in
live storage. The exclusive end is `base(a) + size(a)`. RAPx obtains the
allocation from pointer provenance. Missing provenance or an unknown
endpoint can leave the obligation `UNKNOWN`. The boolean query `alive(a)`
checks storage liveness at this point. The tag `Alive` supports additional
lifetime requirements.

This example requires a live allocation even for zero bytes. Use the
built-in `Allocated` tag for its zero-size rules, dynamically sized objects,
allocator selection and recorded subrange evidence.

## Parsing attributes

- [src/syntax.rs](src/syntax.rs) parses property calls, conditional postconditions
  and inherited method snapshots.
- [src/syntax/loops.rs](src/syntax/loops.rs) parses loop clauses and `@loop_entry` snapshots.

From the workspace root, run `cargo +stable test -p safety-tags` to exercise
the public API or `cargo +stable doc -p safety-tags --no-deps` to build its reference.
