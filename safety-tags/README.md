# safety-tags

This crate defines RAPx safety tags and parses Rust tool attributes on stable
Rust. It re-exports `pred!` from `safety-tags-macros`. RAPx resolves the parsed names against
Rust types and MIR, then checks proof obligations.

## Contract sources

[src/spec.rs](src/spec.rs) declares tag signatures, binding rules and address
predicates. [src/spec/compound.rs](src/spec/compound.rs) declares the built-in
compound tags. The [spec modules](src/spec) implement the other tags as ordinary
Rust methods. The [logic modules](src/logic) supply operations and evidence
types that these methods can use with concrete values or symbolic terms.
[assets](assets) contains the standard library API requirements, trait contracts,
type invariants, user extensions and subsumption rules.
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
primitive, start with a signature in [spec](src/spec.rs). An address predicate
using the supported syntax below works with the existing evaluator. For other
primitives, implement the rule in [spec](src/spec) and connect the verifier's
operands in RAPx through `native_check`.

Run `cargo +stable test -p safety-tags -p safety-tags-macros -p safety-tags-syntax` from the workspace
root. [The IR tests](tests/ir.rs) use simple handles and need no rustc internals.

## Tags and value operations

A tag such as `NonNull(p)` is a predicate and can stand alone in a contract.
Value operations use lowercase names. A read such as `mem(slot)` must appear
inside a predicate, for example `NonNull(mem(slot))`. Other projections
include `unwrap_if_some(x)` and `iter(xs)`. The compound tag `Deref(p, T)`
asserts allocation and bounds.

Function attributes accept these equivalent forms. Inline address comparisons
must match a declared predicate. Numeric comparisons use the `ValidNum` binder.

| Tag | Inline predicate |
| --- | --- |
| `Null(p)` | `addr(p) == 0` |
| `NonNull(p)` | `addr(p) != 0` |
| `Align(p, T)` | `addr(p) % align_of(T) == 0` |
| `Size(T, n)` | `size_of(T) == n` |
| `ValidNum(n <= len)` | `n <= len` |

Tags and inline comparisons can also be mixed in a disjunction, for example
`#[rapx::requires(any(addr(p) == 0, Align(p, u32)))]`. An unconstrained
pointer alone does not prove `Null(p)`. The address must equal zero on
every path reaching the check.

Snapshot comparisons have specific scopes. An inherited method can promise
`return = mem(self)@fn_entry`. A loop invariant can compare a current range
with its entry contents using `mem(x, 0..i) == mem(y, 0..i)@loop_entry`.
The range bounds and pointer types must match.
Native Rust methods in a tag's `impl` block are
called by the verifier and are not general expressions in attribute syntax.

## Reading `--debug-contracts`

The first line shows the contract call and its role. The next line explains
one level of the predicate. For example, `ValidPtr(src, T)` expands to
`NonNull(src) && (Size(T, 0) || Deref(src, T))`. The renderer substitutes
the actual arguments into the compound body and omits missing optional
operands using the same rules as the binder. Documentation comments stay
in the source.

Address predicates generate their displayed comparisons from the declaration.
Native checks use compact report notation. For example, `initialized(src, T, 1)`
denotes the initialization requirement on one element. These descriptions
are for reading the report. Only expressions supported by the attribute
parser can be used as contracts. An inline loop comparison or snapshot
already shows the formula, so the report prints it once.

## Where to add a tag

Edit the `define_properties!` invocation in [src/spec.rs](src/spec.rs).
For example, these declarations define the address checks used by RAPx.

```rust,ignore
Null(p: Target) -> bool { addr(p) == 0 } => Precond;
NonNull(p: Target) -> bool { addr(p) != 0 } => Precond;
Align(p: Target, T: Ty) -> bool { addr(p) % align_of(T) == 0 } => Precond;
```

A function can then use `#[rapx::requires(Align(ptr, u32))]`. The declaration
generates a `PropertyKind`, its argument forms, a logical predicate and a
report template. RAPx binds the arguments and checks the predicate using VM
facts and SMT. No runtime call is inserted.

The short `-> bool` body accepts `addr(p)` or `addr(p) % align_of(T)` compared
with a nonnegative integer literal using `==` or `!=`. Parameter names must
match the signature. Rebuild RAPx after changing built-in declarations.

RAPx checks at compile time that each declared tag has exactly one verification
path, either a generated address predicate or a native checker. The unresolved
placeholder `TobeSpecified` is excluded. A checker can return `Unknown` when
the VM lacks evidence.

## Overloading a tag

Declare the accepted signatures together in `spec.rs`. For example, the
two-argument forms of `InBound` are `(p: Target, T: Ty)` and
`(slice: Target, index: Expr)`.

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

`Binding::RepeatLast` makes the last parameter repeatable. The first
occurrence is required. `ValidNum(a < b, b < c, c < d)` checks all three
comparisons. The interval spelling `ValidNum(n, "[0,len)")` is still accepted.
`ContainNoType(T, Rc, Cell)` checks each excluded type. The selected form
describes the minimum signature. Use `spec.roles(form, args.len())` to
iterate over the actual arguments, including the repeated ones.

## Bounds and allocation

[bounds](src/spec/bounds.rs) implements `InBound` and [memory](src/spec/memory.rs)
implements `Allocated`. [PropertyKind::binding](src/spec.rs) describes how to
bind a selected form. For instance, `InBound(slice, i)` uses `Binding::SliceIndex`
and `Allocated(p, T, allocator = A)` inserts a count of one before `A`.

[Property::memory_access](src/ir.rs) binds the element type and count for
`Allocated`, `Init`, `Typed` and pointer forms of `InBound`. Omitting the count
means one element. An explicit zero stays zero. If a supplied count cannot be
resolved, the access has no known extent. The caller and callee supply their
own operand resolution.

RAPx reads a scalar or range from MIR and supplies a `SliceSelection` to
`InBound::slice`. An element at `len` is out of bounds. A range starting at
`len` with no explicit end selects an empty slice. Inclusive ends are converted
to exclusive ends before the check. An exhausted inclusive iterator selects
`end + 1..end + 1`.

| Bound operands | Method | Condition |
| --- | --- | --- |
| Slice access | `InBound::slice` | Apply the same rule to a caller obligation and a callee assumption. |
| Unsigned index | `InBound::index` | `i < len` |
| Half-open range | `InBound::range` | `start <= end && end <= len` |
| Nonempty span with exclusive end | `InBound::nonempty_range` | `start < end && end <= len` |
| Prefix | `InBound::prefix` | `end <= len` |
| Pointer movement | `InBound::within` | The entire forward or backward movement fits in one allocation. |
| Live allocation or recorded subrange | `Allocated::covers` | A nonnegative byte extent fits forward from the pointer. |
| Concrete unsigned offset | `Allocated::covers_at` | Adding the extent to the offset succeeds and the end fits. |

RAPx supplies the direction, element layout, pointer provenance and allocation
liveness. It handles zero-sized accesses and missing allocation facts before
requesting a coverage proof. Both the checker and the VM use the shared
methods for symbolic bounds.

## Slice index contracts

`IndexInBound::range` checks a normalized span. An exclusive range can be
empty at the end of the slice. Scalars and inclusive ranges must advance.
`IndicesInBound::prefix` checks the prefix against the array capacity and
`IndicesInBound::member` bounds each quantified position. RAPx expands small
arrays or quantifies the element checks. `IndicesDisjoint::ranges` uses the
same index overlap rule as `NonOverlap`. For opaque indices, both
orientations of the overlap relation must be false.

`SliceOffset::within` describes an abstract result in elements.
`SliceOffset::matches` compares the actual address and, for a slice, the
actual length to the expected selection. The verifier needs independent
evidence for the returned metadata to prove an implementation.

## Initialization, type evidence and disjointness

The [memory](src/spec/memory.rs) and [bounds](src/spec/bounds.rs) modules also implement these checks.

- `Init::prefix` checks that the requested elements fit in an initialized
  prefix. `Init::at_byte` also requires a whole-element offset. Loop
  assumptions and proof obligations share `Init::prefix_len`. The proof
  uses `Init::established` to require a matching typed prefix for a
  nonempty request.
- `Typed::direct` accepts the stored type, the element type of a sequence
  view or a matching write. `Typed::written_at_base` requires initialization
  and a known zero offset. Concrete extents use `Allocated::covers_at`.
- `NonOverlap::distinct_roots` requires two known and different allocation
  roots. Otherwise `NonOverlap::regions` and `NonOverlap::elements` check
  memory ranges. Empty memory regions are disjoint. For slice indices,
  `NonOverlap::index_overlap` counts an empty range strictly inside another
  range as an intersection.

RAPx tracks writes, resolves types and projections, and constructs the pairs
to check. [src/logic/formula.rs](src/logic/formula.rs) supplies the shared arithmetic
interface and conversion from elements to bytes.

## Numeric and layout rules

[Size::bytes](src/spec/layout.rs) compares an exact layout with the requested byte count.
`Size::fits_fields` rejects counts smaller than any known field.
The historical `Size(T, sized)` spelling requires a known nonzero size.
A zero-sized type can implement Rust's `Sized` trait. Missing layout information
does not establish either zero size or dynamic sizing.

[ValidNum](src/spec/values.rs) uses [numeric](src/logic/numeric.rs), which defines the six `ValidNum` relations and
their spelling. When the left operand is a range represented by its exclusive
end, `index < capacity` becomes `end <= capacity`.

`NoPadding::fields` and `NoPadding::array` check layouts supplied recursively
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

[Trait::check](src/spec/traits.rs) uses compiler evidence for `Copy`, `Sized` and declared bounds.
`ContainNoType`, `NoRawPtr` and `RefSend` use three possible structural
findings. An unresolved generic component keeps the result unknown unless
a forbidden component has already been found. `NoInternalMut`,
`UniInternalMut` and `AtomicUpdate` combine evidence about writes, atomic
operations, synchronization and cloning.

`Unwrap(value, Some)` compares the enum discriminant with the value rustc
assigns to the named variant. `Unreachable()` requires an infeasible path.
`ValidNum::all` combines comparisons and rejects empty input.

## Byte strings

[src/spec.rs](src/spec.rs) defines the input forms. [String predicates](src/spec/strings.rs) determine when a previously
proved range can be reused. [src/logic/strings.rs](src/logic/strings.rs) implements
UTF-8 decoding and C string termination for concrete bytes and symbolic terms.
The checker, VM and report use `ValidCString::input` for the default flag.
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

[src/spec/ownership.rs](src/spec/ownership.rs) implements the ownership rules.
[src/logic/ownership.rs](src/logic/ownership.rs) defines the evidence types.

- `Alive(p)` checks liveness. `Alive(p, 'a)` also requires the source lifetime
  to cover `'a`. The lifetime is independent of a value parameter named `a`.
- `Owning::check` uses ownership evidence and `Owning::competing` identifies
  other live owners of the same allocation.
- `PtrFrom::matching_shares` matches the allocation root and owner type.
  `PtrFrom::check` checks transfer evidence for owner reconstruction.
- `Alias(p)` describes a hazard with another live place. `Alias(p, q)` names
  both targets. `Alias::conflict` returns `Some(true)` for a conflict and
  `None` when the required byte overlap cannot be resolved.

RAPx identifies live references and owners in MIR, resolves lifetime bounds
with rustc and queries byte overlap only when the rule needs it.

## Resources and write permissions

- `Opened(fd)` rejects a provably negative signed Unix descriptor.
  The VM has no descriptor table, so a nonnegative number leaves the
  open state unknown.
- `Pinned(p, 'a)` rejects a provably null raw pointer. The VM lacks
  movement history for the lifetime, so a non-null address alone leaves
  the result unknown.
- `NonVolatile` remains an explicit model assumption. The VM does not track
  mixed volatile and ordinary accesses.
- RAPx synthesizes `WriteAccess` internally. A nonempty write requires a
  writable pointer and permission from every enclosing shared borrow.
  A definite denial overrides an unresolved scope.

## Defining a compound predicate

Both `define_compounds!` and `pred!` accept tag calls, inline comparisons and
nested `&&` and `||` expressions. For example, the predicate catalog maps
`addr(p) != 0` to `NonNull(p)` and `addr(p) % align_of(T) == 0` to `Align(p, T)`.
Parameter roles are optional. When specified, use `Ptr`, `Ty`, `Expr` or `Ident`.
Within one block, tag names must be unique and required parameters must
precede optional ones.

### Built-in tags

Add a declaration to `define_compounds!` in
[src/spec/compound.rs](src/spec/compound.rs). A trailing `?` marks an optional
parameter. For example, `ValidPtr(src, T)` omits `n` and expands to
`NonNull(src) && (Size(T, 0) || Deref(src, T))`.

```rust,ignore
ValidPtr(p: Ptr, T: Ty?, n: Expr?) {
    NonNull(p) && (Size(T, 0) || Deref(p, T, n))
}
```

The macro builds the boolean tree and records positional parameter references
at compile time. The registry loads those definitions directly. Expressions
inside arguments, such as `layout.size()`, are parsed and bound when the
compound expands. The public `compound::STD_PROPERTIES` constant exposes the
generated source text for tooling.

Both the macro and the runtime parser store the resolved declaration in
`CompoundSpec(Declaration<String>)`. Field reads such as `spec.params` and
calls such as `spec.expand(...)` work directly on the wrapper. If you previously
constructed or destructured `CompoundSpec { ... }`, use
`CompoundSpec(Declaration { ... })` with both names imported from
`safety_tags::compound`. Use `spec.0` to mutate or move declaration fields.

### User extensions

[assets/user-compound-properties.rs](assets/user-compound-properties.rs)
provides deployment-wide definitions after a rebuild. RAPx registers them
after the built-ins, so a name can override a built-in compound.

For a definition local to a crate, depend on `safety-tags` alone. The parser builds on stable Rust. Using `pred!`
in an annotated crate requires nightly Rust to register the `rapx` tool.

```rust
#![feature(register_tool)]
#![register_tool(rapx)]

use safety_tags::pred;

pred!(Readable(p: Ptr, T: Ty, n: Expr) {
    addr(p) != 0 && addr(p) % align_of(T) == 0 && Allocated(p, T, n) && Init(p, T, n)
});
```

Use `#[rapx::requires(Readable(ptr, u8, len))]` on a function to apply it.
The macro checks the declaration syntax at compile time. RAPx resolves the
predicate names and expands the definition during analysis.

## Parsing attributes

- [src/syntax.rs](src/syntax.rs) parses property calls, conditional postconditions
  and inherited method snapshots.
- [src/syntax/loops.rs](src/syntax/loops.rs) parses loop clauses and `@loop_entry` snapshots.

From the workspace root, run `cargo +stable test -p safety-tags` to exercise
the public API or `cargo +stable doc -p safety-tags --no-deps` to build its reference.
