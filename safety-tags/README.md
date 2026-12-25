# safety-tags

This crate defines RAPx safety tags and parses Rust tool attributes on stable
Rust. It re-exports `pred!` from `safety-tags-macros`. RAPx resolves the parsed names against
Rust types and MIR, then checks proof obligations.

## Contract sources

[src/spec.rs](src/spec.rs) declares tag signatures, binding rules, symbolic formulas
and evidence methods. [declare.rs](src/spec/declare.rs) generates the registry
and methods. [signature.rs](src/spec/signature.rs) resolves overloaded calls.
[src/spec/compound.rs](src/spec/compound.rs) declares the built-in
compound tags. The [spec modules](src/spec) provide supporting Rust algorithms
for bounds, layout, ownership, memory and string checks. The [logic modules](src/logic) supply operations and evidence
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
primitive, start with a signature in [spec](src/spec.rs). An address predicate
using the supported syntax below works with the existing evaluator. For other
primitives, add symbolic rules or [evidence methods](#evidence-methods)
beside the signature and connect the verifier's operands through `native_check`.
Keep supporting algorithms in [spec](src/spec).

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
Null(p: Target): Precond { addr(p) == 0 }
NonNull(p: Target): Precond { addr(p) != 0 }
Align(p: Target, T: Ty): Precond { addr(p) % align_of(T) == 0 }
```

Every overload shares the roles after the signature. The first role is the
default. For example, `Init` declares `Precond | Hazard | Option`.
Braces enclose a predicate, named rules, or an `evidence` block.
A declaration without a body ends with a semicolon.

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
generates a `PropertyKind`, its argument forms and a logical predicate.
RAPx binds the arguments and checks the predicate using VM
facts and SMT. No runtime call is inserted.

The short address predicate body accepts `addr(p)` or `addr(p) % align_of(T)` compared
with a nonnegative integer literal using `==` or `!=`. Parameter names must
match the signature. Rebuild RAPx after changing built-in declarations.

RAPx checks at compile time that each declared tag has exactly one verification
path, either a generated address predicate or a native checker. The unresolved
placeholder `TobeSpecified` is excluded. A checker can return `Unknown` when
the VM lacks evidence.

## Overloading a tag

Declare the accepted signatures together in `spec.rs`. For example,
`InBound` accepts both `(p: Target, T: Ty, count: Expr = 1)` and
`(slice: Target, index: Expr)`. Omitting the pointer count selects one
element. An explicit zero remains zero. A signature can declare one integer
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

`Binding::RepeatLast` makes the last parameter repeatable. The first
occurrence is required. `ValidNum(a < b, b < c, c < d)` checks all three
comparisons. The interval spelling `ValidNum(n, "[0,len)")` is still accepted.
`ContainNoType(T, Rc, Cell)` checks each excluded type. The selected form
describes the minimum signature. Use `spec.roles(form, args.len())` to
iterate over the actual arguments, including the repeated ones.

## Bounds and allocation

[src/spec.rs](src/spec.rs) lists the public signatures and the formulas for
`InBound` and `Allocated`. [bounds.rs](src/spec/bounds.rs) selects a rule for
each index shape and pointer direction. [memory.rs](src/spec/memory.rs)
handles concrete offsets and calls the declared coverage rule for subranges. `PropertyKind::binding` describes
how to bind a selected form. For instance, `InBound(slice, i)` uses `Binding::SliceIndex`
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
| Forward movement | `InBound::forward` | `base <= p && p + extent <= limit` |
| Backward movement | `InBound::backward` | `base <= p - extent && p <= limit` |
| Live allocation or recorded subrange | `Allocated::covers` | A nonnegative byte extent fits forward from the pointer. |
| Concrete unsigned offset | `Allocated::covers_at` | Adding the extent to the offset succeeds and the end fits. |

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

`Allocated::check` combines storage liveness and spatial coverage.
`Allocated::range` checks only the spatial part when the host has separate
lifetime evidence. `InBound::movement` checks forward or backward movement
independently of storage lifetime. The separate `Alive` tag also checks
lifetime requirements such as outliving a return value.

Source contracts and [crate-local predicates](#crate-local-predicates) can
query the same facts. For example, `#[rapx::requires(size(allocation(ptr)) >= 2)]`
requires a total allocation size of at least two bytes. The remaining space
at an interior pointer can be smaller.

### Reading a built-in formula

The `Allocated` declaration in [src/spec.rs](src/spec.rs) lists the public
call forms and defines the general rule for a resolved byte range.

```rust,ignore
fn check(p: Ptr, bytes: Expr) -> bool {
    let a = allocation(p);
    alive(a) && (0 <= bytes && InBound::forward(base(a), end(a), addr(p), bytes))
}
```

`InBound::forward` checks that the pointer and the end of the access fit
inside the allocation. This clause generates `Allocated::check`. RAPx resolves the type, count and
slice metadata before passing the byte extent to the rule. For example,
three `u32` elements require twelve bytes. The public contract remains
`Allocated(p, u32, 3)`. A rule starting with a `Ptr` operand can query
memory. Its remaining operands are resolved integer expressions.

The verifier handles zero-sized accesses, concrete offsets, typed storage
and recorded subranges separately. A known dead allocation fails the rule
even if its size is unknown. A live allocation with an unknown extent
needs independent evidence of coverage.

A single tag can declare several numeric rules. Their untyped operands
are already bound integers. The following rules belong to `InBound`.

```rust,ignore
fn index(i, len) -> bool { i < len }
fn range(start, end, len) -> bool { start <= end && end <= len }
fn forward(base, limit, p, extent) -> bool { base <= p && p + extent <= limit }
fn backward(base, limit, p, extent) -> bool { base <= p - extent && p <= limit }
```

For `InBound(slice, i)`, both the caller and callee pass a `SliceSelection`
to `InBound::slice`. It dispatches to `index`, `range` or `prefix`. For
pointer movement, `InBound::within` and `InBound::movement` use the same
directional rules. The limit is the exclusive allocation endpoint.

The internal [`formula!` macro](macros/src/formula.rs) translates each
comparison into a [`Logic`](src/logic/formula.rs)
operation. Symbolic operands combine into a solver expression. A concrete
`alive(a)` guard can decide the result before the endpoint is queried.

`Allocated::covers` requires a nonnegative byte count and reuses
`InBound::forward`. Together they check
`0 <= bytes && base <= p && p + bytes <= base + size`.
When the allocation size is unknown, RAPx looks for a recorded subrange.
Without sufficient evidence, the range check returns `UNKNOWN`.
For a crate-local predicate, use `pred!` and call `Allocated` or `InBound`
to obtain the corresponding checks.

## Slice index contracts

`IndexInBound::range` checks a normalized span. An exclusive range can be
empty at the end of the slice. Scalars and inclusive ranges must advance.
`IndicesInBound::prefix` checks the prefix against the array capacity and
`IndicesInBound::member` bounds each quantified position. RAPx expands small
arrays or quantifies the element checks. `IndicesDisjoint::ranges` uses the
same index overlap rule as `NonOverlap`. For opaque indices, both
orientations of the overlap relation must be false.

[`SliceOffset::within`](src/spec.rs) checks that a selection fits in the input
slice. It measures `offset`, `count` and `slice_len` in elements, even for
zero-sized types. At `offset = slice_len = 4`, `count = Some(0)` selects a
valid empty slice. The same offset is invalid for `count = None`, which
selects one element.

`SliceOffset::matches` compares addresses and, for a slice result, lengths.
RAPx supplies `Some((actual_len, expected_len))` for a slice. If either
length is unavailable, the check remains unresolved. Only a thin pointer
uses the address-only branch.

A result of length zero matches an empty range but fails for `1..3`.
To check such a counterexample, RAPx fixes the selected start, selected
length, input length and available generic element size. It checks that
the input is feasible and asks whether any matching result remains possible
on this path. The returned address and length stay free of model bindings.
An unresolved result can therefore remain `UNKNOWN`.

## Evidence methods

A built-in tag can combine symbolic formulas with an `evidence` block.
Its methods are ordinary Rust compiled on the tag type. For example,
`Owning` receives facts about the allocation and any competing owner.

```rust,ignore
evidence {
    pub fn check(facts: Ownership, competing_owner: bool) -> Option<bool> {
        if competing_owner {
            return Some(false);
        }
        (facts.declared_owner || facts.trusted_origin()).then_some(true)
    }
}
```

Here `Some(false)` records a competing owner. With no competing owner
and no evidence of ownership, `None` leaves the decision open. RAPx
collects the facts and invokes the compiled method. Contract authors
write `Owning(p)`. The internal `evidence` syntax is only for built-ins.

## Initialization, type evidence and disjointness

Built-in rules in [src/spec.rs](src/spec.rs) can call a rule on the same
tag with `Self::` or on another tag with its name. A `match` selects a
formula based on the evidence available to the verifier.

```rust,ignore
fn established(len, count, prefix: Option<Int>) -> bool {
    Self::prefix_len(len, count) && match prefix {
        Some(initialized) => count <= initialized,
        None => count == 0,
    }
}
```

Here the presence of a prefix is known at verification time. Its length
can be symbolic. For example, a buffer of length eight with three elements
known initialized permits a request for three elements. With no prefix
evidence, this rule can prove only a request for zero elements. The
`match` syntax shown here is internal to built-in rules.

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

[Size::bytes](src/spec.rs) compares an exact layout with the requested byte count.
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

[Trait::check](src/spec.rs) uses compiler evidence for `Copy`, `Sized` and declared bounds.
`ContainNoType`, `NoRawPtr` and `RefSend` use three possible structural
findings. An unresolved generic component keeps the result unknown unless
a forbidden component has already been found. `NoInternalMut`,
`UniInternalMut` and `AtomicUpdate` combine evidence about writes, atomic
operations, synchronization and cloning.

`Unwrap(value, Some)` compares the enum discriminant with the value rustc
assigns to the named variant. `Unreachable()` requires an infeasible path.
`ValidNum::all` combines comparisons and rejects empty input.

## Byte strings

[src/spec.rs](src/spec.rs) defines the input forms and range comparisons.
[String predicates](src/spec/strings.rs) select the evidence to reuse. [src/logic/strings.rs](src/logic/strings.rs) implements
UTF-8 decoding and C string termination for concrete bytes and symbolic terms.
The checker and VM use `ValidCString::input` for the default flag.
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

[src/spec.rs](src/spec.rs) declares the ownership decisions.
[src/spec/ownership.rs](src/spec/ownership.rs) identifies competing owners
and matches transfer records.
[src/logic/ownership.rs](src/logic/ownership.rs) defines the evidence types.

- `Alive(p)` checks liveness. `Alive(p, 'a)` also requires the source lifetime
  to cover `'a`. The lifetime is independent of a value parameter named `a`.
- `Owning::check` uses ownership evidence and `Owning::competing` identifies
  other live owners of the same allocation.
- `PtrFrom::matching_shares` matches the allocation root and owner type.
  `PtrFrom::check` checks transfer evidence for owner reconstruction.
- `Alias(p)` names the source of an aliasing hazard. For example, use
  `Alias(src)` for `dst.copy_from(src, count)` and `Alias(self)` for
  `self.copy_to(dst, count)`. RAPx uses the operation and live references
  to check the hazard. [`Alias::conflict`](src/spec.rs) compares the new
  [`ReferenceView`](src/spec/ownership.rs) with each live view. Different
  allocations, two shared views, disjoint ranges, and proven compatible
  reborrows yield `AliasResult::NoConflict`. An incompatible pair that
  can overlap yields `Conflict`. Insufficient evidence yields `Unknown`.
  A conflict takes precedence over an unknown result for another pair.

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
