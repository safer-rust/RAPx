//! Symbolic values, provenance, and facts carried by a VM value.

use rustc_abi::{FieldIdx, VariantIdx};
use rustc_hir::def_id::DefId;
use rustc_middle::{
    mir::{BinOp, Local},
    ty::Ty,
};
use z3::ast::{Bool, Int};

use super::state::AllocId;
use crate::util::def_use::PlaceKey;

/// The structure of a pointer's byte offset, when it has one.
///
/// Each variant lets the verifier use a cheaper, more precise proof: `Field`
/// carries the "field in-bounds" guarantee (`offset + size_of(field) <=
/// size_of(container)`, e.g. `Option::as_slice`), and `Element(k)` tracks the
/// element index so `InBound` checks `k + count <= slice_len` linearly instead
/// of the non-linear byte form `(k+count)·S <= len·S` (undecidable in Z3 NIA
/// for a generic `S`).
#[derive(Clone, Debug)]
pub(crate) enum OffsetKind {
    /// Compile-time field offset (`offset_of!`), including a first field at 0.
    Field,
    /// Element index and byte stride; byte offset is `index · stride`.
    Element { index: Int, stride: Int },
    /// A byte-strided or otherwise unclassifiable offset (`byte_add`).
    Byte,
}

/// Pointer provenance: which allocation, at what byte offset, and (when known)
/// what structure that offset has.
#[derive(Clone, Debug)]
pub(crate) struct Provenance {
    /// The allocation this pointer derives from.
    pub alloc_id: AllocId,
    /// Byte offset from the allocation base; zero for a base pointer.
    pub offset: Int,
    /// Offset structure; `None` means a base or an unclassified address calculation.
    pub offset_kind: Option<OffsetKind>,
}

/// The byte ranges where a shared borrow permits interior mutability.
#[derive(Clone, Debug)]
pub(crate) struct InteriorMutabilityScope {
    pub base: Int,
    /// Disjoint byte ranges known to be writable. Missing layout is represented
    /// by `None`, so it cannot discharge a nonempty write.
    pub ranges: Option<std::rc::Rc<[std::ops::Range<Int>]>>,
}

/// Value-level facts about a symbolic value (nullness, alignment, bounds, and
/// relationships to other values). These travel *with* the value — a
/// [`VmValue`] leaves its allocation when passed as an operand or stashed in
/// `InlineCtx::deferred_field_writes` — so they live on the value, not the
/// allocation. The allocation-level counterpart to `init` is
/// `ContentFacts::init`; the two facts are updated for their respective views.
///
/// `PartialEq`/`Eq` are deliberately *not* derived: `align_n` is a Z3 AST
/// whose equality is structural (`Z3_is_eq_ast`), not semantic, so comparing
/// two `ValueFacts` would silently report semantically-equal values as
/// unequal.
#[derive(Clone, Debug, Default)]
pub(crate) struct ValueFacts {
    /// The pointer value is known to be non-null.
    pub non_null: bool,
    /// A shared-reference origin forbids writes through this pointer.
    pub read_only: bool,
    /// Interior mutability bounds inherited from the pointer's shared borrows.
    pub interior_mutability_scopes: Vec<InteriorMutabilityScope>,
    /// The pointer is known to be dangling.
    pub dangling: bool,
    /// The value came from a parameter, a constant or a call, and not from an
    /// unsafe operation here, so it is valid by its type.
    pub received: bool,
    /// The value is known to be initialized.
    pub init: bool,
    /// Slice bounds established for this index value by `InBound` contracts.
    pub index_bounds: Option<Box<Vec<IndexBoundFact>>>,
    /// Known divisor `n` for which `z3_term % n == 0`, possibly symbolic.
    pub align_n: Option<Int>,
    /// ID of the raw owner share carried by this pointer and its copies.
    pub into_raw_id: Option<usize>,
    /// The bitwise copy in `value_copies` that read this value from memory.
    pub read_by: Option<usize>,
}

/// A checked slice/index relation carried by an index value when `SliceIndex` cannot be reduced to arithmetic.
#[derive(Clone, Debug)]
pub(crate) struct IndexBoundFact {
    /// Address of the slice whose bound was checked.
    pub slice_addr: Int,
    /// Slice length at the time of the bound check.
    pub slice_len: Int,
    /// Scalar index value or aggregate index address captured by the bound fact.
    pub index_term: Int,
}

/// A symbolic value tracked by the VM.
///
/// # Semantics of `z3_term`
///
/// - For pointer/reference types (`&T`, `*const T`, `*mut T`, `Box<T>`, etc.):
///   `z3_term` represents the **address** in the VM's logical address space.
/// - For scalar types (integers, `bool`, `char`): `z3_term` represents the **value**.
/// - For aggregate types (struct, tuple, enum): `z3_term` is the base address of
///   the stack allocation backing the aggregate.
///
/// When `provenance` is `Some`, the following relationship holds and is
/// asserted into the solver at check time:
///   `z3_term == alloc[provenance.alloc_id].base + provenance.offset`
#[derive(Clone, Debug)]
pub(crate) struct VmValue<'tcx> {
    /// Symbolic address or scalar value, according to `ty`.
    pub z3_term: Int,
    /// Rust type used to interpret the symbolic term.
    pub ty: Ty<'tcx>,
    /// Allocation origin and offset, when this is a pointer.
    pub provenance: Option<Provenance>,
    /// Facts that travel with this value through copies and calls.
    pub facts: ValueFacts,
    /// Semantic origin used by guard and arithmetic reasoning.
    pub source: ValueSource,
}

impl<'tcx> VmValue<'tcx> {
    pub(crate) fn new(term: Int, ty: Ty<'tcx>) -> Self {
        VmValue {
            z3_term: term,
            ty,
            provenance: None,
            facts: ValueFacts::default(),
            source: ValueSource::None,
        }
    }

    /// Convenience: extract the `AllocId` from provenance, if any.
    pub(crate) fn provenance_alloc_id(&self) -> Option<AllocId> {
        self.provenance.as_ref().map(|p| p.alloc_id)
    }

    /// Explicit access types take precedence over the pointer's own type.
    /// An unresolved projection can be supplied by the concrete pointee.
    pub(crate) fn access_ty(&self, required: Option<Ty<'tcx>>) -> Option<Ty<'tcx>> {
        required
            .filter(|ty| !matches!(ty.kind(), rustc_middle::ty::TyKind::Alias(..)))
            .or_else(|| crate::util::mir_utils::pointee_ty(self.ty))
            .or(required)
    }

    /// Length stored on this slice value.
    pub(crate) fn slice_metadata_len(&self) -> Option<&Int> {
        match &self.source {
            ValueSource::SliceLen(len) => Some(len),
            _ => None,
        }
    }

    /// Symbolic enum discriminant, if known.
    pub(crate) fn discriminant(&self) -> Option<&Int> {
        match &self.source {
            ValueSource::EnumInput { tree, node } => tree[*node].tag.as_ref(),
            ValueSource::KnownDiscriminant(d)
            | ValueSource::NonZeroOption {
                discriminant: d, ..
            } => Some(d),
            _ => None,
        }
    }

    /// Select an immutable input slot. Mutable writes take precedence over
    /// these slots in the allocation's active view.
    pub(super) fn input_payload(
        &self,
        tcx: rustc_middle::ty::TyCtxt<'tcx>,
        variant: Option<usize>,
        field: usize,
    ) -> Option<Self> {
        let ValueSource::EnumInput { tree, node } = &self.source else {
            return None;
        };
        let &child = tree[*node].fields.get(&(variant, field))?;
        let ty = if let Some(index) = variant {
            let rustc_middle::ty::TyKind::Adt(adt, args) = self.ty.kind() else {
                return None;
            };
            let def = adt
                .variants()
                .get(VariantIdx::from_usize(index))?
                .fields
                .get(FieldIdx::from_usize(field))?;
            crate::util::mir_utils::field_ty(tcx, def, args)
        } else {
            crate::util::mir_utils::projected_field_ty(tcx, self.ty, &[field])?
        };
        let mut value = Self::new(tree[child].term.clone(), ty);
        if !tree[child].fields.is_empty() || tree[child].tag.is_some() {
            value.source = ValueSource::EnumInput {
                tree: tree.clone(),
                node: child,
            };
        }
        value.facts.init = true;
        Some(value)
    }

    /// Read the payload of a scalar represented as `Option<NonZero<T>>`.
    pub(crate) fn nonzero_payload(&self, variant: usize, field: usize) -> Option<Self> {
        let ValueSource::NonZeroOption {
            variant: some,
            field: payload,
            ..
        } = &self.source
        else {
            return None;
        };
        if variant != some.as_usize() || field != payload.as_usize() {
            return None;
        }
        let rustc_middle::ty::TyKind::Adt(_, args) = self.ty.kind() else {
            return None;
        };
        let mut payload = Self::new(self.z3_term.clone(), args.type_at(0));
        payload.facts.init = self.facts.init;
        Some(payload)
    }

    /// Direct boolean condition of a comparison result, if any.
    pub(crate) fn bool_cond(&self) -> Option<&Bool> {
        match &self.source {
            ValueSource::Comparison { cond, .. } => Some(cond),
            _ => None,
        }
    }
}

/// Flat input tree shared by copies. Each edge identifies the variant
/// (absent for tuples and structs) as well as the declaration field index.
#[derive(Debug)]
pub(crate) struct EnumInputNode {
    pub(super) term: Int,
    pub(super) tag: Option<Int>,
    pub(super) fields: crate::compat::FxHashMap<(Option<usize>, usize), usize>,
}

/// The extra semantics attached to a value, beyond its term/type/provenance.
///
/// A value carries one semantic origin, such as a field borrow, slice length,
/// enum discriminant, or arithmetic result. Operand sources support guard
/// inference and division reasoning.
#[derive(Clone, Debug)]
pub(crate) enum ValueSource {
    /// No extra semantics.
    None,
    /// A literal bound to an inlined callee parameter at this call site.
    CallsiteConst,
    /// The stored scalar value of a shared primitive reference parameter.
    SharedScalarReferent,
    /// Value behind a shared integer borrow when the field address is opaque.
    BorrowedInteger(Int),
    /// A shared borrow keeps the enum discriminant stable across a method call.
    BorrowedDiscriminant(Int),
    /// The original storage identity of a by-value index array parameter.
    IndexArrayInput(AllocId),
    /// Immutable input slot captured by a proved receiver snapshot.
    EntryIndex { allocation: Int, position: Int },
    /// Bytes carried by a constant byte-array reference through generic calls.
    ConstBytes(Vec<u8>),
    /// Length metadata carried by a slice pointer or reference.
    SliceLen(Int),
    /// Address derived from an extern static whose linked definition is unavailable.
    ExternalStatic(DefId),
    /// A compile-time `offset_of!` field offset.
    FieldOffset,
    /// Original pointer relation for address checks; integer arithmetic grants no provenance.
    ExposedAddress {
        address: Int,
        provenance: Provenance,
    },
    /// Borrow of a field path rooted at a caller local.
    FieldBorrow {
        base: Local,
        fields: Vec<usize>,
        variants: Vec<(usize, VariantIdx)>,
    },
    /// A known enum discriminant.
    KnownDiscriminant(Int),
    EnumInput {
        tree: std::rc::Rc<Vec<EnumInputNode>>,
        node: usize,
    },
    /// A zero-niche Option with its original scalar value still in `z3_term`.
    NonZeroOption {
        discriminant: Int,
        variant: rustc_abi::VariantIdx,
        field: rustc_abi::FieldIdx,
    },
    /// Variant whose payload fields are being written before `SetDiscriminant`.
    PendingEnumVariant(Int),
    /// A comparison result (`Eq`/`Ne`/`Le`/`Lt`/`Ge`/`Gt`): the operands and
    /// the direct boolean condition (`offset <= len`) carried alongside the
    /// ite-encoded term.
    Comparison {
        lhs: Option<PlaceKey>,
        rhs: Option<PlaceKey>,
        op: BinOp,
        cond: Bool,
    },
    /// A non-comparison binary-op result (`Add`/`Sub`/…/`Div`/`Rem`): the
    /// operands and operator.
    BinaryOp {
        lhs: Option<PlaceKey>,
        rhs: Option<PlaceKey>,
        op: BinOp,
    },
}

impl ValueSource {
    /// The `(lhs, rhs, op)` of a binary-op/comparison result, if this value is
    /// one.
    pub(crate) fn operands(&self) -> Option<(&Option<PlaceKey>, &Option<PlaceKey>, BinOp)> {
        match self {
            ValueSource::Comparison { lhs, rhs, op, .. } => Some((lhs, rhs, *op)),
            ValueSource::BinaryOp { lhs, rhs, op } => Some((lhs, rhs, *op)),
            _ => None,
        }
    }

    /// Just the field-offset part of this source: `FieldOffset` if it is one,
    /// otherwise `None`.
    pub(crate) fn field_offset_only(&self) -> ValueSource {
        match self {
            ValueSource::FieldOffset => ValueSource::FieldOffset,
            _ => ValueSource::None,
        }
    }
}
