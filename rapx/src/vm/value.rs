//! Symbolic values, provenance, and facts carried by a VM value.

#[cfg(not(rapx_ty_kind_ref))]
use crate::compat::TyKindRef as _;
use rustc_middle::{
    mir::{BinOp, Local},
    ty::{Mutability, Ty, TyCtxt, TyKind},
};
use z3::ast::{Bool, Int};

use super::state::AllocId;
use crate::def_ids::type_ids;
use crate::util::def_use::PlaceKey;
use crate::util::mir_utils;

/// The structure of a pointer's byte offset, when it has one.
///
/// Each variant lets the verifier use a cheaper, more precise proof: `Field`
/// carries the "field in-bounds" guarantee (`offset + size_of(field) <=
/// size_of(container)`, e.g. `Option::as_slice`), and `Element(k)` tracks the
/// element index so `InBound` checks `k + count <= slice_len` linearly instead
/// of the non-linear byte form `(k+count)·S <= len·S` (undecidable in Z3 NIA
/// for a generic `S`).
#[derive(Clone, Debug)]
pub(crate) enum OffsetKind<'z3> {
    /// Compile-time field offset (`offset_of!`), including a first field at 0.
    Field,
    /// Element index and byte stride; byte offset is `index · stride`.
    Element { index: Int<'z3>, stride: Int<'z3> },
    /// A byte-strided or otherwise unclassifiable offset (`byte_add`).
    Byte,
}

/// Pointer provenance: which allocation, at what byte offset, and (when known)
/// what structure that offset has.
#[derive(Clone, Debug)]
pub(crate) struct Provenance<'z3> {
    /// The allocation this pointer derives from.
    pub alloc_id: AllocId,
    /// Byte offset from the allocation base; zero for a base pointer.
    pub offset: Int<'z3>,
    /// Offset structure; `None` means a base or an unclassified address calculation.
    pub offset_kind: Option<OffsetKind<'z3>>,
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
pub(crate) struct ValueFacts<'z3> {
    /// The pointer value is known to be non-null.
    pub non_null: bool,
    /// A shared-reference origin forbids writes through this pointer.
    pub read_only: bool,
    /// The pointer is known to be dangling.
    pub dangling: bool,
    /// The value is known to be initialized.
    pub init: bool,
    /// The pointer is known to stay within its allocation.
    pub in_bounds: bool,
    /// Slice bounds established for this index value by `InBound` contracts.
    pub index_bounds: Option<Box<Vec<IndexBoundFact<'z3>>>>,
    /// Known divisor `n` for which `z3_term % n == 0`, possibly symbolic.
    pub align_n: Option<Int<'z3>>,
    /// ID of the raw owner share carried by this pointer and its copies.
    pub into_raw_id: Option<usize>,
}

/// Shared references restrict writes except within an `UnsafeCell` element.
pub(crate) fn shared_ref_is_read_only<'tcx>(tcx: TyCtxt<'tcx>, ty: Ty<'tcx>) -> bool {
    let TyKind::Ref(_, pointee, Mutability::Not) = ty.kind_ref() else {
        return false;
    };
    let element = match pointee.kind_ref() {
        TyKind::Slice(element) | TyKind::Array(element, _) => *element,
        _ => *pointee,
    };
    fn is_unsafe_cell_storage<'tcx>(tcx: TyCtxt<'tcx>, ty: Ty<'tcx>) -> bool {
        let TyKind::Adt(adt, args) = ty.kind_ref() else {
            return false;
        };
        if type_ids::is_unsafe_cell_type(adt.did()) {
            return true;
        }
        if !adt.is_struct() || !adt.repr().transparent() || adt.non_enum_variant().fields.len() != 1
        {
            return false;
        }
        let field = adt.non_enum_variant().fields.iter().next().unwrap();
        is_unsafe_cell_storage(tcx, mir_utils::field_ty(tcx, field, args))
    }
    !is_unsafe_cell_storage(tcx, element)
}

/// A checked slice/index relation carried by an index value when `SliceIndex` cannot be reduced to arithmetic.
#[derive(Clone, Debug)]
pub(crate) struct IndexBoundFact<'z3> {
    /// Address of the slice whose bound was checked.
    pub slice_addr: Int<'z3>,
    /// Slice length at the time of the bound check.
    pub slice_len: Int<'z3>,
    /// Scalar index value or aggregate index address captured by the bound fact.
    pub index_term: Int<'z3>,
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
pub(crate) struct VmValue<'z3, 'tcx> {
    /// Symbolic address or scalar value, according to `ty`.
    pub z3_term: Int<'z3>,
    /// Rust type used to interpret the symbolic term.
    pub ty: Ty<'tcx>,
    /// Allocation origin and offset, when this is a pointer.
    pub provenance: Option<Provenance<'z3>>,
    /// Facts that travel with this value through copies and calls.
    pub facts: ValueFacts<'z3>,
    /// Semantic origin used by guard and arithmetic reasoning.
    pub source: ValueSource<'z3>,
}

impl<'z3, 'tcx> VmValue<'z3, 'tcx> {
    pub(crate) fn new(term: Int<'z3>, ty: Ty<'tcx>) -> Self {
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

    /// Symbolic enum discriminant, if known.
    pub(crate) fn discriminant(&self) -> Option<&Int<'z3>> {
        match &self.source {
            ValueSource::KnownDiscriminant(d) => Some(d),
            _ => None,
        }
    }

    /// Direct boolean condition of a comparison result, if any.
    pub(crate) fn bool_cond(&self) -> Option<&Bool<'z3>> {
        match &self.source {
            ValueSource::Comparison { cond, .. } => Some(cond),
            _ => None,
        }
    }
}

/// The extra semantics attached to a value, beyond its term/type/provenance.
///
/// A value carries one semantic origin, such as a field borrow, slice length,
/// enum discriminant, or arithmetic result. Operand sources support guard
/// inference and division reasoning.
#[derive(Clone, Debug)]
pub(crate) enum ValueSource<'z3> {
    /// No extra semantics.
    None,
    /// A literal bound to an inlined callee parameter at this call site.
    CallsiteConst,
    /// The stored scalar value of a shared primitive reference parameter.
    SharedScalarReferent,
    /// Bytes carried by a constant byte-array reference through generic calls.
    ConstBytes(Vec<u8>),
    /// Length metadata carried by a slice pointer or reference.
    SliceLen(Int<'z3>),
    /// A compile-time `offset_of!` field offset.
    FieldOffset,
    /// Original pointer relation for address checks; integer arithmetic grants no provenance.
    ExposedAddress {
        address: Int<'z3>,
        provenance: Provenance<'z3>,
    },
    /// Borrow of a field path rooted at a caller local.
    FieldBorrow { base: Local, fields: Vec<usize> },
    /// A known enum discriminant.
    KnownDiscriminant(Int<'z3>),
    /// Variant whose payload fields are being written before `SetDiscriminant`.
    PendingEnumVariant(Int<'z3>),
    /// A comparison result (`Eq`/`Ne`/`Le`/`Lt`/`Ge`/`Gt`): the operands and
    /// the direct boolean condition (`offset <= len`) carried alongside the
    /// ite-encoded term.
    Comparison {
        lhs: Option<PlaceKey>,
        rhs: Option<PlaceKey>,
        op: BinOp,
        cond: Bool<'z3>,
    },
    /// A non-comparison binary-op result (`Add`/`Sub`/…/`Div`/`Rem`): the
    /// operands and operator.
    BinaryOp {
        lhs: Option<PlaceKey>,
        rhs: Option<PlaceKey>,
        op: BinOp,
    },
}

impl<'z3> ValueSource<'z3> {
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
    pub(crate) fn field_offset_only(&self) -> ValueSource<'z3> {
        match self {
            ValueSource::FieldOffset => ValueSource::FieldOffset,
            _ => ValueSource::None,
        }
    }
}
