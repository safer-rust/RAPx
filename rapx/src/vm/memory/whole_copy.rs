//! Copy whole elements through an unsigned MaybeUninit word view.
//! A scratch buffer carries evidence for the original element type,
//! never an assumption that arbitrary words form initialized elements.
use super::*;
use z3::DeclKind;

impl<'tcx> VmExecutor<'tcx> {
    pub(super) fn copy_whole_elements(
        &mut self,
        source: &VmValue<'tcx>,
        target: &VmValue<'tcx>,
        count: &Int,
    ) -> Option<()> {
        let view = mir_utils::pointee_ty(target.ty)?;
        let TyKind::Adt(def, args) = view.kind_ref() else {
            return None;
        };
        if !type_ids::is_maybe_uninit_type(def.did())
            || !matches!(args.type_at(0).kind_ref(), TyKind::Uint(_))
            || mir_utils::pointee_ty(source.ty) != Some(view)
        {
            return None;
        }
        let (src, dst) = (source.provenance.as_ref()?, target.provenance.as_ref()?);
        let id = if matches!(self.alloc(dst.alloc_id).kind, AllocKind::Slice { .. }) {
            dst.alloc_id
        } else {
            src.alloc_id
        };
        let alloc = self.alloc(id);
        let AllocKind::Slice { len } = &alloc.kind else {
            return None;
        };
        let element = alloc.element_ty.as_ty()?;
        let content = self.content(id);
        if self.path_state.memory_events.is_some()
            || element == view
            || alloc.parent.is_some()
            || target.facts.read_only
            || source.facts.dangling
            || target.facts.dangling
            || self.allocation_is_dead(id)
            || !content.facts.init
            || content.facts.inner_uninit
            || content.facts.may_be_uninit()
            || !content.dropped_values.is_empty()
            || content.facts.moved_out_owner.is_some()
        {
            return None;
        }
        let scratch = if src.alloc_id != id {
            Some(src)
        } else if dst.alloc_id != id {
            Some(dst)
        } else {
            None
        };
        if let Some(ptr) = scratch {
            let buf = self.alloc(ptr.alloc_id);
            if !matches!(buf.kind, AllocKind::Object)
                || buf.parent.is_some()
                || self.allocation_is_dead(ptr.alloc_id)
                || ptr.offset.simplify().as_u64() != Some(0)
                || !matches!(buf.element_ty.as_ty()?.kind_ref(), TyKind::Adt(def,_) if type_ids::is_maybe_uninit_type(def.did()))
            {
                return None;
            }
        }
        let alignment = self.int(self.known_align_of_ty(view)?);
        let word = self.int(self.known_size_of_ty(view).filter(|n| *n > 0)?);
        let size = self
            .cached_size(element)
            .cloned()
            .or_else(|| self.known_size_of_ty(element).map(|n| self.int(n)))?;
        if !self.path_implies(
            &(size.gt(0)
                & size.modulo(&word).eq(0)
                & alloc.align.ge(&alignment)
                & (len * &size).le(self.isize_max())),
        ) {
            return None;
        }
        let factor = size.div(&word).simplify();
        let n = quotient(count, &factor)?;
        let offset = |bytes: &Int| {
            // Rewrite a signed pointer offset only if the unsigned value
            // fits isize. The whole slice fits in isize bytes.
            let mut replacements = Vec::new();
            let mut stack = vec![bytes.clone()];
            let mut seen = crate::compat::FxHashSet::default();
            while let Some(term) = stack.pop() {
                if !seen.insert(term.clone()) {
                    continue;
                }
                if term.decl().kind() == DeclKind::Mod {
                    let raw = term.nth_child(0)?.as_int()?;
                    if let Some(units) = quotient(&raw, &factor)
                        && self.path_implies(&(units.ge(0) & units.le(len)))
                    {
                        replacements.push((
                            self.integer_layout(self.tcx.types.isize)?
                                .wrap(&raw)
                                .simplify(),
                            raw,
                        ));
                    }
                }
                for i in 0..term.num_children() {
                    if let Some(child) = term.nth_child(i)?.as_int() {
                        stack.push(child);
                    }
                }
            }
            // Use a fresh symbol so replacing size by factor * word
            // cannot change the division inside the factor itself.
            let units = Int::fresh_const("words_per_element");
            let normalized = bytes
                .simplify()
                .substitute(&replacements.iter().map(|(a, b)| (a, b)).collect::<Vec<_>>())
                .substitute(&[(&factor, &units), (&size, &(&units * &word))]);
            let words = quotient(&normalized, &word)?;
            let index = quotient(&words, &units)?;
            Some(index.substitute(&[(&units, &factor)]).simplify())
        };
        let a = offset(&src.offset)?;
        let b = offset(&dst.offset)?;
        if !self
            .path_implies(&(n.ge(0) & a.ge(0) & b.ge(0) & (&a + &n).le(len) & (&b + &n).le(len)))
        {
            return None;
        }
        if let Some(ptr) = scratch {
            let buf = self.alloc(ptr.alloc_id);
            if !self.path_implies(&((count * &word).le(&buf.size) & buf.align.ge(&alignment))) {
                return None;
            }
            if src.alloc_id != id {
                let (ty, available) = self.content(ptr.alloc_id).copied_prefix.as_ref()?;
                if *ty != element || !self.path_implies(&n.le(available)) {
                    return None;
                }
            }
        }
        self.track_copy(source, target);
        self.record_element_copy((src.alloc_id, &a), (dst.alloc_id, &b), element, &n);
        self.forget_memory_values(dst.alloc_id);
        if dst.alloc_id != id {
            self.content_mut(dst.alloc_id).copied_prefix = Some((element, n));
        }
        Some(())
    }
}

/// A successful division is exact over mathematical integers. Do not
/// approximate an unrecognized expression using truncating division.
pub(super) fn quotient(value: &Int, divisor: &Int) -> Option<Int> {
    quotient_inner(value, divisor, crate::limit::EXACT_QUOTIENT_DEPTH)
}

fn quotient_inner(value: &Int, divisor: &Int, depth: usize) -> Option<Int> {
    if value == divisor {
        return Some(Int::from_i64(1));
    }
    if divisor.as_u64() == Some(1) {
        return Some(value.clone());
    }
    if value.as_u64() == Some(0) {
        return Some(value.clone());
    }
    if let Some(n) = value.as_i64()
        && let Some(d) = divisor.as_i64()
        && d > 0
        && n % d == 0
    {
        return Some(Int::from_i64(n / d));
    }
    if depth == 0 {
        return None;
    }
    let mut terms = (0..value.num_children())
        .map(|i| value.nth_child(i)?.as_int())
        .collect::<Option<Vec<_>>>()?;
    let div = |x: &Int| quotient_inner(x, divisor, depth - 1);
    match value.decl().kind() {
        DeclKind::Add => Some(Int::add(
            &terms.iter().map(div).collect::<Option<Vec<_>>>()?,
        )),
        DeclKind::Sub => Some(Int::sub(
            &terms.iter().map(div).collect::<Option<Vec<_>>>()?,
        )),
        DeclKind::Uminus => Some(-div(terms.first()?)?),
        DeclKind::Mul => {
            for term in &mut terms {
                if let Some(q) = div(term) {
                    *term = q;
                    return Some(Int::mul(&terms));
                }
            }
            None
        }
        _ => None,
    }
}
