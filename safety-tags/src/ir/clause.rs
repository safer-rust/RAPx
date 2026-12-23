//! Conditional postconditions and substitutions shared by all declaration sites.
use super::*;
pub type DeclarationClause<T, D, R, S> =
    ContractClause<Property<T, D, R>, Declaration<Property<T, D, R>, S>>;
/// A bound group of properties from one attribute or JSON entry. Its site
/// carries the information needed to apply it (a premise or a loop location).
#[derive(Clone, Debug)]
pub struct ContractClause<P, Site> {
    pub site: Site,
    pub properties: Vec<P>,
}

#[derive(Clone, Debug)]
pub struct Declaration<P, S> {
    pub span: Option<S>,
    pub premise: Vec<P>,
}
impl<P, S> ContractClause<P, Declaration<P, S>> {
    pub fn has_entry_premise(&self) -> bool {
        !self.site.premise.is_empty()
    }
}
impl<T: Copy, D: Copy, R: Copy, Site: Clone> ContractClause<Property<T, D, R>, Site> {
    /// Substitute the selected array length without touching other const parameters.
    pub fn bind_length(&mut self, index: u32, length: usize) {
        self.rewrite_lengths(&mut |param| (param == index).then_some(length));
    }

    pub fn uses_length(&self, index: u32) -> bool {
        let mut used = false;
        self.clone().rewrite_lengths(&mut |param| {
            used |= index == param;
            None
        });
        used
    }

    fn rewrite_lengths(&mut self, resolve: &mut impl FnMut(u32) -> Option<usize>) {
        for property in &mut self.properties {
            visit::map_expressions(property, &mut |expr| {
                if let ContractExpr::ConstParam { index, .. } = expr
                    && let Some(length) = resolve(*index)
                {
                    *expr = ContractExpr::Const(length as u128);
                }
            });
        }
    }
}

/// Mark the promised properties as postconditions, and leave hazards, such as
/// the `Alias` in `Ptr2Ref`, out of conditional clauses. As for entry facts
/// (see [`Property::strip_hazards`]), such a hazard is checked where the
/// pointer is used: it is neither checked as a premise nor added as a fact. A
/// clause whose premise has nothing else left is dropped, so that it does not
/// become unconditional.
pub fn finish_ensures<T: Copy, D: Copy, R: Copy, S>(
    clauses: Vec<DeclarationClause<T, D, R, S>>,
) -> Vec<DeclarationClause<T, D, R, S>> {
    clauses
        .into_iter()
        .filter_map(|mut clause| {
            if clause
                .site
                .premise
                .iter()
                .chain(&clause.properties)
                .any(|p| p.contains_kind(PropertyKind::Unknown))
            {
                return None;
            }
            if clause.has_entry_premise() {
                clause.site.premise = clause
                    .site
                    .premise
                    .iter()
                    .filter_map(Property::strip_hazards)
                    .collect();
                if clause.site.premise.is_empty() {
                    return None;
                }
                clause.properties = clause
                    .properties
                    .iter()
                    .filter_map(Property::strip_hazards)
                    .collect();
            }
            for property in &mut clause.properties {
                property.set_contract_kind(ContractKind::Postcond);
            }
            (!clause.properties.is_empty()).then_some(clause)
        })
        .collect()
}

/// Lower a boolean exit implication to a disjunction after the host checks the return type.
pub fn guard_return<T: Copy, D: Copy, R: Copy>(
    expected: bool,
    properties: &mut Vec<Property<T, D, R>>,
) {
    let opposite = Property::from_numeric_predicates(vec![NumericPredicate::new(
        ContractExpr::Place(ContractPlace::local(0, vec![])),
        RelOp::Ne,
        ContractExpr::Const(expected.into()),
    )]);
    let conclusion = Property::conjunction(std::mem::take(properties));
    properties.push(Property::new_or(vec![opposite, conclusion]));
}
