//! Format properties after the host has resolved names for the operands.
use super::*;
impl<T, D> NumericPredicate<T, D> {
    pub fn display_with(&self, operand: impl Fn(&ContractExpr<T, D>) -> String) -> String {
        format!("{} {} {}", operand(&self.lhs), self.op, operand(&self.rhs))
    }
}

impl<T: Copy, D: Copy, R: Copy> Property<T, D, R> {
    pub fn format_call(&self, args: &[String]) -> String {
        let Some(kind) = self.kind() else {
            return if matches!(self, Property::And(_)) {
                "And"
            } else {
                "Or"
            }
            .into();
        };
        match (kind, args) {
            (PropertyKind::LoopEntryRangeEq, [dst, src, start, end]) => {
                format!("mem({dst}, {start}..{end}) == mem({src}, {start}..{end})@loop_entry")
            }
            (PropertyKind::NonOverlapPrefix, [array, prefix, other]) => {
                format!("NonOverlap({array}[..{prefix}], {array}[{other}])")
            }
            (PropertyKind::NonOverlapPrefix, [array, prefix]) => {
                format!("NonOverlap({array}[..{prefix}])")
            }
            (PropertyKind::IndicesInBound, [array, length, prefix]) => {
                format!("{kind:?}({array}[..{prefix}], {length})")
            }
            (_, []) => format!("{kind:?}"),
            _ => format!("{kind:?}({})", args.join(", ")),
        }
    }
}

impl<T: Copy, D: Copy, R: Copy> Property<T, D, R> {
    pub fn explain_atom(&self, args: Vec<String>) -> (String, String) {
        let kind = self.kind().expect("atom property");
        let call = match (kind, args.as_slice()) {
            (PropertyKind::SubsliceTransmute, [src, dst]) => {
                format!("{kind:?}([{src}], [{dst}])")
            }
            (PropertyKind::Alive, [ptr, lt]) => {
                format!("{kind:?}({ptr}, '{})", lt.trim_start_matches('\''))
            }
            (_, []) => format!("{kind:?}()"),
            _ => self.format_call(&args),
        };
        let meaning = match kind {
            PropertyKind::ValidCString => self
                .cstr_input(|_| Some(()))
                .map(|input| crate::spec::render_template(input.mode().meaning(), &args))
                .unwrap_or_else(|| "(unresolved contract)".to_string()),
            PropertyKind::InBound => match (
                self.args().first().and_then(PropertyArg::expr),
                args.as_slice(),
            ) {
                (Some(ContractExpr::IndexAccess { .. }), [s, i])
                    if matches!(self.args().first(), Some(PropertyArg::ForEach(_))) =>
                {
                    format!("for each index in {i}, the selected range is within {s}")
                }
                (Some(ContractExpr::IndexAccess { .. }), [s, i]) => format!("0 <= {i} < {s}.len()"),
                (Some(ContractExpr::Place(_)), _) => kind.render_meaning(&args),
                _ => call.clone(),
            },
            _ => kind.render_meaning(&args),
        };
        (call, meaning)
    }
}
impl<T: Copy, D: Copy, R: Copy> Property<T, D, R> {
    /// Render a numeric conjunction once, retaining each comparison for the explanation.
    pub fn report_args(
        &self,
        expr: impl Fn(&ContractExpr<T, D>) -> String,
        arg: impl Fn(&PropertyArg<T, D, R>) -> String,
    ) -> Vec<String> {
        if self.kind() == Some(PropertyKind::InBound)
            && let Some(ContractExpr::IndexAccess { slice, index }) =
                self.args().first().and_then(PropertyArg::expr)
        {
            let s = expr(slice);
            let s = s
                .strip_prefix("&mut ")
                .or_else(|| s.strip_prefix('&'))
                .unwrap_or(&s);
            return vec![s.to_owned(), expr(index)];
        }
        if let [PropertyArg::Predicates(preds)] = self.args() {
            return preds.iter().map(|pred| pred.display_with(&expr)).collect();
        }
        self.args().iter().map(arg).collect()
    }
}
