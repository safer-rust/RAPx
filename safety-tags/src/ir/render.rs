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

    fn atom_call(&self, args: &[String], ordinary: impl FnOnce() -> String) -> String {
        let kind = self.kind().expect("atom property");
        match (kind, args) {
            (PropertyKind::SubsliceTransmute, [src, dst]) => format!("{kind:?}([{src}], [{dst}])"),
            (PropertyKind::Alive, [ptr, lt]) => {
                format!("{kind:?}({ptr}, '{})", lt.trim_start_matches('\''))
            }
            (_, []) => format!("{kind:?}()"),
            _ => ordinary(),
        }
    }

    pub fn explain_atom(&self, args: Vec<String>) -> (String, String) {
        let kind = self.kind().expect("atom property");
        let call = self.atom_call(&args, || self.format_call(&args));
        let args = args.as_slice();
        let meaning = match kind {
            PropertyKind::LoopEntryRangeEq => call.clone(),
            PropertyKind::ValidCString => self
                .cstr_input(|_| Some(()))
                .map(|input| crate::spec::render_template(input.mode().meaning(), args))
                .unwrap_or_else(|| "(unresolved contract)".to_string()),
            PropertyKind::InBound => {
                match (self.args().first().and_then(PropertyArg::expr), args) {
                    (Some(ContractExpr::IndexAccess { .. }), [s, i])
                        if matches!(self.args().first(), Some(PropertyArg::ForEach(_))) =>
                    {
                        format!("forall index in {i}: index_in_bounds(index, {s}.len())")
                    }
                    (Some(ContractExpr::IndexAccess { .. }), [s, i]) => {
                        format!("index_in_bounds({i}, {s}.len())")
                    }
                    (Some(ContractExpr::Place(_)), _) => kind.render_meaning(args),
                    _ => call.clone(),
                }
            }
            _ => kind.render_meaning(args),
        };
        (call, meaning)
    }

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

/// Host names used by contract reports. The projection index identifies the
/// containing field even when a place crosses several nested types.
pub trait Names<D> {
    fn local(&self, local: usize) -> Option<String>;
    fn field(&self, place: &ContractPlace, step: usize, index: usize) -> String;
    fn definition(&self, id: &D) -> String;
}

impl ContractPlace {
    pub fn render<D>(&self, names: &impl Names<D>) -> String {
        let base = match self.base {
            PlaceBase::Return | PlaceBase::Local(0) => "return".to_string(),
            PlaceBase::Arg(idx) => names
                .local(idx + 1)
                .filter(|s| !s.is_empty())
                .unwrap_or_else(|| format!("arg{}", idx)),
            PlaceBase::Local(n) => names.local(n).unwrap_or_else(|| format!("arg{n}")),
        };
        let base = base.strip_prefix("&mut ").unwrap_or(&base);
        let mut result = base.strip_prefix('&').unwrap_or(base).to_owned();
        for (step, projection) in self.projections.iter().enumerate() {
            match projection {
                ContractProjection::Deref => result = format!("mem({result})"),
                ContractProjection::Field { index } => {
                    let field_name = names.field(self, step, *index);
                    if result.is_empty() {
                        result = field_name;
                    } else {
                        result.push_str(&format!(".{}", field_name));
                    }
                }
                ContractProjection::Downcast { variant_name, .. } => {
                    if variant_name == "Some" {
                        result = format!("unwrap_if_some({result})");
                    } else {
                        result.push_str(&format!(".{variant_name}"));
                    }
                }
                ContractProjection::ForEach => {
                    result = format!("iter({result})");
                }
            }
        }
        result
    }
}

use std::fmt::Display;

impl<T: Display, D> ContractExpr<T, D> {
    pub fn render(&self, names: &impl Names<D>) -> String {
        use ContractExpr::*;
        let show = |value: &Self| value.render(names);
        let operand = |value: &Self| match value {
            Binary {
                op: BinOp::Min | BinOp::Max,
                ..
            } => show(value),
            Binary { .. } | If { .. } => format!("({})", show(value)),
            _ => show(value),
        };
        match self {
            Const(n) => n.to_string(),
            ConstParam { name, .. } => name.clone(),
            Place(p) => p.render(names),
            SizeOf(ty) => format!("size_of({ty})"),
            AlignOf(ty) => format!("align_of({ty})"),
            Len(e, _) => format!("{}.len()", operand(e)),
            IsEmpty(e, _) => format!("{}.is_empty()", operand(e)),
            IndexAccess { slice, index } => format!("{}[{}]", operand(slice), show(index)),
            Binary { op, lhs, rhs } => {
                let left = operand(lhs);
                let right = operand(rhs);
                let op_str = match op {
                    BinOp::Min => return format!("min({left}, {right})"),
                    BinOp::Max => return format!("max({left}, {right})"),
                    BinOp::Add => "+",
                    BinOp::Sub => "-",
                    BinOp::Mul => "*",
                    BinOp::Div => "/",
                    BinOp::Rem => "%",
                    BinOp::BitAnd => "&",
                    BinOp::BitOr => "|",
                    BinOp::BitXor => "^",
                };

                format!("{left} {op_str} {right}")
            }
            Unary { op, expr } => {
                let symbol = match op {
                    UnaryOp::Not => "!",
                    UnaryOp::Neg => "-",
                };
                format!("{symbol}{}", operand(expr))
            }
            If {
                cond,
                then_expr,
                else_expr,
            } => format!(
                "if {} {{ {} }} else {{ {} }}",
                cond.display_with(show),
                show(then_expr),
                show(else_expr)
            ),
            Memory { op, ptr } => {
                use crate::expression::MemoryOp::*;
                let p = show(ptr);
                match op {
                    Addr => format!("addr({p})"),
                    Alive => format!("alive(allocation({p}))"),
                    Base => format!("base(allocation({p}))"),
                    Size => format!("size(allocation({p}))"),
                    End => format!("end(allocation({p}))"),
                }
            }
            StrongRefCount { ptr, field_path } => {
                format!("strong_ref_count({}, {})", show(ptr), field_path.join("."))
            }
            RcOwnerCount { ptr, owner } => {
                format!("rc_owner_count({}, {})", show(ptr), names.definition(owner))
            }
            MethodCall {
                receiver,
                method,
                args,
            } => format!(
                "{}.{}({})",
                operand(receiver),
                names.definition(method),
                args.iter().map(show).collect::<Vec<_>>().join(", ")
            ),
            Unknown => "Unknown".into(),
        }
    }
}

impl<T: Display, D, R: Display> PropertyArg<T, D, R> {
    pub fn render(&self, names: &impl Names<D>) -> String {
        match self {
            Self::Ty(t) => t.to_string(),
            Self::Expr(e) => e.render(names),
            Self::ForEach(e) => format!("iter({})", e.render(names)),
            Self::Predicates(preds) => preds
                .iter()
                .map(|p| p.display_with(|e| e.render(names)))
                .collect::<Vec<_>>()
                .join(" && "),
            Self::Ident(s) => s.clone(),
            Self::Bool(name, value) => format!("{name} = {value}"),
            Self::Region(r) => r.to_string(),
        }
    }
}

impl<T: Copy + Display, D: Copy, R: Copy + Display> Property<T, D, R> {
    fn rendered_args(&self, names: &impl Names<D>) -> Vec<String> {
        self.report_args(|e| e.render(names), |a| a.render(names))
    }
    pub fn display_for_report(&self, names: &impl Names<D>) -> String {
        if let Some(origin) = self.origin() {
            return format!("{}({})", origin.name, origin.args.join(", "));
        }
        self.format_call(&self.rendered_args(names))
    }
    /// Keep contract roles on the call. Show only one level of boolean structure.
    pub fn expanded(&self, names: &impl Names<D>) -> (String, String) {
        self.report(names, false)
    }

    fn report(&self, names: &impl Names<D>, nested: bool) -> (String, String) {
        let prefix = match self.contract_kind() {
            ContractKind::Precond => "",
            ContractKind::Hazard => "[hazard] ",
            ContractKind::Option_ => "[option] ",
            ContractKind::Postcond => "[postcond] ",
        };
        if let Some(origin) = self.origin() {
            let call = self.display_for_report(names);
            let meaning = if nested {
                call.clone()
            } else {
                origin.meaning.clone().unwrap_or_default()
            };
            return (format!("{prefix}{call}"), meaning);
        }
        let (tag, op, parts) = match self {
            Self::Atom(_) => {
                let (call, meaning) = if nested {
                    let args = self.rendered_args(names);
                    let term = self.format_call(&args);
                    (self.atom_call(&args, || term.clone()), term)
                } else {
                    self.expanded_atom(names)
                };
                return (format!("{prefix}{call}"), meaning);
            }
            Self::And(a) => ("And", " && ", &a.conjuncts),
            Self::Or(o) => ("Or", " || ", &o.disjuncts),
        };
        let (calls, terms): (Vec<_>, Vec<_>) =
            parts.iter().map(|child| child.report(names, true)).unzip();
        let body = terms.join(op);
        (
            format!("{tag}({})", calls.join(", ")),
            if nested { format!("({body})") } else { body },
        )
    }

    pub fn expanded_atom(&self, names: &impl Names<D>) -> (String, String) {
        self.explain_atom(self.rendered_args(names))
    }
}

/// Use the source terms for loop reports so the iterator and its projections
/// keep their source names. Inline comparisons and snapshots already show the
/// formula. Empty exit annotations have no predicate to expand.
pub fn loop_explanation(source: &str) -> Option<String> {
    use crate::{
        compound::render_expr_src,
        loops::{LoopTerm, read_clause},
        syntax::{predicate_parts, unparen},
    };
    let (_, terms) = read_clause(source)?;
    let mut formulas = Vec::new();
    for term in terms.ok()? {
        let LoopTerm::Predicate(expr) = term else {
            continue;
        };
        if !matches!(unparen(&expr), syn::Expr::Call(_)) {
            continue;
        }
        let (tag, args) = predicate_parts(unparen(&expr)).ok()?;
        let spec = crate::spec::find_spec(&tag)?;
        let args = args.iter().map(render_expr_src).collect::<Vec<_>>();
        formulas.push(spec.kind.render_meaning(&args));
    }
    (!formulas.is_empty()).then(|| formulas.join("\n"))
}
