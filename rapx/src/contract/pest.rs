//! pest parser and semantic converter for the contract DSL.
//!
//! The grammar (`grammar.pest`) is the single source of truth for the
//! contract-DSL surface; `ContractParser` is derived from it, and the
//! conversion functions turn the resulting `Pairs<Rule>` into the contract AST
//! (`types.rs` / `compound.rs`).
//!
//! Places (fields, projections) are bridged through the `place.rs` / `resolve.rs`
//! helpers via a `syn` round-trip, since resolving a field name to a `Ty` still
//! needs the rustc type context.  The arithmetic / call / if / constant layers
//! are converted directly from the pest tree.

use pest::Parser;
use pest::iterators::Pair;
use pest_derive::Parser;
use rustc_hir::def_id::DefId;
use rustc_middle::ty::TyCtxt;

use super::compound::{CompoundArg, CompoundBody};
use super::{BinOp, ContractExpr, NumericPredicate, RelOp, UnaryOp};
use crate::util::name::{get_adt_self_ty, match_ty_with_ident};

/// Parser derived from `grammar.pest`.
#[derive(Parser)]
#[grammar = "contract/grammar.pest"]
pub(crate) struct ContractParser;

fn only_child(pair: Pair<Rule>) -> Pair<Rule> {
    pair.into_inner()
        .next()
        .expect("expected a single child pair")
}

fn relop_from_str(s: &str) -> Option<RelOp> {
    match s {
        "==" => Some(RelOp::Eq),
        "!=" => Some(RelOp::Ne),
        "<" => Some(RelOp::Lt),
        "<=" => Some(RelOp::Le),
        ">" => Some(RelOp::Gt),
        ">=" => Some(RelOp::Ge),
        _ => None,
    }
}

/// Parse a numeric expression (no comparison) into a `ContractExpr`.
pub(crate) fn parse_expr_pest<'tcx>(
    tcx: TyCtxt<'tcx>,
    def_id: DefId,
    text: &str,
) -> ContractExpr<'tcx> {
    let Ok(mut pairs) = ContractParser::parse(Rule::expr_input, text) else {
        rap_warn!(
            "contract expression not supported by grammar: {text} (in {})",
            tcx.def_path_str(def_id)
        );
        return ContractExpr::Unknown;
    };
    conv_expr(tcx, def_id, only_child(pairs.next().expect("expr input")))
}

/// Parse a predicate (comparison / `!x.is_empty()` / bare expr) into a
/// `NumericPredicate`.
pub(crate) fn parse_predicate_pest<'tcx>(
    tcx: TyCtxt<'tcx>,
    def_id: DefId,
    text: &str,
) -> Option<NumericPredicate<'tcx>> {
    let Ok(mut pairs) = ContractParser::parse(Rule::expr_input, text) else {
        rap_warn!(
            "contract predicate not supported by grammar: {text} (in {})",
            tcx.def_path_str(def_id)
        );
        return None;
    };
    conv_predicate(tcx, def_id, only_child(pairs.next().expect("expr input")))
}

fn conv_expr<'tcx>(tcx: TyCtxt<'tcx>, def_id: DefId, pair: Pair<Rule>) -> ContractExpr<'tcx> {
    match pair.as_rule() {
        Rule::expr => conv_expr(tcx, def_id, only_child(pair)),
        Rule::if_expr => conv_if(tcx, def_id, pair),
        Rule::cmp => {
            let mut inner = pair.into_inner();
            let lhs = conv_bit_or(tcx, def_id, inner.next().expect("cmp lhs"));
            if inner.next().is_some() {
                ContractExpr::Unknown
            } else {
                lhs
            }
        }
        Rule::bit_or | Rule::bit_xor | Rule::bit_and | Rule::additive | Rule::multiplicative => {
            conv_bit_or(tcx, def_id, pair)
        }
        Rule::unary => conv_unary(tcx, def_id, pair),
        Rule::primary => conv_primary(tcx, def_id, pair),
        Rule::call => conv_call(tcx, def_id, pair),
        Rule::place => conv_place_bridge(tcx, def_id, pair),
        Rule::const_path => conv_const_path(tcx, def_id, pair),
        Rule::int => ContractExpr::Const(pair.as_str().parse::<u128>().unwrap_or(0)),
        _ => ContractExpr::Unknown,
    }
}

fn conv_predicate<'tcx>(
    tcx: TyCtxt<'tcx>,
    def_id: DefId,
    pair: Pair<Rule>,
) -> Option<NumericPredicate<'tcx>> {
    match pair.as_rule() {
        Rule::expr | Rule::cond => conv_predicate(tcx, def_id, only_child(pair)),
        Rule::cmp => {
            let mut inner = pair.into_inner();
            let lhs = conv_bit_or(tcx, def_id, inner.next()?);
            match inner.next() {
                Some(relop_pair) => {
                    let op = relop_from_str(relop_pair.as_str())?;
                    let rhs = conv_bit_or(tcx, def_id, inner.next()?);
                    Some(NumericPredicate::new(lhs, op, rhs))
                }
                None => None,
            }
        }
        Rule::not_is_empty => {
            let mut inner = pair.into_inner();
            let base_text = inner.next()?.as_str().to_string();
            Some(NumericPredicate::new(
                super::resolve::parse_is_empty_call(tcx, def_id, &base_text, "pest"),
                RelOp::Eq,
                ContractExpr::Const(0),
            ))
        }
        _ => None,
    }
}

fn conv_if<'tcx>(tcx: TyCtxt<'tcx>, def_id: DefId, pair: Pair<Rule>) -> ContractExpr<'tcx> {
    let mut inner = pair.into_inner();
    let cond_pair = inner.next().expect("if cond");
    let then_pair = inner.next().expect("if then");
    let else_pair = inner.next().expect("if else");
    let Some(cond) = conv_predicate(tcx, def_id, cond_pair) else {
        return ContractExpr::Unknown;
    };
    let then_expr = conv_expr(tcx, def_id, then_pair);
    let else_expr = conv_expr(tcx, def_id, else_pair);
    ContractExpr::If {
        cond: Box::new(cond),
        then_expr: Box::new(then_expr),
        else_expr: Box::new(else_expr),
    }
}

fn op_from_str(op: &str) -> Option<BinOp> {
    match op {
        "+" => Some(BinOp::Add),
        "-" => Some(BinOp::Sub),
        "*" => Some(BinOp::Mul),
        "/" => Some(BinOp::Div),
        "%" => Some(BinOp::Rem),
        "&" => Some(BinOp::BitAnd),
        "|" => Some(BinOp::BitOr),
        "^" => Some(BinOp::BitXor),
        _ => None,
    }
}

fn conv_left_assoc<'tcx>(
    tcx: TyCtxt<'tcx>,
    def_id: DefId,
    pair: Pair<Rule>,
    operand: impl Fn(TyCtxt<'tcx>, DefId, Pair<Rule>) -> ContractExpr<'tcx>,
) -> ContractExpr<'tcx> {
    let mut inner = pair.into_inner();
    let mut acc = operand(tcx, def_id, inner.next().expect("first operand"));
    while let Some(op_pair) = inner.next() {
        let Some(op) = op_from_str(op_pair.as_str()) else {
            return ContractExpr::Unknown;
        };
        let rhs = operand(tcx, def_id, inner.next().expect("rhs operand"));
        acc = ContractExpr::Binary {
            op,
            lhs: Box::new(acc),
            rhs: Box::new(rhs),
        };
    }
    acc
}

fn conv_bit_or<'tcx>(tcx: TyCtxt<'tcx>, def_id: DefId, pair: Pair<Rule>) -> ContractExpr<'tcx> {
    match pair.as_rule() {
        Rule::bit_or => conv_left_assoc(tcx, def_id, pair, conv_bit_xor),
        _ => conv_bit_xor(tcx, def_id, pair),
    }
}

fn conv_bit_xor<'tcx>(tcx: TyCtxt<'tcx>, def_id: DefId, pair: Pair<Rule>) -> ContractExpr<'tcx> {
    match pair.as_rule() {
        Rule::bit_xor => conv_left_assoc(tcx, def_id, pair, conv_bit_and),
        _ => conv_bit_and(tcx, def_id, pair),
    }
}

fn conv_bit_and<'tcx>(tcx: TyCtxt<'tcx>, def_id: DefId, pair: Pair<Rule>) -> ContractExpr<'tcx> {
    match pair.as_rule() {
        Rule::bit_and => conv_left_assoc(tcx, def_id, pair, conv_additive),
        _ => conv_additive(tcx, def_id, pair),
    }
}

fn conv_additive<'tcx>(tcx: TyCtxt<'tcx>, def_id: DefId, pair: Pair<Rule>) -> ContractExpr<'tcx> {
    match pair.as_rule() {
        Rule::additive => conv_left_assoc(tcx, def_id, pair, conv_multiplicative),
        _ => conv_multiplicative(tcx, def_id, pair),
    }
}

fn conv_multiplicative<'tcx>(
    tcx: TyCtxt<'tcx>,
    def_id: DefId,
    pair: Pair<Rule>,
) -> ContractExpr<'tcx> {
    match pair.as_rule() {
        Rule::multiplicative => conv_left_assoc(tcx, def_id, pair, conv_unary),
        _ => conv_unary(tcx, def_id, pair),
    }
}

fn conv_unary<'tcx>(tcx: TyCtxt<'tcx>, def_id: DefId, pair: Pair<Rule>) -> ContractExpr<'tcx> {
    let mut inner = pair.into_inner();
    let first = inner.next().expect("unary operand");
    match first.as_rule() {
        Rule::unop => {
            let op = match first.as_str() {
                "!" => UnaryOp::Not,
                "-" => UnaryOp::Neg,
                _ => return ContractExpr::Unknown,
            };
            let operand = conv_unary(tcx, def_id, inner.next().expect("unary inner"));
            ContractExpr::Unary {
                op,
                expr: Box::new(operand),
            }
        }
        _ => conv_primary(tcx, def_id, first),
    }
}

fn conv_primary<'tcx>(tcx: TyCtxt<'tcx>, def_id: DefId, pair: Pair<Rule>) -> ContractExpr<'tcx> {
    let inner = only_child(pair);
    match inner.as_rule() {
        Rule::int => inner
            .as_str()
            .parse::<u128>()
            .map(ContractExpr::Const)
            .unwrap_or(ContractExpr::Unknown),
        Rule::call => conv_call(tcx, def_id, inner),
        Rule::size_of_call => conv_size_of_call(tcx, def_id, inner),
        Rule::const_path => conv_const_path(tcx, def_id, inner),
        Rule::place => conv_place_bridge(tcx, def_id, inner),
        Rule::expr => conv_expr(tcx, def_id, inner),
        _ => ContractExpr::Unknown,
    }
}

/// Convert `size_of::<T>()` / `align_of::<T>()` (optionally `std::mem::` /
/// `core::mem::` prefixed) into `SizeOf` / `AlignOf`.
fn conv_size_of_call<'tcx>(
    tcx: TyCtxt<'tcx>,
    def_id: DefId,
    pair: Pair<Rule>,
) -> ContractExpr<'tcx> {
    let text = pair.as_str();
    let (kind, rest) = if text.contains("align_of") {
        ("align_of", text.split("align_of").nth(1).unwrap_or(""))
    } else {
        ("size_of", text.split("size_of").nth(1).unwrap_or(""))
    };
    let ty_name = rest
        .find('<')
        .and_then(|lt| {
            rest[lt + 1..]
                .find('>')
                .map(|gt| rest[lt + 1..lt + 1 + gt].trim().to_string())
        })
        .unwrap_or_default();
    let Some(ty) = match_ty_with_ident(tcx, def_id, ty_name) else {
        return ContractExpr::Unknown;
    };
    match kind {
        "size_of" => ContractExpr::SizeOf(ty),
        _ => ContractExpr::AlignOf(ty),
    }
}

fn conv_call<'tcx>(tcx: TyCtxt<'tcx>, def_id: DefId, pair: Pair<Rule>) -> ContractExpr<'tcx> {
    let mut inner = pair.into_inner();
    let builtin = inner.next().expect("builtin").as_str().to_string();
    let args: Vec<Pair<Rule>> = match inner.next() {
        Some(arg_list) => arg_list.into_inner().collect(),
        None => Vec::new(),
    };
    match builtin.as_str() {
        "strong_ref_count" => {
            let [ptr, field] = args.as_slice() else {
                return ContractExpr::Unknown;
            };
            let field_path: Vec<_> = field
                .as_str()
                .split('.')
                .map(|part| part.trim().to_string())
                .collect();
            if field_path.iter().any(|part| {
                part.is_empty()
                    || !part
                        .chars()
                        .all(|ch| ch.is_ascii_alphanumeric() || ch == '_')
            }) {
                return ContractExpr::Unknown;
            }
            ContractExpr::StrongRefCount {
                ptr: Box::new(conv_arg_expr(tcx, def_id, ptr.clone())),
                field_path,
            }
        }
        "rc_owner_count" => {
            let [ptr, owner] = args.as_slice() else {
                return ContractExpr::Unknown;
            };
            let name = owner.as_str();
            let owner_ty = get_adt_self_ty(tcx, def_id)
                .filter(|ty| {
                    name == "Self"
                        || ty
                            .ty_adt_def()
                            .is_some_and(|adt| tcx.item_name(adt.did()).as_str() == name)
                })
                .or_else(|| match_ty_with_ident(tcx, def_id, name.to_string()));
            let Some(owner) = owner_ty.and_then(|ty| ty.ty_adt_def()) else {
                return ContractExpr::Unknown;
            };
            ContractExpr::RcOwnerCount {
                ptr: Box::new(conv_arg_expr(tcx, def_id, ptr.clone())),
                owner: owner.did(),
            }
        }
        "size_of" | "align_of" => {
            let ty_name = args
                .first()
                .map(|a| a.as_str().trim().to_string())
                .unwrap_or_default();
            let Some(ty) = match_ty_with_ident(tcx, def_id, ty_name) else {
                return ContractExpr::Unknown;
            };
            match builtin.as_str() {
                "size_of" => ContractExpr::SizeOf(ty),
                _ => ContractExpr::AlignOf(ty),
            }
        }
        "len" => {
            let [arg] = args.as_slice() else {
                return ContractExpr::Unknown;
            };
            let Ok(receiver) = syn::parse_str::<syn::Expr>(arg.as_str()) else {
                return ContractExpr::Unknown;
            };
            super::resolve::parse_len_call(tcx, def_id, &receiver, "pest")
        }
        "min" | "max" => {
            if args.len() != 2 {
                return ContractExpr::Unknown;
            }
            let a = conv_arg_expr(tcx, def_id, args[0].clone());
            let b = conv_arg_expr(tcx, def_id, args[1].clone());
            let op = if builtin == "min" {
                BinOp::Min
            } else {
                BinOp::Max
            };
            ContractExpr::Binary {
                op,
                lhs: Box::new(a),
                rhs: Box::new(b),
            }
        }
        _ => ContractExpr::Unknown,
    }
}

fn conv_arg_expr<'tcx>(tcx: TyCtxt<'tcx>, def_id: DefId, arg: Pair<Rule>) -> ContractExpr<'tcx> {
    let inner = only_child(arg);
    match inner.as_rule() {
        Rule::expr => conv_expr(tcx, def_id, inner),
        _ => ContractExpr::Unknown,
    }
}

fn conv_const_path<'tcx>(tcx: TyCtxt<'tcx>, def_id: DefId, pair: Pair<Rule>) -> ContractExpr<'tcx> {
    let text = pair.as_str();
    let Some((ty_name, which)) = text.rsplit_once("::") else {
        return ContractExpr::Unknown;
    };
    let ty_name = ty_name.trim();
    let which = which.trim();
    let Some(ty) = super::resolve::resolve_type_name(tcx, def_id, ty_name) else {
        return ContractExpr::Unknown;
    };
    // `T::BITS` is the bit width, i.e. `size_of::<T>() * 8`.
    if which == "BITS" {
        return ContractExpr::Binary {
            op: BinOp::Mul,
            lhs: Box::new(ContractExpr::SizeOf(ty)),
            rhs: Box::new(ContractExpr::Const(8)),
        };
    }
    let Some((min, max)) = super::resolve::int_type_min_max(tcx, ty) else {
        return ContractExpr::Unknown;
    };
    match which {
        "MAX" => ContractExpr::Const(max),
        "MIN" => {
            // Signed integers: `int_type_min_max` returns the negated magnitude
            // (`-(MIN) == 2^(bits-1)`) as a `u128` because it cannot represent
            // the negative `MIN`. Emit an explicit negation so `i32::MIN`
            // resolves to `-2147483648` rather than `+2147483648`.
            if let rustc_middle::ty::TyKind::Int(_) = ty.kind() {
                ContractExpr::Unary {
                    op: UnaryOp::Neg,
                    expr: Box::new(ContractExpr::Const(min)),
                }
            } else {
                ContractExpr::Const(min)
            }
        }
        _ => ContractExpr::Unknown,
    }
}

/// Bridge a place through the syn-based parser for field and method projections.
fn conv_place_bridge<'tcx>(
    tcx: TyCtxt<'tcx>,
    def_id: DefId,
    pair: Pair<Rule>,
) -> ContractExpr<'tcx> {
    let text = pair.as_str();
    let Ok(expr) = syn::parse_str::<syn::Expr>(text) else {
        rap_warn!(
            "contract place not parseable: {text} (in {})",
            tcx.def_path_str(def_id)
        );
        return ContractExpr::Unknown;
    };
    super::resolve::parse_contract_expr(tcx, def_id, &expr, "pest")
}

// ── Compound-body conversion (`pred!` / `def_body`) ─────────────────────────

/// Parse a compound-property body into a DNF tree.  `||` binds looser than `&&`.
pub(crate) fn parse_compound_body(body: &str, params: &[String]) -> Option<CompoundBody> {
    let mut pairs = ContractParser::parse(Rule::def_body, body).ok()?;
    let def_body = pairs.next()?;
    let or_expr = def_body.into_inner().next()?;
    Some(conv_compound_or(or_expr, params))
}

fn conv_compound_or(pair: Pair<Rule>, params: &[String]) -> CompoundBody {
    let parts: Vec<CompoundBody> = pair
        .into_inner()
        .map(|p| conv_compound_and(p, params))
        .collect();
    singleton_or_wrap(parts, CompoundBody::Or)
}

fn conv_compound_and(pair: Pair<Rule>, params: &[String]) -> CompoundBody {
    let parts: Vec<CompoundBody> = pair
        .into_inner()
        .map(|p| conv_compound_leaf(p, params))
        .collect();
    singleton_or_wrap(parts, CompoundBody::And)
}

/// Unwrap a single-element list, otherwise wrap it with `wrap`.
fn singleton_or_wrap(
    parts: Vec<CompoundBody>,
    wrap: fn(Vec<CompoundBody>) -> CompoundBody,
) -> CompoundBody {
    if parts.len() == 1 {
        parts.into_iter().next().unwrap()
    } else {
        wrap(parts)
    }
}

fn conv_compound_leaf(pair: Pair<Rule>, params: &[String]) -> CompoundBody {
    match pair.into_inner().next() {
        Some(inner) => match inner.as_rule() {
            Rule::tag_call => conv_compound_call(inner, params),
            Rule::or_expr => conv_compound_or(inner, params),
            _ => CompoundBody::Call {
                tag: String::new(),
                args: Vec::new(),
            },
        },
        None => CompoundBody::Call {
            tag: String::new(),
            args: Vec::new(),
        },
    }
}

fn conv_compound_call(pair: Pair<Rule>, params: &[String]) -> CompoundBody {
    let mut inner = pair.into_inner();
    let Some(tag) = inner.next() else {
        return CompoundBody::Call {
            tag: String::new(),
            args: Vec::new(),
        };
    };
    let tag = tag.as_str().to_string();
    let args = match inner.next() {
        Some(arg_list) => arg_list
            .into_inner()
            .map(|arg| {
                let text = arg.as_str().trim().to_string();
                match params.iter().position(|n| n == &text) {
                    Some(i) => CompoundArg::Param(i),
                    None => CompoundArg::Lit(text),
                }
            })
            .collect(),
        None => Vec::new(),
    };
    CompoundBody::Call { tag, args }
}

#[cfg(test)]
mod tests {
    use super::{ContractParser, Rule, only_child};
    use pest::Parser;

    #[test]
    fn length_spellings_are_supported() {
        assert!(ContractParser::parse(Rule::expr_input, "b.len()").is_ok());
        assert!(ContractParser::parse(Rule::expr_input, "self_.len()").is_ok());
        assert!(ContractParser::parse(Rule::expr_input, "self_.0").is_ok());
        assert!(ContractParser::parse(Rule::expr_input, "return.0").is_ok());
        assert!(ContractParser::parse(Rule::expr_input, "Arg_2.size").is_ok());
        assert!(ContractParser::parse(Rule::expr_input, "len(b)").is_ok());
        assert!(ContractParser::parse(Rule::expr_input, "len(b) + 1").is_ok());
    }

    #[test]
    fn spaced_is_empty_is_a_predicate() {
        let input = ContractParser::parse(Rule::expr_input, "! self . is_empty ()")
            .unwrap()
            .next()
            .unwrap();
        let expr = only_child(input);
        assert_eq!(only_child(expr).as_rule(), Rule::not_is_empty);
    }
}
