//! Expand compound tags and derive one-way consequences from bundled rules.
use crate::{
    ArgKind, ContractKind, PropertyKind,
    compound::{CompoundArg, CompoundBody, CompoundSpec, SUBSUMPTION, parse_compounds},
    ir::{AtomProperty, Property, PropertyArg},
    spec,
};
use std::{
    borrow::Cow,
    collections::{HashMap, HashSet},
    sync::OnceLock,
};
use syn::Expr;

/// A namespace with optional per-crate overrides. Registration parses the
/// entire source before updating the table. Cycle checks include builtins.
#[derive(Clone, Debug)]
pub struct Registry(HashMap<String, CompoundSpec>);
impl Registry {
    pub fn builtins() -> &'static Self {
        static TABLE: OnceLock<Registry> = OnceLock::new();
        TABLE.get_or_init(|| {
            let mut registry = Self(HashMap::new());
            registry.insert_all(spec::compound::definitions());
            registry
        })
    }
    pub fn register(&mut self, source: &str) -> syn::Result<usize> {
        let specs = parse_compounds(source)?;
        let count = specs.len();
        self.insert_all(specs);
        Ok(count)
    }
    fn insert_all(&mut self, specs: Vec<CompoundSpec>) {
        self.0
            .extend(specs.into_iter().map(|spec| (spec.name.clone(), spec)));
    }
    pub fn lookup(&self, name: &str) -> Option<&CompoundSpec> {
        self.0.get(name)
    }
    pub fn checked(&self, name: &str) -> Result<Option<&CompoundSpec>, String> {
        let Some(spec) = self.lookup(name) else {
            return Ok(None);
        };
        if let Some(path) = crate::compound::find_cycle_in(name, &self.0) {
            return Err(format!(
                "contract compound cycle detected: {}",
                path.join(" -> ")
            ));
        }
        Ok(Some(spec))
    }
}

/// Whether a compound parameter annotation matches a primitive argument role.
fn compound_param_ty_matches_arg_kind(def_ty: &str, kind: ArgKind) -> bool {
    matches!(
        (def_ty, kind),
        ("Ptr", ArgKind::Target)
            | ("Ty", ArgKind::Ty)
            | ("Expr", ArgKind::Expr)
            | ("Ident", ArgKind::Ident | ArgKind::Lifetime)
    )
}

struct Expansion<P> {
    properties: Vec<P>,
    meaning: Option<String>,
}

impl CompoundSpec {
    fn with_defaults<'a>(&self, args: &'a [Expr]) -> Cow<'a, [Expr]> {
        // An omitted '?' before the defaults leaves a positional gap.
        // Preserve the shorter overload instead of shifting a count into it.
        let start = self.params.len().saturating_sub(self.defaults.len());
        if args.len() < start || args.len() >= self.params.len() {
            return Cow::Borrowed(args);
        }
        let mut filled = args.to_vec();
        for value in &self.defaults[args.len() - start..] {
            filled.push(syn::parse_str(&value.to_string()).expect("u128 is an integer literal"));
        }
        Cow::Owned(filled)
    }

    // Reporting and binding must elide the same optional leaves and operands.
    fn resolve_args(
        &self,
        args: &[CompoundArg],
        exprs: &[Expr],
    ) -> Result<Option<Vec<Expr>>, String> {
        let mut resolved = Vec::with_capacity(args.len());
        for (idx, arg) in args.iter().enumerate() {
            match arg {
                CompoundArg::Param(i) => {
                    let Some(value) = exprs.get(*i) else {
                        if args[idx..]
                            .iter()
                            .any(|a| matches!(a, CompoundArg::Param(j) if *j >= self.params.len()))
                        {
                            return Err(format!(
                                "invalid parameter reference in compound `{}`",
                                self.name
                            ));
                        }
                        // Omit a leaf like Size(T, 0) when T is omitted.
                        // Truncate only a trailing sequence of omitted parameters.
                        if args[idx..]
                            .iter()
                            .any(|a| !matches!(a, CompoundArg::Param(j) if *j >= exprs.len()))
                        {
                            return Ok(None);
                        }
                        break;
                    };
                    resolved.push(value.clone());
                }
                CompoundArg::Lit(text) => {
                    let mut value = syn::parse_str(text)
                        .map_err(|err| format!("invalid compound argument {text}: {err}"))?;
                    safety_tags_syntax::substitute(&mut value, &self.params, exprs)
                        .map_err(|err| err.to_string())?;
                    resolved.push(value);
                }
            }
        }
        Ok(Some(resolved))
    }

    /// Bind each leaf and record the outer call and its one-level definition.
    /// Check the registry for cycles before resolving nested compounds.
    pub fn expand<T: Copy, D: Copy, R: Copy>(
        &self,
        args: &[Expr],
        bind: impl Fn(&str, &[Expr]) -> Vec<Property<T, D, R>>,
        warn: impl Fn(String),
        display: impl Fn(&str, &Expr) -> String,
    ) -> Result<Vec<Property<T, D, R>>, String> {
        self.check_arguments(args.len())?;
        let filled = self.with_defaults(args);
        let mut names: Vec<_> = self
            .param_tys
            .iter()
            .zip(args)
            .map(|(role, arg)| display(role, arg))
            .collect();
        // Defaults appear in the definition, not in the caller's argument list.
        names.extend(
            filled[args.len()..]
                .iter()
                .map(crate::compound::render_expr_src),
        );
        let mut result = self.expand_body(&self.body, &filled, &names, false, &bind, &warn)?;
        names.truncate(args.len());
        for prop in &mut result.properties {
            prop.set_origin(self.name.clone(), names.clone(), result.meaning.clone());
        }
        Ok(result.properties)
    }

    fn check_arguments(&self, arity: usize) -> Result<(), String> {
        // Public declarations may be built without the syntax parser.
        let count = self.params.len();
        if self.param_tys.len() != count
            || self.required > count
            || self.defaults.len() > count - self.required
        {
            return Err(format!(
                "inconsistent parameters for compound `{}`",
                self.name
            ));
        }
        if !(self.required..=count).contains(&arity) {
            let expected = if self.required == count {
                self.required.to_string()
            } else {
                format!("{}-{count}", self.required)
            };
            return Err(format!(
                "contract compound `{}` expects {expected} argument(s), got {}",
                self.name, arity
            ));
        }
        Ok(())
    }

    fn expand_body<T: Copy, D: Copy, R: Copy>(
        &self,
        body: &CompoundBody,
        exprs: &[Expr],
        names: &[String],
        in_and: bool,
        bind: &impl Fn(&str, &[Expr]) -> Vec<Property<T, D, R>>,
        warn: &impl Fn(String),
    ) -> Result<Expansion<Property<T, D, R>>, String> {
        let mut properties = Vec::new();
        let meaning = match body {
            CompoundBody::And(parts) | CompoundBody::Or(parts) => {
                let and = matches!(body, CompoundBody::And(_));
                let mut terms = Vec::new();
                for part in parts {
                    let child = self.expand_body(part, exprs, names, and, bind, warn)?;
                    if and {
                        properties.extend(child.properties);
                    } else if !child.properties.is_empty() {
                        properties.push(Property::conjunction(child.properties));
                    }
                    terms.extend(child.meaning);
                }
                // A group with only omitted leaves disappears from both outputs.
                if !and && !properties.is_empty() {
                    properties = vec![Property::new_or(properties)];
                }
                (!terms.is_empty()).then(|| {
                    let text = terms.join(if and { " && " } else { " || " });
                    if in_and && !and && terms.len() > 1 {
                        format!("({text})")
                    } else {
                        text
                    }
                })
            }
            CompoundBody::Call { tag, args } => {
                if let Some(spec) = spec::find_spec(tag)
                    && spec.kind != PropertyKind::Unknown
                    && spec.accepts_arity(args.len())
                {
                    let form = spec.select_form(args.len(), |pos, role| match args[pos] {
                        CompoundArg::Param(i) => self.param_tys.get(i).is_none_or(|ty| {
                            ty.is_empty() || compound_param_ty_matches_arg_kind(ty, role)
                        }),
                        CompoundArg::Lit(_) => true,
                    });
                    if matches!(form, Err(spec::FormError::NoMatch)) {
                        warn(format!(
                            "contract compound type mismatch: `{tag}` expects one of {:?}, compound parameters {:?} have types {:?}",
                            spec.forms, self.params, self.param_tys
                        ));
                    }
                }
                let Some(resolved) = self.resolve_args(args, exprs)? else {
                    return Ok(Expansion {
                        properties,
                        meaning: None,
                    });
                };
                properties = bind(tag, &resolved);
                if properties.is_empty() {
                    return Err(format!("compound `{}` could not bind `{tag}`", self.name));
                }
                let operands = args
                    .iter()
                    .zip(&resolved)
                    .map(|(arg, expr)| match arg {
                        CompoundArg::Param(i) => names[*i].clone(),
                        CompoundArg::Lit(_) => crate::compound::render_expr_src(expr),
                    })
                    .collect::<Vec<_>>();
                Some(format!("{tag}({})", operands.join(", ")))
            }
        };
        Ok(Expansion {
            properties,
            meaning,
        })
    }
}

/// Cached builtin subsumption map (see [`subsumption_closure`]).
fn builtin_subsumptions_map() -> &'static HashMap<String, CompoundSpec> {
    static BUILTIN: OnceLock<HashMap<String, CompoundSpec>> = OnceLock::new();
    BUILTIN.get_or_init(|| {
        parse_compounds(SUBSUMPTION)
            .expect("invalid bundled subsumption rules")
            .into_iter()
            .map(|c| (c.name.clone(), c))
            .collect()
    })
}

/// Apply the builtin subsumption rules to an asserted fact: a stronger
/// primitive also asserts its weaker consequences — a one-way weakening, unlike
/// the `≡` compound equivalences above.  The rules are declared declaratively
/// in `std-subsumption.rs` with the same `Name(params) { body }` syntax; the
/// head is an existing primitive tag and the body a pure conjunction of weaker
/// primitive calls whose parameters map positionally to the head's arguments
/// (e.g. `Init(p, T, n) ⇒ Typed(p, T)`).  Pointer-validity primitives
/// (`NonNull`/`Allocated`/`InBound`) are deliberately *not* implied: they are
/// orthogonal requirements stated explicitly by contracts.
///
/// Returns the *transitive closure* of the subsumption relation applied to
/// `atom`, deduplicated: each weaker consequence appears exactly once.
pub fn subsumption_closure<T: Copy, D: Copy, R: Copy>(
    atom: &AtomProperty<T, D, R>,
) -> Vec<AtomProperty<T, D, R>> {
    let Some(head_tag) = spec::tag_name_for_kind(atom.kind) else {
        return Vec::new();
    };

    // BFS over the subsumption graph, tracking `(tag, args)` pairs at the
    // declared level, where `args` stay positionally relative to the original
    // `atom` (substitution keeps them as `Param(i)`/`Lit`).  `CompoundArg` is
    // `Eq + Hash`, so the pair is a valid dedup key.
    let mut out: Vec<AtomProperty<T, D, R>> = Vec::new();
    let mut seen: HashSet<(String, Vec<CompoundArg>)> = HashSet::new();
    let mut queue: Vec<(String, Vec<CompoundArg>)> = Vec::new();
    if let Some(spec) = builtin_subsumptions_map().get(head_tag) {
        queue.extend(flatten_subsumption_body(&spec.body));
    }
    let mut cursor = 0;
    while cursor < queue.len() {
        let (tag, args) = queue[cursor].clone();
        cursor += 1;
        if !seen.insert((tag.clone(), args.clone())) {
            continue;
        }
        if let Some(kind) = spec::find_spec(&tag).map(|s| s.kind)
            && let Some(resolved) = resolve_subsumption_args(&args, atom)
        {
            out.push(AtomProperty {
                kind,
                args: resolved,
                contract_kind: ContractKind::Precond,
                origin: None,
            });
        }
        // Enqueue this tag's own consequences, substituting its params with the
        // actual `args` passed to it (kept relative to `atom`).
        if let Some(spec) = builtin_subsumptions_map().get(&tag) {
            for (child_tag, child_args) in flatten_subsumption_body(&spec.body) {
                let substituted: Vec<CompoundArg> = child_args
                    .into_iter()
                    .map(|a| match a {
                        CompoundArg::Param(j) => args
                            .get(j)
                            .cloned()
                            .unwrap_or(CompoundArg::Lit(String::new())),
                        lit @ CompoundArg::Lit(_) => lit,
                    })
                    .collect();
                queue.push((child_tag, substituted));
            }
        }
    }
    out
}

/// Resolve a subsumption body's `(tag, args)` — whose `args` are `Param(i)`
/// indices into `atom`'s own arguments — into concrete `PropertyArg`s.
fn resolve_subsumption_args<T: Copy, D: Copy, R: Copy>(
    args: &[CompoundArg],
    atom: &AtomProperty<T, D, R>,
) -> Option<Vec<PropertyArg<T, D, R>>> {
    let mut resolved: Vec<PropertyArg<T, D, R>> = Vec::with_capacity(args.len());
    for a in args {
        match a {
            CompoundArg::Param(i) => {
                let pa = atom.args.get(*i)?;
                resolved.push(pa.clone())
            }
            CompoundArg::Lit(s) => {
                panic!("unsupported literal in bundled subsumption rule: {s}");
            }
        }
    }
    Some(resolved)
}

/// Flatten a subsumption body (a pure conjunction of primitive calls) into a
/// list of `(tag, args)` pairs.
fn flatten_subsumption_body(body: &CompoundBody) -> Vec<(String, Vec<CompoundArg>)> {
    match body {
        CompoundBody::And(parts) => parts.iter().flat_map(flatten_subsumption_body).collect(),
        CompoundBody::Call { tag, args } => vec![(tag.clone(), args.clone())],
        CompoundBody::Or(_) => {
            panic!("bundled subsumption rules require conjunctions")
        }
    }
}
