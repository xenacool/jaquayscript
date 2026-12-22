use jaquay_lang::{BinaryOp, QuantKind, UnaryOp};

use crate::{CompiledProgram, IrExpr, IrParam, IrRequiresClause, IrType, Value};

struct Render<'a> {
    prog: &'a CompiledProgram,
    local_names: &'a [String],
    local_tys: Option<&'a [IrType]>,
    quant: Vec<(String, u16)>,
}

impl Render<'_> {
    fn ty_of(&self, e: &IrExpr) -> Option<IrType> {
        match e {
            IrExpr::Var(id) | IrExpr::PrimedVar(id) | IrExpr::OldVar(id) => {
                self.prog.vars.get(*id as usize).map(|v| v.ty.clone())
            }
            IrExpr::Local(i) => self
                .local_tys
                .and_then(|tys| tys.get(*i as usize).cloned()),
            IrExpr::QuantVar(name) => self
                .quant
                .iter()
                .rev()
                .find(|(n, _)| n == name)
                .map(|(_, eid)| IrType::Enum(*eid)),
            IrExpr::Index { value_ty, .. } => Some(value_ty.clone()),
            IrExpr::MapUpdate { map, .. } => self.ty_of(map),
            _ => None,
        }
    }

    fn region(&self, r: u16) -> String {
        self.prog
            .regions
            .get(r as usize)
            .cloned()
            .unwrap_or_else(|| format!("region#{r}"))
    }

    fn node(&self, n: u16) -> String {
        self.prog
            .nodes
            .get(n as usize)
            .map(|x| x.title.clone())
            .unwrap_or_else(|| format!("node#{n}"))
    }

    fn var(&self, id: u16) -> String {
        self.prog
            .vars
            .get(id as usize)
            .map(|v| v.name.clone())
            .unwrap_or_else(|| format!("var#{id}"))
    }

    fn konst(&self, v: &Value, hint: Option<&IrType>) -> String {
        let prog = self.prog;
        match (v, hint) {
            (Value::Bool(b), _) => b.to_string(),
            (Value::Int(n), _) => n.to_string(),
            (Value::Region(r), _) => self.region(*r),
            (Value::Enum(x), Some(IrType::Enum(eid)) | Some(IrType::Set(eid))) => prog
                .enums
                .get(*eid as usize)
                .and_then(|en| en.variants.get(*x as usize))
                .cloned()
                .unwrap_or_else(|| format!("variant#{x}")),
            (Value::Set(mask), Some(IrType::RegionSet)) => {
                let names: Vec<&str> = prog
                    .regions
                    .iter()
                    .enumerate()
                    .filter(|(i, _)| mask.contains(*i as u32))
                    .map(|(_, n)| n.as_str())
                    .collect();
                format!("{{{}}}", names.join(", "))
            }
            (Value::Set(mask), Some(IrType::Set(eid))) => {
                let names: Vec<&str> = prog.enums[*eid as usize]
                    .variants
                    .iter()
                    .enumerate()
                    .filter(|(i, _)| mask.contains(*i as u32))
                    .map(|(_, n)| n.as_str())
                    .collect();
                format!("{{{}}}", names.join(", "))
            }
            (Value::Map(_), Some(ty @ IrType::Map { .. })) => prog.format_value(ty, *v),
            (other, _) => prog.format_untyped_value(*other),
        }
    }

    fn child(&mut self, e: &IrExpr, hint: Option<&IrType>) -> String {
        let s = self.expr(e, hint);
        if matches!(e, IrExpr::Binary(..)) {
            format!("({s})")
        } else {
            s
        }
    }

    fn expr(&mut self, e: &IrExpr, hint: Option<&IrType>) -> String {
        match e {
            IrExpr::Const(v) => self.konst(v, hint),
            IrExpr::Var(id) => self.var(*id),
            IrExpr::PrimedVar(id) => format!("{}'", self.var(*id)),
            IrExpr::OldVar(id) => format!("old({})", self.var(*id)),
            IrExpr::QuantVar(name) => name.clone(),
            IrExpr::Local(i) => self
                .local_names
                .get(*i as usize)
                .cloned()
                .unwrap_or_else(|| format!("local#{i}")),
            IrExpr::Unary(op, inner) => {
                let s = self.child(inner, hint);
                match op {
                    UnaryOp::Not => format!("!{s}"),
                    UnaryOp::Neg => format!("-{s}"),
                    UnaryOp::Abs => format!("abs({s})"),
                }
            }
            IrExpr::Binary(op, l, r) => {
                let lt = self.ty_of(l);
                let rt = self.ty_of(r);
                let sym = binop_symbol(*op);
                let assoc = matches!(op, BinaryOp::And | BinaryOp::Or);
                let ls = match &**l {
                    IrExpr::Binary(lop, ..) if assoc && lop == op => {
                        self.expr(l, rt.as_ref().or(hint))
                    }
                    _ => self.child(l, rt.as_ref().or(hint)),
                };
                let rs = self.child(r, lt.as_ref().or(hint));
                format!("{ls} {sym} {rs}")
            }
            IrExpr::At(r) => format!("at({})", self.region(*r)),
            IrExpr::Adjacent(a, b) => format!("adjacent({}, {})", self.region(*a), self.region(*b)),
            IrExpr::Reachable(a, b) => {
                format!("reachable({}, {})", self.region(*a), self.region(*b))
            }
            IrExpr::CanReach(r) => format!("can_reach({})", self.region(*r)),
            IrExpr::Visited(n) => format!("visited({})", self.node(*n)),
            IrExpr::VisitCount(n) => format!("visit_count({})", self.node(*n)),
            IrExpr::AtNode(n) => format!("at_node({})", self.node(*n)),
            IrExpr::InDialogue => "in_dialogue".to_string(),
            IrExpr::Enabled(a) => format!(
                "enabled({})",
                self.prog
                    .actions
                    .get(*a as usize)
                    .map(|x| x.name.clone())
                    .unwrap_or_else(|| format!("action#{a}"))
            ),
            IrExpr::Min(a, b) => format!("min({}, {})", self.expr(a, None), self.expr(b, None)),
            IrExpr::Max(a, b) => format!("max({}, {})", self.expr(a, None), self.expr(b, None)),
            IrExpr::Clamp(x, lo, hi) => format!(
                "clamp({}, {}, {})",
                self.expr(x, None),
                self.expr(lo, None),
                self.expr(hi, None)
            ),
            IrExpr::Card(s) => format!("card({})", self.expr(s, None)),
            IrExpr::IsEmpty(s) => format!("is_empty({})", self.expr(s, None)),
            IrExpr::Quantifier {
                kind,
                var,
                enum_id,
                body,
            } => {
                self.quant.push((var.clone(), *enum_id));
                let b = self.expr(body, None);
                self.quant.pop();
                let kw = match kind {
                    QuantKind::Forall => "forall",
                    QuantKind::Exists => "exists",
                    QuantKind::Count => "count",
                };
                let dom = self
                    .prog
                    .enums
                    .get(*enum_id as usize)
                    .map(|x| x.name.clone())
                    .unwrap_or_default();
                format!("({kw} {var} in {dom} :: {b})")
            }
            IrExpr::SetFilter {
                var,
                enum_id,
                set,
                pred,
            } => {
                let s = self.expr(set, None);
                self.quant.push((var.clone(), *enum_id));
                let p = self.expr(pred, None);
                self.quant.pop();
                format!("filter({s}, {var} => {p})")
            }
            IrExpr::Sum {
                var,
                enum_id,
                set,
                body,
            } => {
                let dom = match set {
                    Some(s) => self.expr(s, None),
                    None => self
                        .prog
                        .enums
                        .get(*enum_id as usize)
                        .map(|x| x.name.clone())
                        .unwrap_or_default(),
                };
                self.quant.push((var.clone(), *enum_id));
                let b = self.expr(body, None);
                self.quant.pop();
                format!("sum({dom}, {var} => {b})")
            }
            IrExpr::If {
                cond,
                then_br,
                else_br,
            } => format!(
                "(if {} then {} else {})",
                self.expr(cond, None),
                self.expr(then_br, hint),
                self.expr(else_br, hint)
            ),
            IrExpr::SetOf(elems) => {
                let elem_hint = match hint {
                    Some(IrType::Set(eid)) => Some(IrType::Enum(*eid)),
                    _ => None,
                };
                let parts: Vec<String> = elems
                    .iter()
                    .map(|e| self.expr(e, elem_hint.as_ref()))
                    .collect();
                format!("{{{}}}", parts.join(", "))
            }
            IrExpr::MapLit { value_ty, entries } => {
                let keys = match hint {
                    Some(IrType::Map { key, .. }) => self
                        .prog
                        .enums
                        .get(*key as usize)
                        .map(|e| e.variants.clone()),
                    _ => None,
                };
                let parts: Vec<String> = entries
                    .iter()
                    .enumerate()
                    .map(|(k, v)| {
                        let vs = self.expr(v, Some(value_ty));
                        match keys.as_ref().and_then(|ks| ks.get(k)) {
                            Some(name) => format!("{name}: {vs}"),
                            None => vs,
                        }
                    })
                    .collect();
                format!("{{{}}}", parts.join(", "))
            }
            IrExpr::Index { map, key, .. } => {
                let key_hint = match self.ty_of(map) {
                    Some(IrType::Map { key, .. }) => Some(IrType::Enum(key)),
                    _ => None,
                };
                format!(
                    "{}[{}]",
                    self.child(map, None),
                    self.expr(key, key_hint.as_ref())
                )
            }
            IrExpr::MapUpdate {
                value_ty,
                map,
                key,
                value,
            } => {
                let key_hint = match self.ty_of(map) {
                    Some(IrType::Map { key, .. }) => Some(IrType::Enum(key)),
                    _ => None,
                };
                format!(
                    "({} with [{} := {}])",
                    self.child(map, hint),
                    self.expr(key, key_hint.as_ref()),
                    self.expr(value, Some(value_ty))
                )
            }
            IrExpr::Match {
                scrutinee,
                arms,
                default,
            } => {
                let st = self.ty_of(scrutinee);
                let mut parts: Vec<String> = arms
                    .iter()
                    .map(|(v, body)| {
                        format!("{} => {}", self.konst(v, st.as_ref()), self.expr(body, hint))
                    })
                    .collect();
                if let Some(d) = default {
                    parts.push(format!("_ => {}", self.expr(d, hint)));
                }
                format!(
                    "(match {} {{ {} }})",
                    self.expr(scrutinee, None),
                    parts.join(", ")
                )
            }
            IrExpr::ListLit { elem_ty, elems, .. } => {
                let parts: Vec<String> = elems
                    .iter()
                    .map(|el| self.expr(el, Some(elem_ty)))
                    .collect();
                format!("[{}]", parts.join(", "))
            }
            IrExpr::ListLen(l) => format!("len({})", self.expr(l, None)),
            IrExpr::ListHead { list, .. } => format!("head({})", self.expr(list, None)),
            IrExpr::ListLast { list, .. } => format!("last({})", self.expr(list, None)),
            IrExpr::ListTail(l) => format!("tail({})", self.expr(l, None)),
            IrExpr::ListPop(l) => format!("pop({})", self.expr(l, None)),
            IrExpr::ListNth { list, index, .. } => {
                format!("nth({}, {})", self.expr(list, None), self.expr(index, None))
            }
            IrExpr::ListAppend {
                elem_ty,
                list,
                elem,
                ..
            } => format!(
                "append({}, {})",
                self.expr(list, None),
                self.expr(elem, Some(elem_ty))
            ),
            IrExpr::ListSlice { list, lo, hi } => format!(
                "slice({}, {}, {})",
                self.expr(list, None),
                self.expr(lo, None),
                self.expr(hi, None)
            ),
            IrExpr::ListContains {
                elem_ty,
                list,
                elem,
            } => format!(
                "contains({}, {})",
                self.expr(list, None),
                self.expr(elem, Some(elem_ty))
            ),
        }
    }
}

fn binop_symbol(op: BinaryOp) -> &'static str {
    match op {
        BinaryOp::And => "&&",
        BinaryOp::Or => "||",
        BinaryOp::Xor => "^",
        BinaryOp::Implies => "=>",
        BinaryOp::Iff => "<=>",
        BinaryOp::Eq => "==",
        BinaryOp::Ne => "!=",
        BinaryOp::Lt => "<",
        BinaryOp::Le => "<=",
        BinaryOp::Gt => ">",
        BinaryOp::Ge => ">=",
        BinaryOp::Add => "+",
        BinaryOp::Sub => "-",
        BinaryOp::Mul => "*",
        BinaryOp::Div => "/",
        BinaryOp::Rem => "%",
        BinaryOp::SatAdd => "+|",
        BinaryOp::SatSub => "-|",
        BinaryOp::In => "in",
        BinaryOp::NotIn => "!in",
        BinaryOp::Subset => "subset",
        BinaryOp::Union => "union",
        BinaryOp::Intersect => "intersect",
        BinaryOp::Diff => "diff",
    }
}

/// Renders an IR expression back to readable JaquayScript surface syntax.
pub fn render_expr(prog: &CompiledProgram, e: &IrExpr) -> String {
    render_expr_with_locals(prog, e, &[])
}

/// Like [`render_expr`], naming `IrExpr::Local(i)` as `locals[i]`.
pub fn render_expr_with_locals(prog: &CompiledProgram, e: &IrExpr, locals: &[String]) -> String {
    Render {
        prog,
        local_names: locals,
        local_tys: None,
        quant: Vec::new(),
    }
    .expr(e, None)
}

/// Like [`render_expr_with_locals`], also using parameter types to format enum/set/map constants.
pub fn render_expr_with_params(prog: &CompiledProgram, e: &IrExpr, params: &[IrParam]) -> String {
    let names: Vec<String> = params.iter().map(|p| p.name.clone()).collect();
    let tys: Vec<IrType> = params.iter().map(|p| p.ty.clone()).collect();
    Render {
        prog,
        local_names: &names,
        local_tys: Some(&tys),
        quant: Vec::new(),
    }
    .expr(e, None)
}

/// Renders a single `requires` clause, including its optional `else "..."` hint.
pub fn render_requires_clause(
    prog: &CompiledProgram,
    clause: &IrRequiresClause,
    params: &[IrParam],
) -> String {
    let expr = render_expr_with_params(prog, &clause.expr, params);
    match &clause.hint {
        Some(h) => format!("{expr} else {h:?}"),
        None => expr,
    }
}
