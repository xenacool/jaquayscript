//! Constant initializer evaluation, dialogue loop SCCs, and CTL/LTL lowering.

use super::*;
use crate::bitset::BitSet256;
use crate::{ir_program::*, ir_stmts::*, ir_values::*};
use jaquay_kernel::v1;
use jaquay_lang::*;

pub(super) fn eval_const_init(
    sym: &SymTab,
    var_name: &str,
    ty: &IrType,
    expr: &Expr,
) -> Result<Value, CompileError> {
    match (ty, expr) {
        (IrType::Bool, Expr::Bool(b)) => Ok(Value::Bool(*b)),
        (IrType::IntRange { lo, hi }, Expr::Int(n)) => {
            if !v1::in_bounds(*n, *lo, *hi) {
                return Err(CompileError::Check(format!(
                    "state '{var_name}': initial value {n} outside [{lo}..{hi}]"
                )));
            }
            Ok(Value::Int(*n))
        }
        (IrType::IntRange { lo, hi }, Expr::Unary(UnaryOp::Neg, inner)) => {
            if let Expr::Int(n) = inner.as_ref() {
                let val = -n;
                if !v1::in_bounds(val, *lo, *hi) {
                    return Err(CompileError::Check(format!(
                        "state '{var_name}': initial value {val} outside [{lo}..{hi}]"
                    )));
                }
                Ok(Value::Int(val))
            } else {
                Err(CompileError::Check(format!(
                    "state '{var_name}': initializer must be a constant integer"
                )))
            }
        }
        (IrType::Region, Expr::Ident(r)) => {
            let &rid = sym.region_by_name.get(r).ok_or_else(|| {
                CompileError::Check(format!("state '{var_name}': unknown region '{r}'"))
            })?;
            Ok(Value::Region(rid))
        }
        (IrType::Enum(eid), Expr::Ident(v)) => {
            if sym.enums[*eid as usize].symmetric {
                return Err(CompileError::Check(format!(
                    "state '{var_name}': scalar variable cannot have symmetric enum type '{}' (breaks symmetry; use set<{}> or map<{}, ...>)",
                    sym.enums[*eid as usize].name,
                    sym.enums[*eid as usize].name,
                    sym.enums[*eid as usize].name
                )));
            }
            let &(veid, vid) = sym.variants.get(v).ok_or_else(|| {
                CompileError::Check(format!("state '{var_name}': unknown enum variant '{v}'"))
            })?;
            if veid != *eid {
                return Err(CompileError::Check(format!(
                    "state '{var_name}': variant '{v}' does not belong to enum '{}'",
                    sym.enums[*eid as usize].name
                )));
            }
            Ok(Value::Enum(vid))
        }
        (IrType::RegionSet, Expr::SetLit(elems)) => {
            let mut mask = BitSet256::EMPTY;
            for el in elems {
                let &rid = sym.region_by_name.get(el).ok_or_else(|| {
                    CompileError::Check(format!("state '{var_name}': unknown region '{el}' in set<Region>"))
                })?;
                mask.set(rid as u32);
            }
            Ok(Value::Set(mask))
        }
        (IrType::Set(eid), Expr::SetLit(elems)) => {
            let mut mask = BitSet256::EMPTY;
            for el in elems {
                let &(veid, vid) = sym.variants.get(el).ok_or_else(|| {
                    CompileError::Check(format!(
                        "state '{var_name}': unknown set element variant '{el}'"
                    ))
                })?;
                if veid != *eid {
                    return Err(CompileError::Check(format!(
                        "state '{var_name}': variant '{el}' does not belong to set element enum '{}'",
                        sym.enums[*eid as usize].name
                    )));
                }
                mask.set(vid as u32);
            }
            let en = &sym.enums[*eid as usize];
            if en.symmetric && !mask.is_empty() && (mask.count_ones() as usize) != en.variants.len() {
                return Err(CompileError::Check(format!(
                    "state '{var_name}': symmetric set<{}> initializer must be empty `{{}}` or full `{{{}}}` to preserve permutation invariance",
                    en.name,
                    en.variants.join(", ")
                )));
            }
            Ok(Value::Set(mask))
        }
        (IrType::Map { key, value }, Expr::MapLit(entries)) => {
            let ctx = format!("state '{var_name}'");
            let per_key = resolve_map_entries(sym, *key, entries, &ctx)?;
            if sym.enums[*key as usize].symmetric {
                let first_val = eval_const_init(sym, var_name, value, per_key[0])?;
                for e in &per_key[1..] {
                    let v = eval_const_init(sym, var_name, value, e)?;
                    if v != first_val {
                        return Err(CompileError::Check(format!(
                            "state '{var_name}': symmetric map<{}, ...> initializer must assign the same initial value to every key (e.g. `{{ _: ... }}`)",
                            sym.enums[*key as usize].name
                        )));
                    }
                }
            }
            let w = sym.entry_bits(value);
            let mut packed = 0u64;
            for (k, e) in per_key.iter().enumerate() {
                let v = eval_const_init(sym, var_name, value, e)?;
                let raw = encode_entry(value, v).ok_or_else(|| {
                    CompileError::Check(format!("{ctx}: map entry {e:?} outside value domain"))
                })?;
                packed |= raw << shift_for(k as u16, w);
            }
            Ok(Value::Map(packed))
        }
        (IrType::List { elem, max_len }, Expr::ListLit(items)) => {
            if items.len() > *max_len as usize {
                return Err(CompileError::Check(format!(
                    "state '{var_name}': initial list has {} element(s), exceeding capacity {max_len}",
                    items.len()
                )));
            }
            if let IrType::Enum(eid) = elem.as_ref()
                && sym.enums[*eid as usize].symmetric
                && !items.is_empty()
            {
                return Err(CompileError::Check(format!(
                    "state '{var_name}': list<{}, {max_len}> over symmetric enum must initialize empty `[]` to preserve permutation invariance",
                    sym.enums[*eid as usize].name
                )));
            }
            let mut arr = [0u16; MAX_LIST_LEN];
            for (i, item) in items.iter().enumerate() {
                let v = eval_const_init(sym, &format!("{var_name}[{i}]"), elem, item)?;
                let raw = encode_entry(elem, v).ok_or_else(|| {
                    CompileError::Check(format!(
                        "state '{var_name}[{i}]': value {v:?} outside list element domain {elem:?}"
                    ))
                })?;
                if raw > u16::MAX as u64 {
                    return Err(CompileError::Check(format!(
                        "state '{var_name}[{i}]': encoded element exceeds 16-bit slot"
                    )));
                }
                arr[i] = raw as u16;
            }
            Ok(Value::List {
                len: items.len() as u8,
                elems: arr,
            })
        }
        _ => {
            // Fall back to full constant-expression evaluation (resolves `const`, arithmetic, `abs`, `let`, `if`).
            if let Ok((val, val_ty)) = eval_const_expr(sym, expr, &format!("state '{var_name}'")) {
                match (ty, val) {
                    (IrType::Bool, Value::Bool(b)) => return Ok(Value::Bool(b)),
                    (IrType::IntRange { lo, hi }, Value::Int(n)) => {
                        if !v1::in_bounds(n, *lo, *hi) {
                            return Err(CompileError::Check(format!(
                                "state '{var_name}': initial value {n} outside [{lo}..{hi}]"
                            )));
                        }
                        return Ok(Value::Int(n));
                    }
                    (IrType::Region, Value::Region(r)) => return Ok(Value::Region(r)),
                    (IrType::Enum(eid), Value::Enum(vid)) if val_ty == IrType::Enum(*eid) => {
                        if sym.enums[*eid as usize].symmetric {
                            return Err(CompileError::Check(format!(
                                "state '{var_name}': scalar variable cannot have symmetric enum type '{}'",
                                sym.enums[*eid as usize].name
                            )));
                        }
                        return Ok(Value::Enum(vid));
                    }
                    (IrType::Set(eid), Value::Set(mask)) if val_ty == IrType::Set(*eid) => {
                        let en = &sym.enums[*eid as usize];
                        if en.symmetric
                            && !mask.is_empty()
                            && (mask.count_ones() as usize) != en.variants.len()
                        {
                            return Err(CompileError::Check(format!(
                                "state '{var_name}': symmetric set<{}> initializer must be empty or full",
                                en.name
                            )));
                        }
                        return Ok(Value::Set(mask));
                    }
                    _ => {}
                }
            }
            Err(CompileError::Check(format!(
                "state '{var_name}': initializer {expr:?} does not match declared type {ty:?}"
            )))
        }
    }
}

pub(super) fn eval_const_record_init(
    sym: &SymTab,
    var_name: &str,
    rec_name: &str,
    rec_fields: &[(String, IrType)],
    expr: &Expr,
) -> Result<Vec<Value>, CompileError> {
    let entries: &[(String, Expr)] = match expr {
        Expr::RecordLit { name, fields } => {
            if name != rec_name {
                return Err(CompileError::Check(format!(
                    "state '{var_name}': expected record '{rec_name}', got '{name}'"
                )));
            }
            fields
        }
        Expr::MapLit(entries) => entries,
        other => {
            return Err(CompileError::Check(format!(
                "state '{var_name}': expected record '{rec_name}' initializer `{{ field: val, ... }}`, got {other:?}"
            )));
        }
    };
    let mut slots: Vec<Option<&Expr>> = vec![None; rec_fields.len()];
    for (fname, fexpr) in entries {
        let Some(pos) = rec_fields.iter().position(|(n, _)| n == fname) else {
            return Err(CompileError::Check(format!(
                "state '{var_name}': unknown field '{fname}' on record '{rec_name}'"
            )));
        };
        if slots[pos].replace(fexpr).is_some() {
            return Err(CompileError::Check(format!(
                "state '{var_name}': duplicate field '{fname}' in record '{rec_name}' initializer"
            )));
        }
    }
    let mut vals = Vec::with_capacity(rec_fields.len());
    for ((fname, fty), slot) in rec_fields.iter().zip(slots) {
        let fexpr = slot.ok_or_else(|| {
            CompileError::Check(format!(
                "state '{var_name}': missing field '{fname}' in record '{rec_name}' initializer"
            ))
        })?;
        vals.push(eval_const_init(
            sym,
            &format!("{var_name}.{fname}"),
            fty,
            fexpr,
        )?);
    }
    Ok(vals)
}

pub(super) fn resolve_map_entries<'e>(
    sym: &SymTab,
    key_eid: u16,
    entries: &'e [(String, Expr)],
    ctx: &str,
) -> Result<Vec<&'e Expr>, CompileError> {
    let en = &sym.enums[key_eid as usize];
    let mut slots: Vec<Option<&Expr>> = vec![None; en.variants.len()];
    let mut default: Option<&Expr> = None;
    for (k, e) in entries {
        if k == "_" {
            if default.replace(e).is_some() {
                return Err(CompileError::Check(format!(
                    "{ctx}: duplicate `_` default in map literal"
                )));
            }
            continue;
        }
        let idx = en.variants.iter().position(|v| v == k).ok_or_else(|| {
            CompileError::Check(format!(
                "{ctx}: map literal key '{k}' is not a variant of enum '{}'",
                en.name
            ))
        })?;
        if slots[idx].replace(e).is_some() {
            return Err(CompileError::Check(format!(
                "{ctx}: duplicate map literal key '{k}'"
            )));
        }
    }
    slots
        .into_iter()
        .enumerate()
        .map(|(i, s)| {
            s.or(default).ok_or_else(|| {
                CompileError::Check(format!(
                    "{ctx}: map literal is not total — missing key '{}' of enum '{}' (add it or a `_` default)",
                    en.variants[i], en.name
                ))
            })
        })
        .collect()
}

/// Tarjan SCC over the static dialogue jump/detour graph; assigns `loop_group` to cyclic SCCs
/// and enforces that loops using `decreases` declare it on every member node.
pub(super) fn assign_loop_groups(nodes: &mut [IrDialogueNode]) -> Result<(), CompileError> {
    let n = nodes.len();
    let succ: Vec<Vec<usize>> = nodes
        .iter()
        .map(|nd| {
            let mut s: Vec<usize> = nd
                .instrs
                .iter()
                .filter_map(|ins| match ins {
                    DialogueInstr::JumpNode(t) => Some(*t as usize),
                    DialogueInstr::DetourNode { target_node, .. } => Some(*target_node as usize),
                    _ => None,
                })
                .collect();
            s.sort_unstable();
            s.dedup();
            s
        })
        .collect();
    let sccs = tarjan_indices(n, &succ);
    let mut group_id: u16 = 0;
    for comp in sccs {
        let cyclic = comp.len() > 1 || succ[comp[0]].contains(&comp[0]);
        if !cyclic {
            continue;
        }
        let any_measure = comp.iter().any(|&i| nodes[i].decreases.is_some());
        if any_measure
            && let Some(&missing) = comp.iter().find(|&&i| nodes[i].decreases.is_none())
        {
            let with: Vec<&str> = comp
                .iter()
                .filter(|&&i| nodes[i].decreases.is_some())
                .map(|&i| nodes[i].title.as_str())
                .collect();
            return Err(CompileError::Check(format!(
                "dialogue node '{}' lies on a <<jump>>/<<detour>> loop with {:?} but declares no `decreases:` measure",
                nodes[missing].title, with
            )));
        }
        for &i in &comp {
            nodes[i].loop_group = Some(group_id);
        }
        group_id += 1;
    }
    Ok(())
}

/// Iterative Tarjan SCC over `0..n` with adjacency `succ` (components in reverse topological order).
pub(super) fn tarjan_indices(n: usize, succ: &[Vec<usize>]) -> Vec<Vec<usize>> {
    let mut index = vec![usize::MAX; n];
    let mut low = vec![0usize; n];
    let mut on_stack = vec![false; n];
    let mut stack = Vec::new();
    let mut next = 0usize;
    let mut out = Vec::new();
    for root in 0..n {
        if index[root] != usize::MAX {
            continue;
        }
        let mut call: Vec<(usize, usize)> = vec![(root, 0)];
        index[root] = next;
        low[root] = next;
        next += 1;
        stack.push(root);
        on_stack[root] = true;
        while let Some(&mut (v, ref mut ei)) = call.last_mut() {
            if *ei < succ[v].len() {
                let w = succ[v][*ei];
                *ei += 1;
                if index[w] == usize::MAX {
                    index[w] = next;
                    low[w] = next;
                    next += 1;
                    stack.push(w);
                    on_stack[w] = true;
                    call.push((w, 0));
                } else if on_stack[w] {
                    low[v] = low[v].min(index[w]);
                }
            } else {
                call.pop();
                if let Some(&(parent, _)) = call.last() {
                    low[parent] = low[parent].min(low[v]);
                }
                if low[v] == index[v] {
                    let mut comp = Vec::new();
                    while let Some(w) = stack.pop() {
                        on_stack[w] = false;
                        comp.push(w);
                        if w == v {
                            break;
                        }
                    }
                    out.push(comp);
                }
            }
        }
    }
    out
}

pub(super) fn lower_ctl(sym: &SymTab, f: &CtlFormula) -> Result<IrCtlFormula, CompileError> {
    let ctx = ExprCtx {
        allow_primed: false,
        allow_old: false,
        quant_env: &[],
        locals: NO_LOCALS,
        let_env: NO_LETS,
        record_lets: NO_RECORD_LETS,
    };
    Ok(match f {
        CtlFormula::Atom(e) => {
            let (ie, ty) = lower_expr(sym, e, ctx)?;
            if ty != IrType::Bool {
                return Err(CompileError::Check(
                    "CTL atomic predicate must have type bool".into(),
                ));
            }
            IrCtlFormula::Atom(ie)
        }
        CtlFormula::Not(a) => IrCtlFormula::Not(Box::new(lower_ctl(sym, a)?)),
        CtlFormula::And(a, b) => {
            IrCtlFormula::And(Box::new(lower_ctl(sym, a)?), Box::new(lower_ctl(sym, b)?))
        }
        CtlFormula::Or(a, b) => {
            IrCtlFormula::Or(Box::new(lower_ctl(sym, a)?), Box::new(lower_ctl(sym, b)?))
        }
        CtlFormula::Implies(a, b) => {
            IrCtlFormula::Implies(Box::new(lower_ctl(sym, a)?), Box::new(lower_ctl(sym, b)?))
        }
        CtlFormula::EX(a) => IrCtlFormula::EX(Box::new(lower_ctl(sym, a)?)),
        CtlFormula::AX(a) => IrCtlFormula::AX(Box::new(lower_ctl(sym, a)?)),
        CtlFormula::EF(a) => IrCtlFormula::EF(Box::new(lower_ctl(sym, a)?)),
        CtlFormula::AF(a) => IrCtlFormula::AF(Box::new(lower_ctl(sym, a)?)),
        CtlFormula::EG(a) => IrCtlFormula::EG(Box::new(lower_ctl(sym, a)?)),
        CtlFormula::AG(a) => IrCtlFormula::AG(Box::new(lower_ctl(sym, a)?)),
        CtlFormula::EU(a, b) => {
            IrCtlFormula::EU(Box::new(lower_ctl(sym, a)?), Box::new(lower_ctl(sym, b)?))
        }
        CtlFormula::AU(a, b) => {
            IrCtlFormula::AU(Box::new(lower_ctl(sym, a)?), Box::new(lower_ctl(sym, b)?))
        }
        CtlFormula::EW(a, b) => {
            IrCtlFormula::EW(Box::new(lower_ctl(sym, a)?), Box::new(lower_ctl(sym, b)?))
        }
        CtlFormula::AW(a, b) => {
            IrCtlFormula::AW(Box::new(lower_ctl(sym, a)?), Box::new(lower_ctl(sym, b)?))
        }
        CtlFormula::ER(a, b) => {
            IrCtlFormula::ER(Box::new(lower_ctl(sym, a)?), Box::new(lower_ctl(sym, b)?))
        }
        CtlFormula::AR(a, b) => {
            IrCtlFormula::AR(Box::new(lower_ctl(sym, a)?), Box::new(lower_ctl(sym, b)?))
        }
    })
}

pub(super) fn lower_ltl(sym: &SymTab, f: &LtlFormula) -> Result<IrLtlFormula, CompileError> {
    let ctx = ExprCtx {
        allow_primed: false,
        allow_old: false,
        quant_env: &[],
        locals: NO_LOCALS,
        let_env: NO_LETS,
        record_lets: NO_RECORD_LETS,
    };
    Ok(match f {
        LtlFormula::Atom(e) => {
            let (ie, ty) = lower_expr(sym, e, ctx)?;
            if ty != IrType::Bool {
                return Err(CompileError::Check(
                    "LTL atomic predicate must have type bool".into(),
                ));
            }
            IrLtlFormula::Atom(ie)
        }
        LtlFormula::Not(a) => IrLtlFormula::Not(Box::new(lower_ltl(sym, a)?)),
        LtlFormula::And(a, b) => {
            IrLtlFormula::And(Box::new(lower_ltl(sym, a)?), Box::new(lower_ltl(sym, b)?))
        }
        LtlFormula::Or(a, b) => {
            IrLtlFormula::Or(Box::new(lower_ltl(sym, a)?), Box::new(lower_ltl(sym, b)?))
        }
        LtlFormula::Implies(a, b) => {
            IrLtlFormula::Implies(Box::new(lower_ltl(sym, a)?), Box::new(lower_ltl(sym, b)?))
        }
        LtlFormula::Iff(a, b) => {
            IrLtlFormula::Iff(Box::new(lower_ltl(sym, a)?), Box::new(lower_ltl(sym, b)?))
        }
        LtlFormula::Next(a) => IrLtlFormula::Next(Box::new(lower_ltl(sym, a)?)),
        LtlFormula::Always(a) => IrLtlFormula::Always(Box::new(lower_ltl(sym, a)?)),
        LtlFormula::Eventually(a) => IrLtlFormula::Eventually(Box::new(lower_ltl(sym, a)?)),
        LtlFormula::Until(a, b) => {
            IrLtlFormula::Until(Box::new(lower_ltl(sym, a)?), Box::new(lower_ltl(sym, b)?))
        }
        LtlFormula::WeakUntil(a, b) => {
            IrLtlFormula::WeakUntil(Box::new(lower_ltl(sym, a)?), Box::new(lower_ltl(sym, b)?))
        }
        LtlFormula::Release(a, b) => {
            IrLtlFormula::Release(Box::new(lower_ltl(sym, a)?), Box::new(lower_ltl(sym, b)?))
        }
        LtlFormula::LeadsTo(a, b) => {
            IrLtlFormula::LeadsTo(Box::new(lower_ltl(sym, a)?), Box::new(lower_ltl(sym, b)?))
        }
    })
}

pub(super) fn compile_properties(
    sym: &SymTab,
    prog: &Program,
    nodes: &[IrDialogueNode],
    plain_ctx: ExprCtx<'_>,
) -> Result<Vec<IrProperty>, CompileError> {
    let mut properties = Vec::new();
    let trans_ctx = ExprCtx {
        allow_primed: true,
        allow_old: false,
        quant_env: &[],
        locals: NO_LOCALS,
        let_env: NO_LETS,
        record_lets: NO_RECORD_LETS,
    };
    for prop in &prog.properties {
        match prop {
            PropertyDecl::Invariant { name, expr } => {
                let (e, ty) = lower_expr(sym, expr, plain_ctx)?;
                if ty != IrType::Bool {
                    return Err(CompileError::Check(format!(
                        "invariant '{name}' must be bool"
                    )));
                }
                properties.push(IrProperty::Invariant {
                    name: name.clone(),
                    expr: e,
                });
            }
            PropertyDecl::TransitionInvariant { name, expr } => {
                let (e, ty) = lower_expr(sym, expr, trans_ctx)?;
                if ty != IrType::Bool {
                    return Err(CompileError::Check(format!(
                        "transition_invariant '{name}' must be bool"
                    )));
                }
                properties.push(IrProperty::TransitionInvariant {
                    name: name.clone(),
                    expr: e,
                });
            }
            PropertyDecl::DeadlockFree { name, unless } => {
                let u = match unless {
                    Some(e) => {
                        let (ie, ty) = lower_expr(sym, e, plain_ctx)?;
                        if ty != IrType::Bool {
                            return Err(CompileError::Check(format!(
                                "deadlock_free '{name}' unless clause must be bool"
                            )));
                        }
                        Some(ie)
                    }
                    None => None,
                };
                properties.push(IrProperty::DeadlockFree {
                    name: name.clone(),
                    unless: u,
                });
            }
            PropertyDecl::Reachable { name, expr } => {
                let (e, ty) = lower_expr(sym, expr, plain_ctx)?;
                if ty != IrType::Bool {
                    return Err(CompileError::Check(format!(
                        "reachable '{name}' must be bool"
                    )));
                }
                properties.push(IrProperty::Reachable {
                    name: name.clone(),
                    expr: e,
                });
            }
            PropertyDecl::MeaningfulChoice {
                name,
                branch_a,
                branch_b,
                convergence,
                observables,
                strict,
            } => {
                let (ba, baty) = lower_expr(sym, branch_a, plain_ctx)?;
                if baty != IrType::Bool {
                    return Err(CompileError::Check(format!(
                        "meaningful_choice '{name}' left branch predicate must be bool"
                    )));
                }
                let (bb, bbty) = lower_expr(sym, branch_b, plain_ctx)?;
                if bbty != IrType::Bool {
                    return Err(CompileError::Check(format!(
                        "meaningful_choice '{name}' right branch predicate must be bool"
                    )));
                }
                let (conv, cty) = lower_expr(sym, convergence, plain_ctx)?;
                if cty != IrType::Bool {
                    return Err(CompileError::Check(format!(
                        "meaningful_choice '{name}' convergence predicate must be bool"
                    )));
                }
                let mut ir_obs = Vec::with_capacity(observables.len());
                for o in observables {
                    let (oe, oty) = lower_expr(sym, o, plain_ctx)?;
                    ir_obs.push((oe, oty));
                }
                properties.push(IrProperty::MeaningfulChoice {
                    name: name.clone(),
                    branch_a: ba,
                    branch_b: bb,
                    convergence: conv,
                    observables: ir_obs,
                    strict: *strict,
                });
            }
            PropertyDecl::ReactionCoverage {
                name,
                convergence,
                observables,
                min_distinct,
            } => {
                let (conv, cty) = lower_expr(sym, convergence, plain_ctx)?;
                if cty != IrType::Bool {
                    return Err(CompileError::Check(format!(
                        "reaction_coverage '{name}' convergence predicate must be bool"
                    )));
                }
                let mut ir_obs = Vec::with_capacity(observables.len());
                for o in observables {
                    let (oe, oty) = lower_expr(sym, o, plain_ctx)?;
                    ir_obs.push((oe, oty));
                }
                properties.push(IrProperty::ReactionCoverage {
                    name: name.clone(),
                    convergence: conv,
                    observables: ir_obs,
                    min_distinct: *min_distinct,
                });
            }
            PropertyDecl::ProbMin {
                name,
                target,
                op,
                num,
                den,
            } => {
                let (tgt, ty) = lower_expr(sym, target, plain_ctx)?;
                if ty != IrType::Bool {
                    return Err(CompileError::Check(format!(
                        "prob_min '{name}' target expression must be bool"
                    )));
                }
                properties.push(IrProperty::ProbMin {
                    name: name.clone(),
                    target: tgt,
                    op: *op,
                    num: *num,
                    den: *den,
                });
            }
            PropertyDecl::ProbMax {
                name,
                target,
                op,
                num,
                den,
            } => {
                let (tgt, ty) = lower_expr(sym, target, plain_ctx)?;
                if ty != IrType::Bool {
                    return Err(CompileError::Check(format!(
                        "prob_max '{name}' target expression must be bool"
                    )));
                }
                properties.push(IrProperty::ProbMax {
                    name: name.clone(),
                    target: tgt,
                    op: *op,
                    num: *num,
                    den: *den,
                });
            }
            PropertyDecl::ChoiceImpact {
                name,
                branch_a,
                branch_b,
                convergence,
                observables,
                min_tv_num,
                min_tv_den,
            } => {
                let (ba, baty) = lower_expr(sym, branch_a, plain_ctx)?;
                if baty != IrType::Bool {
                    return Err(CompileError::Check(format!(
                        "choice_impact '{name}' left branch predicate must be bool"
                    )));
                }
                let (bb, bbty) = lower_expr(sym, branch_b, plain_ctx)?;
                if bbty != IrType::Bool {
                    return Err(CompileError::Check(format!(
                        "choice_impact '{name}' right branch predicate must be bool"
                    )));
                }
                let (conv, cty) = lower_expr(sym, convergence, plain_ctx)?;
                if cty != IrType::Bool {
                    return Err(CompileError::Check(format!(
                        "choice_impact '{name}' convergence predicate must be bool"
                    )));
                }
                let mut ir_obs = Vec::with_capacity(observables.len());
                for o in observables {
                    let (oe, oty) = lower_expr(sym, o, plain_ctx)?;
                    ir_obs.push((oe, oty));
                }
                properties.push(IrProperty::ChoiceImpact {
                    name: name.clone(),
                    branch_a: ba,
                    branch_b: bb,
                    convergence: conv,
                    observables: ir_obs,
                    min_tv_num: *min_tv_num,
                    min_tv_den: *min_tv_den,
                });
            }
            PropertyDecl::FailsafeCompletable {
                name,
                goal,
                unless,
                actors,
                adversary_statuses,
                strike,
                max_kills,
            } => {
                if sym.actors.is_empty() {
                    return Err(CompileError::Check(format!(
                        "failsafe_completable '{name}' requires at least one `actor` declaration"
                    )));
                }
                let (ir_goal, gty) = lower_expr(sym, goal, plain_ctx)?;
                if gty != IrType::Bool {
                    return Err(CompileError::Check(format!(
                        "failsafe_completable '{name}': `goal` expression must be bool"
                    )));
                }
                let ir_unless = match unless {
                    Some(u) => {
                        let (iu, uty) = lower_expr(sym, u, plain_ctx)?;
                        if uty != IrType::Bool {
                            return Err(CompileError::Check(format!(
                                "failsafe_completable '{name}': `unless` expression must be bool"
                            )));
                        }
                        Some(iu)
                    }
                    None => None,
                };
                let target_actors: Vec<u16> = if actors.is_empty() {
                    sym.actors
                        .iter()
                        .filter(|a| a.killable)
                        .map(|a| a.id)
                        .collect()
                } else {
                    let mut ids = Vec::with_capacity(actors.len());
                    for aname in actors {
                        let &aid = sym.actor_by_name.get(aname).ok_or_else(|| {
                            CompileError::Check(format!(
                                "failsafe_completable '{name}': unknown actor '{aname}'"
                            ))
                        })?;
                        if !ids.contains(&aid) {
                            ids.push(aid);
                        }
                    }
                    ids
                };
                let target_statuses: Vec<u16> = if adversary_statuses.is_empty() {
                    vec![ACTOR_STATUS_DEAD, ACTOR_STATUS_HOSTILE]
                } else {
                    let mut sids = Vec::with_capacity(adversary_statuses.len());
                    for sname in adversary_statuses {
                        let sid = match sname.as_str() {
                            "Dead" => ACTOR_STATUS_DEAD,
                            "Hostile" => ACTOR_STATUS_HOSTILE,
                            "Captured" => ACTOR_STATUS_CAPTURED,
                            "Alive" => {
                                return Err(CompileError::Check(format!(
                                    "failsafe_completable '{name}': `Alive` is not an adversarial incapacitation status"
                                )));
                            }
                            other => {
                                return Err(CompileError::Check(format!(
                                    "failsafe_completable '{name}': unknown adversary status '{other}' (expected `Dead`, `Hostile`, or `Captured`)"
                                )));
                            }
                        };
                        if !sids.contains(&sid) {
                            sids.push(sid);
                        }
                    }
                    sids
                };
                if matches!(max_kills, FailsafeKillBudget::Bounded(0)) {
                    return Err(CompileError::Check(format!(
                        "failsafe_completable '{name}': `max_kills` must be >= 1 or `all`"
                    )));
                }
                properties.push(IrProperty::FailsafeCompletable {
                    name: name.clone(),
                    goal: ir_goal,
                    unless: ir_unless,
                    actors: target_actors,
                    adversary_statuses: target_statuses,
                    strike: *strike,
                    max_kills: *max_kills,
                });
            }
            PropertyDecl::MissableAfter {
                name,
                after,
                target_node,
                target_expr,
                unless,
                strict_closure,
            } => {
                let (ir_after, aty) = lower_expr(sym, after, plain_ctx)?;
                if aty != IrType::Bool {
                    return Err(CompileError::Check(format!(
                        "missable_after '{name}': lockout condition must evaluate to bool"
                    )));
                }
                let ir_unless = match unless {
                    Some(u) => {
                        let (iu, uty) = lower_expr(sym, u, plain_ctx)?;
                        if uty != IrType::Bool {
                            return Err(CompileError::Check(format!(
                                "missable_after '{name}': `unless` expression must evaluate to bool"
                            )));
                        }
                        Some(iu)
                    }
                    None => None,
                };
                let (resolved_node, target, already_satisfied) = match (target_node, target_expr) {
                    (Some(title), None) => {
                        let &nid = sym.node_by_name.get(title).ok_or_else(|| {
                            CompileError::Check(format!(
                                "missable_after '{name}': unknown dialogue node '{title}'"
                            ))
                        })?;
                        let node = &nodes[nid as usize];
                        if node.ambient {
                            let Some(loc) = node.location else {
                                return Err(CompileError::Check(format!(
                                    "missable_after '{name}': ambient node '{title}' has no `location:`"
                                )));
                            };
                            let mut t = IrExpr::Binary(
                                BinaryOp::And,
                                Box::new(IrExpr::Unary(UnaryOp::Not, Box::new(IrExpr::InDialogue))),
                                Box::new(IrExpr::At(loc)),
                            );
                            if let Some(req) = node.requires_expr() {
                                t = IrExpr::Binary(BinaryOp::And, Box::new(t), Box::new(req));
                            }
                            (Some(nid), t, IrExpr::Const(Value::Bool(false)))
                        } else {
                            sym.visit_tracked
                                .set(sym.visit_tracked.get().insert(nid as u32));
                            let t = if let Some(loc) = node.location {
                                let mut e = IrExpr::Binary(
                                    BinaryOp::And,
                                    Box::new(IrExpr::Unary(
                                        UnaryOp::Not,
                                        Box::new(IrExpr::InDialogue),
                                    )),
                                    Box::new(IrExpr::At(loc)),
                                );
                                if let Some(req) = node.requires_expr() {
                                    e = IrExpr::Binary(BinaryOp::And, Box::new(e), Box::new(req));
                                }
                                e
                            } else {
                                IrExpr::Visited(nid)
                            };
                            (Some(nid), t, IrExpr::Visited(nid))
                        }
                    }
                    (None, Some(expr)) => {
                        let (ie, ety) = lower_expr(sym, expr, plain_ctx)?;
                        if ety != IrType::Bool {
                            return Err(CompileError::Check(format!(
                                "missable_after '{name}': target predicate must evaluate to bool"
                            )));
                        }
                        (None, ie.clone(), ie)
                    }
                    _ => {
                        return Err(CompileError::Check(format!(
                            "missable_after '{name}': internal target mismatch"
                        )));
                    }
                };
                properties.push(IrProperty::MissableAfter {
                    name: name.clone(),
                    after: ir_after,
                    target_node: resolved_node,
                    target,
                    already_satisfied,
                    unless: ir_unless,
                    strict_closure: *strict_closure,
                });
            }
            PropertyDecl::RestSafe {
                name,
                clock,
                unless,
                recover,
            } => {
                let &cid = sym.clock_by_name.get(clock).ok_or_else(|| {
                    CompileError::Check(format!(
                        "rest_safe '{name}': unknown clock '{clock}'"
                    ))
                })?;
                let clk = &sym.clocks[cid as usize];
                let ir_unless = match unless {
                    Some(u) => {
                        let (iu, uty) = lower_expr(sym, u, plain_ctx)?;
                        if uty != IrType::Bool {
                            return Err(CompileError::Check(format!(
                                "rest_safe '{name}': `unless` expression must be bool"
                            )));
                        }
                        Some(iu)
                    }
                    None => None,
                };
                let ir_recover = match recover {
                    Some(r) => {
                        let (ir, rty) = lower_expr(sym, r, plain_ctx)?;
                        if rty != IrType::Bool {
                            return Err(CompileError::Check(format!(
                                "rest_safe '{name}': `recover` expression must be bool"
                            )));
                        }
                        ir
                    }
                    None => {
                        let Some(fvid) = clk.fatigue_var_id else {
                            return Err(CompileError::Check(format!(
                                "rest_safe '{name}': clock '{clock}' has no `fatigue_limit:`; specify an explicit `recover (<expr>)` clause"
                            )));
                        };
                        IrExpr::Binary(
                            BinaryOp::Eq,
                            Box::new(IrExpr::Var(fvid)),
                            Box::new(IrExpr::Const(Value::Int(0))),
                        )
                    }
                };
                let formula = build_rest_safe_ctl(clk, ir_unless.as_ref(), &ir_recover)?;
                properties.push(IrProperty::RestSafe {
                    name: name.clone(),
                    clock_id: cid,
                    unless: ir_unless,
                    recover: ir_recover,
                    formula,
                });
            }
            PropertyDecl::DeadlineFeasible {
                name,
                target,
                clock,
            } => {
                let &cid = sym.clock_by_name.get(clock).ok_or_else(|| {
                    CompileError::Check(format!(
                        "deadline_feasible '{name}': unknown clock '{clock}'"
                    ))
                })?;
                let (ir_target, tty) = lower_expr(sym, target, plain_ctx)?;
                if tty != IrType::Bool {
                    return Err(CompileError::Check(format!(
                        "deadline_feasible '{name}': target expression must be bool"
                    )));
                }
                let not_passed = IrExpr::Unary(
                    UnaryOp::Not,
                    Box::new(clock_deadline_passed_expr(&sym.clocks[cid as usize])),
                );
                let before_deadline_target = IrExpr::Binary(
                    BinaryOp::And,
                    Box::new(ir_target.clone()),
                    Box::new(not_passed),
                );
                properties.push(IrProperty::DeadlineFeasible {
                    name: name.clone(),
                    clock_id: cid,
                    target: ir_target,
                    before_deadline_target,
                });
            }
            PropertyDecl::CoReachable {
                name,
                expr_a,
                expr_b,
            } => {
                let (ia, ta) = lower_expr(sym, expr_a, plain_ctx)?;
                let (ib, tb) = lower_expr(sym, expr_b, plain_ctx)?;
                if ta != IrType::Bool || tb != IrType::Bool {
                    return Err(CompileError::Check(format!(
                        "co_reachable '{name}' requires boolean predicates"
                    )));
                }
                let ab = IrCtlFormula::EF(Box::new(IrCtlFormula::And(
                    Box::new(IrCtlFormula::Atom(ia.clone())),
                    Box::new(IrCtlFormula::EF(Box::new(IrCtlFormula::Atom(ib.clone())))),
                )));
                let ba = IrCtlFormula::EF(Box::new(IrCtlFormula::And(
                    Box::new(IrCtlFormula::Atom(ib.clone())),
                    Box::new(IrCtlFormula::EF(Box::new(IrCtlFormula::Atom(ia.clone())))),
                )));
                let formula = IrCtlFormula::Or(Box::new(ab), Box::new(ba));
                properties.push(IrProperty::CoReachable {
                    name: name.clone(),
                    expr_a: ia,
                    expr_b: ib,
                    formula,
                });
            }
            PropertyDecl::MutuallyExclusive {
                name,
                expr_a,
                expr_b,
            } => {
                let (ia, ta) = lower_expr(sym, expr_a, plain_ctx)?;
                let (ib, tb) = lower_expr(sym, expr_b, plain_ctx)?;
                if ta != IrType::Bool || tb != IrType::Bool {
                    return Err(CompileError::Check(format!(
                        "mutually_exclusive '{name}' requires boolean predicates"
                    )));
                }
                let ab = IrCtlFormula::EF(Box::new(IrCtlFormula::And(
                    Box::new(IrCtlFormula::Atom(ia.clone())),
                    Box::new(IrCtlFormula::EF(Box::new(IrCtlFormula::Atom(ib.clone())))),
                )));
                let ba = IrCtlFormula::EF(Box::new(IrCtlFormula::And(
                    Box::new(IrCtlFormula::Atom(ib.clone())),
                    Box::new(IrCtlFormula::EF(Box::new(IrCtlFormula::Atom(ia.clone())))),
                )));
                let formula = IrCtlFormula::Not(Box::new(IrCtlFormula::Or(
                    Box::new(ab),
                    Box::new(ba),
                )));
                properties.push(IrProperty::MutuallyExclusive {
                    name: name.clone(),
                    expr_a: ia,
                    expr_b: ib,
                    formula,
                });
            }
            PropertyDecl::NoSoftlock { name, formula } => {
                let f = lower_ctl(sym, formula)?;
                properties.push(IrProperty::NoSoftlock {
                    name: name.clone(),
                    formula: f,
                });
            }
            PropertyDecl::Ctl { name, formula } => {
                let f = lower_ctl(sym, formula)?;
                properties.push(IrProperty::Ctl {
                    name: name.clone(),
                    formula: f,
                });
            }
            PropertyDecl::Temporal {
                name,
                fairness,
                prop,
            } => {
                let ir_p = match prop {
                    LtlProp::Always(e) => {
                        let (ie, ty) = lower_expr(sym, e, plain_ctx)?;
                        if ty != IrType::Bool {
                            return Err(CompileError::Check(format!(
                                "temporal '{name}' always target must be bool"
                            )));
                        }
                        IrLtlProp::Always(ie)
                    }
                    LtlProp::Eventually(e) => {
                        let (ie, ty) = lower_expr(sym, e, plain_ctx)?;
                        if ty != IrType::Bool {
                            return Err(CompileError::Check(format!(
                                "temporal '{name}' eventually target must be bool"
                            )));
                        }
                        IrLtlProp::Eventually(ie)
                    }
                    LtlProp::LeadsTo(a, b) => {
                        let (ia, ta) = lower_expr(sym, a, plain_ctx)?;
                        let (ib, tb) = lower_expr(sym, b, plain_ctx)?;
                        if ta != IrType::Bool || tb != IrType::Bool {
                            return Err(CompileError::Check(format!(
                                "temporal '{name}' leads-to operands must be bool"
                            )));
                        }
                        IrLtlProp::LeadsTo(ia, ib)
                    }
                    LtlProp::Until(a, b) | LtlProp::WeakUntil(a, b) => {
                        let (ia, ta) = lower_expr(sym, a, plain_ctx)?;
                        let (ib, tb) = lower_expr(sym, b, plain_ctx)?;
                        if ta != IrType::Bool || tb != IrType::Bool {
                            return Err(CompileError::Check(format!(
                                "temporal '{name}' until operands must be bool"
                            )));
                        }
                        if matches!(prop, LtlProp::Until(..)) {
                            IrLtlProp::Until(ia, ib)
                        } else {
                            IrLtlProp::WeakUntil(ia, ib)
                        }
                    }
                    LtlProp::Formula(f) => IrLtlProp::Formula(lower_ltl(sym, f)?),
                };
                properties.push(IrProperty::Temporal {
                    name: name.clone(),
                    fairness: fairness.clone(),
                    prop: ir_p,
                });
            }
        }
    }

    Ok(properties)
}
