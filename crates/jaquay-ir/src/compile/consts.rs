//! Compile-time const evaluation, pure def / action DAG checks, and AST analyses.

use super::*;
use crate::bitset::BitSet256;
use crate::{ir_program::*, ir_values::*};
use jaquay_kernel::v1;
use jaquay_lang::*;
use std::collections::{BTreeSet, HashMap};

pub(super) fn collect_ast_idents(expr: &Expr, out: &mut BTreeSet<String>) {
    match expr {
        Expr::Ident(s) => {
            out.insert(s.clone());
        }
        Expr::Unary(_, a) => collect_ast_idents(a, out),
        Expr::Binary(_, a, b) | Expr::Index(a, b) => {
            collect_ast_idents(a, out);
            collect_ast_idents(b, out);
        }
        Expr::Call(_, args) => {
            for a in args {
                collect_ast_idents(a, out);
            }
        }
        Expr::Quantifier { domain, body, .. } => {
            collect_quant_domain_idents(domain, out);
            collect_ast_idents(body, out);
        }
        Expr::SetFilter { set, pred, .. } => {
            collect_ast_idents(set, out);
            collect_ast_idents(pred, out);
        }
        Expr::Sum { domain, body, .. } => {
            collect_quant_domain_idents(domain, out);
            collect_ast_idents(body, out);
        }
        Expr::Fold {
            domain, init, body, ..
        } => {
            collect_quant_domain_idents(domain, out);
            collect_ast_idents(init, out);
            collect_ast_idents(body, out);
        }
        Expr::ChooseOne {
            domain,
            pred,
            default,
            ..
        } => {
            collect_quant_domain_idents(domain, out);
            collect_ast_idents(pred, out);
            collect_ast_idents(default, out);
        }
        Expr::If {
            cond,
            then_br,
            else_br,
        }
        | Expr::MapUpdate {
            map: cond,
            key: then_br,
            value: else_br,
        } => {
            collect_ast_idents(cond, out);
            collect_ast_idents(then_br, out);
            collect_ast_idents(else_br, out);
        }
        Expr::MapLit(entries) => {
            for (_, e) in entries {
                collect_ast_idents(e, out);
            }
        }
        Expr::Match { scrutinee, arms } => {
            collect_ast_idents(scrutinee, out);
            for (_, b) in arms {
                collect_ast_idents(b, out);
            }
        }
        Expr::MatchTuple {
            scrutinees,
            arms,
            default,
        } => {
            for s in scrutinees {
                collect_ast_idents(s, out);
            }
            for (_, b) in arms {
                collect_ast_idents(b, out);
            }
            if let Some(d) = default {
                collect_ast_idents(d, out);
            }
        }
        Expr::Let { value, body, .. } => {
            collect_ast_idents(value, out);
            collect_ast_idents(body, out);
        }
        Expr::FieldAccess(base, _) => collect_ast_idents(base, out),
        Expr::RecordLit { fields, .. } => {
            for (_, e) in fields {
                collect_ast_idents(e, out);
            }
        }
        Expr::RecordUpdate { base, updates } => {
            collect_ast_idents(base, out);
            for (_, e) in updates {
                collect_ast_idents(e, out);
            }
        }
        Expr::ListLit(elems) => {
            for e in elems {
                collect_ast_idents(e, out);
            }
        }
        Expr::InWindow { slot, start, end } => {
            collect_ast_idents(slot, out);
            collect_ast_idents(start, out);
            collect_ast_idents(end, out);
        }
        _ => {}
    }
}

pub(super) fn collect_ast_calls(expr: &Expr, out: &mut BTreeSet<String>) {
    match expr {
        Expr::Call(name, args) => {
            out.insert(name.clone());
            for a in args {
                collect_ast_calls(a, out);
            }
        }
        Expr::Unary(_, a) => collect_ast_calls(a, out),
        Expr::Binary(_, a, b) | Expr::Index(a, b) => {
            collect_ast_calls(a, out);
            collect_ast_calls(b, out);
        }
        Expr::Quantifier { domain, body, .. } => {
            collect_quant_domain_calls(domain, out);
            collect_ast_calls(body, out);
        }
        Expr::SetFilter { set, pred, .. } => {
            collect_ast_calls(set, out);
            collect_ast_calls(pred, out);
        }
        Expr::Sum { domain, body, .. } => {
            collect_quant_domain_calls(domain, out);
            collect_ast_calls(body, out);
        }
        Expr::Fold {
            domain, init, body, ..
        } => {
            collect_quant_domain_calls(domain, out);
            collect_ast_calls(init, out);
            collect_ast_calls(body, out);
        }
        Expr::ChooseOne {
            domain,
            pred,
            default,
            ..
        } => {
            collect_quant_domain_calls(domain, out);
            collect_ast_calls(pred, out);
            collect_ast_calls(default, out);
        }
        Expr::If {
            cond,
            then_br,
            else_br,
        }
        | Expr::MapUpdate {
            map: cond,
            key: then_br,
            value: else_br,
        } => {
            collect_ast_calls(cond, out);
            collect_ast_calls(then_br, out);
            collect_ast_calls(else_br, out);
        }
        Expr::MapLit(entries) => {
            for (_, e) in entries {
                collect_ast_calls(e, out);
            }
        }
        Expr::Match { scrutinee, arms } => {
            collect_ast_calls(scrutinee, out);
            for (_, b) in arms {
                collect_ast_calls(b, out);
            }
        }
        Expr::MatchTuple {
            scrutinees,
            arms,
            default,
        } => {
            for s in scrutinees {
                collect_ast_calls(s, out);
            }
            for (_, b) in arms {
                collect_ast_calls(b, out);
            }
            if let Some(d) = default {
                collect_ast_calls(d, out);
            }
        }
        Expr::Let { value, body, .. } => {
            collect_ast_calls(value, out);
            collect_ast_calls(body, out);
        }
        Expr::FieldAccess(base, _) => collect_ast_calls(base, out),
        Expr::RecordLit { fields, .. } => {
            for (_, e) in fields {
                collect_ast_calls(e, out);
            }
        }
        Expr::RecordUpdate { base, updates } => {
            collect_ast_calls(base, out);
            for (_, e) in updates {
                collect_ast_calls(e, out);
            }
        }
        Expr::ListLit(elems) => {
            for e in elems {
                collect_ast_calls(e, out);
            }
        }
        Expr::InWindow { slot, start, end } => {
            collect_ast_calls(slot, out);
            collect_ast_calls(start, out);
            collect_ast_calls(end, out);
        }
        _ => {}
    }
}

pub(super) fn check_dag_order(
    names: &[String],
    edges: &[Vec<usize>],
    kind: &str,
) -> Result<Vec<usize>, CompileError> {
    let n = names.len();
    let mut color = vec![0u8; n];
    let mut order = Vec::with_capacity(n);

    fn dfs(
        u: usize,
        names: &[String],
        edges: &[Vec<usize>],
        color: &mut [u8],
        order: &mut Vec<usize>,
        kind: &str,
    ) -> Result<(), CompileError> {
        color[u] = 1;
        for &v in &edges[u] {
            if color[v] == 1 {
                return Err(CompileError::Check(format!(
                    "cyclic {kind} dependency involving '{}' -> '{}' (Hard-Core Invariant I-Q1)",
                    names[u], names[v]
                )));
            }
            if color[v] == 0 {
                dfs(v, names, edges, color, order, kind)?;
            }
        }
        color[u] = 2;
        order.push(u);
        Ok(())
    }

    for i in 0..n {
        if color[i] == 0 {
            dfs(i, names, edges, &mut color, &mut order, kind)?;
        }
    }
    Ok(order)
}

pub(super) fn resolve_consts(sym: &mut SymTab, consts: &[ConstDecl]) -> Result<(), CompileError> {
    let mut idx_by_name = HashMap::new();
    let mut names = Vec::with_capacity(consts.len());
    for (i, c) in consts.iter().enumerate() {
        if idx_by_name.insert(c.name.clone(), i).is_some() {
            return Err(CompileError::Check(format!(
                "duplicate const declaration '{}'",
                c.name
            )));
        }
        names.push(c.name.clone());
    }
    let mut edges = vec![Vec::new(); consts.len()];
    for (i, c) in consts.iter().enumerate() {
        let mut refs = BTreeSet::new();
        collect_ast_idents(&c.expr, &mut refs);
        for r in refs {
            if let Some(&j) = idx_by_name.get(&r) {
                edges[i].push(j);
            }
        }
    }
    let topo = check_dag_order(&names, &edges, "const")?;
    for i in topo {
        let c = &consts[i];
        let (val, ty) = eval_const_expr(sym, &c.expr, &format!("const '{}'", c.name))?;
        sym.consts.insert(c.name.clone(), (val, ty));
    }
    Ok(())
}

pub(super) fn eval_const_int(sym: &SymTab, expr: &Expr, ctx: &str) -> Result<i64, CompileError> {
    match eval_const_expr(sym, expr, ctx)? {
        (Value::Int(n), _) => Ok(n),
        (other, _) => Err(CompileError::Check(format!(
            "{ctx}: expected constant integer, got {other:?}"
        ))),
    }
}

/// Resolves a surface type, enforcing the Profile v1 packing limits for maps.
pub(super) fn resolve_type(sym: &SymTab, ty: &TypeExpr, ctx: &str) -> Result<IrType, CompileError> {
    resolve_type_inner(sym, ty, ctx, false)
}

/// Resolves a `pure def` parameter or return type (allows unbounded `int`).
pub(super) fn resolve_pure_type(
    sym: &SymTab,
    ty: &TypeExpr,
    ctx: &str,
) -> Result<IrType, CompileError> {
    resolve_type_inner(sym, ty, ctx, true)
}

fn resolve_type_inner(
    sym: &SymTab,
    ty: &TypeExpr,
    ctx: &str,
    allow_unbounded_int: bool,
) -> Result<IrType, CompileError> {
    Ok(match ty {
        TypeExpr::Bool => IrType::Bool,
        TypeExpr::Region => IrType::Region,
        TypeExpr::Int => {
            if !allow_unbounded_int {
                return Err(CompileError::Check(format!(
                    "{ctx}: state/parameter requires bounded `int[lo..hi]` (bare `int` is only allowed in `pure def` signatures)"
                )));
            }
            IrType::IntRange {
                lo: i64::MIN,
                hi: i64::MAX,
            }
        }
        TypeExpr::IntRange { lo, hi } => {
            if lo > hi {
                return Err(CompileError::Check(format!(
                    "{ctx}: invalid int range [{lo}..{hi}]"
                )));
            }
            IrType::IntRange { lo: *lo, hi: *hi }
        }
        TypeExpr::IntRangeExpr { lo, hi } => {
            let lv = eval_const_int(sym, lo, ctx)?;
            let hv = eval_const_int(sym, hi, ctx)?;
            if lv > hv {
                return Err(CompileError::Check(format!(
                    "{ctx}: invalid int range [{lv}..{hv}]"
                )));
            }
            IrType::IntRange { lo: lv, hi: hv }
        }
        TypeExpr::Enum(en_name) => {
            let &eid = sym.enum_by_name.get(en_name).ok_or_else(|| {
                CompileError::Check(format!("{ctx}: unknown enum '{en_name}'"))
            })?;
            IrType::Enum(eid)
        }
        TypeExpr::Set(en_name) => {
            if en_name == "Region" || en_name == "region" {
                IrType::RegionSet
            } else {
                let &eid = sym.enum_by_name.get(en_name).ok_or_else(|| {
                    CompileError::Check(format!(
                        "{ctx}: unknown set element type '{en_name}' (expected enum name or `Region`)"
                    ))
                })?;
                IrType::Set(eid)
            }
        }
        TypeExpr::Map { key, value } => {
            let &kid = sym.enum_by_name.get(key).ok_or_else(|| {
                CompileError::Check(format!("{ctx}: map key '{key}' must be a declared enum"))
            })?;
            let vty = resolve_type_inner(sym, value, ctx, false)?;
            if matches!(
                vty,
                IrType::Set(_) | IrType::RegionSet | IrType::Map { .. } | IrType::List { .. }
            ) {
                return Err(CompileError::Check(format!(
                    "{ctx}: map values must be scalar (bool, int[lo..hi], enum, region)"
                )));
            }
            if let IrType::Enum(veid) = vty
                && sym.enums[veid as usize].symmetric
            {
                return Err(CompileError::Check(format!(
                    "{ctx}: map value type cannot be symmetric enum '{}' (breaks symmetry canonicalization; use symmetric enum as map key, set element, or list element)",
                    sym.enums[veid as usize].name
                )));
            }
            let keys = sym.enums[kid as usize].variants.len() as u128;
            let bits = keys * sym.entry_bits(&vty) as u128;
            if bits > 64 {
                return Err(CompileError::Check(format!(
                    "{ctx}: map<{key}, ..> needs {bits} bits but Profile v1 packs total maps into 64 bits"
                )));
            }
            IrType::Map {
                key: kid,
                value: Box::new(vty),
            }
        }
        TypeExpr::List { elem, max_len } => {
            let ety = resolve_type_inner(sym, elem, ctx, false)?;
            if matches!(
                ety,
                IrType::Set(_) | IrType::RegionSet | IrType::Map { .. } | IrType::List { .. }
            ) {
                return Err(CompileError::Check(format!(
                    "{ctx}: list elements must be scalar (bool, int[lo..hi], enum, region)"
                )));
            }
            let dom = sym.domain_size(&ety).ok_or_else(|| {
                CompileError::Check(format!(
                    "{ctx}: list element type {ety:?} must have finite scalar domain"
                ))
            })?;
            if dom > (u16::MAX as u128) + 1 {
                return Err(CompileError::Check(format!(
                    "{ctx}: list element domain size {dom} exceeds 65536"
                )));
            }
            let n = eval_const_int(sym, max_len, ctx)?;
            if n < 1 || n > MAX_LIST_LEN as i64 {
                return Err(CompileError::Check(format!(
                    "{ctx}: list capacity must be in 1..={MAX_LIST_LEN}, got {n}"
                )));
            }
            IrType::List {
                elem: Box::new(ety),
                max_len: n as u8,
            }
        }
    })
}

pub(super) fn eval_const_expr(
    sym: &SymTab,
    expr: &Expr,
    ctx: &str,
) -> Result<(Value, IrType), CompileError> {
    eval_const_expr_env(sym, expr, &[], ctx)
}

pub(super) fn eval_const_expr_env(
    sym: &SymTab,
    expr: &Expr,
    env: &[(String, Value, IrType)],
    ctx: &str,
) -> Result<(Value, IrType), CompileError> {
    match expr {
        Expr::Bool(b) => Ok((Value::Bool(*b), IrType::Bool)),
        Expr::Int(n) => Ok((Value::Int(*n), IrType::IntRange { lo: *n, hi: *n })),
        Expr::Ident(name) => {
            for (k, v, t) in env.iter().rev() {
                if k == name {
                    return Ok((*v, t.clone()));
                }
            }
            if let Some((v, t)) = sym.consts.get(name) {
                return Ok((*v, t.clone()));
            }
            if let Some(&rid) = sym.region_by_name.get(name) {
                return Ok((Value::Region(rid), IrType::Region));
            }
            if let Some(&(eid, vid)) = sym.variants.get(name) {
                return Ok((Value::Enum(vid), IrType::Enum(eid)));
            }
            Err(CompileError::Check(format!(
                "{ctx}: unknown constant identifier '{name}'"
            )))
        }
        Expr::SetLit(elems) => {
            if elems.is_empty() {
                return Err(CompileError::Check(format!(
                    "{ctx}: empty set literal in `const` has ambiguous enum type"
                )));
            }
            let mut eid_opt = None;
            let mut mask = BitSet256::EMPTY;
            for el in elems {
                let &(eid, vid) = sym.variants.get(el).ok_or_else(|| {
                    CompileError::Check(format!("{ctx}: unknown enum variant '{el}'"))
                })?;
                if let Some(prev) = eid_opt
                    && prev != eid
                {
                    return Err(CompileError::Check(format!(
                        "{ctx}: mixed enum variants in set constant"
                    )));
                }
                eid_opt = Some(eid);
                mask.set(vid as u32);
            }
            Ok((Value::Set(mask), IrType::Set(eid_opt.unwrap())))
        }
        Expr::Unary(op, inner) => {
            let (v, _) = eval_const_expr_env(sym, inner, env, ctx)?;
            match (op, v) {
                (UnaryOp::Not, Value::Bool(b)) => Ok((Value::Bool(!b), IrType::Bool)),
                (UnaryOp::Neg, Value::Int(n)) => {
                    let neg = n.checked_neg().ok_or_else(|| {
                        CompileError::Check(format!("{ctx}: constant negation overflow"))
                    })?;
                    Ok((Value::Int(neg), IrType::IntRange { lo: neg, hi: neg }))
                }
                (UnaryOp::Abs, Value::Int(n)) => {
                    let a = n.checked_abs().ok_or_else(|| {
                        CompileError::Check(format!("{ctx}: constant abs overflow"))
                    })?;
                    Ok((Value::Int(a), IrType::IntRange { lo: a, hi: a }))
                }
                _ => Err(CompileError::Check(format!(
                    "{ctx}: invalid unary op {op:?} on constant {v:?}"
                ))),
            }
        }
        Expr::Binary(op, lhs, rhs) => {
            let (lv, lt) = eval_const_expr_env(sym, lhs, env, ctx)?;
            let (rv, rt) = eval_const_expr_env(sym, rhs, env, ctx)?;
            match (op, lv, rv) {
                (BinaryOp::And, Value::Bool(a), Value::Bool(b)) => Ok((Value::Bool(a && b), IrType::Bool)),
                (BinaryOp::Or, Value::Bool(a), Value::Bool(b)) => Ok((Value::Bool(a || b), IrType::Bool)),
                (BinaryOp::Xor, Value::Bool(a), Value::Bool(b)) => Ok((Value::Bool(a ^ b), IrType::Bool)),
                (BinaryOp::Implies, Value::Bool(a), Value::Bool(b)) => Ok((Value::Bool(!a || b), IrType::Bool)),
                (BinaryOp::Iff, Value::Bool(a), Value::Bool(b)) => Ok((Value::Bool(a == b), IrType::Bool)),
                (BinaryOp::Eq, a, b) => Ok((Value::Bool(a == b), IrType::Bool)),
                (BinaryOp::Ne, a, b) => Ok((Value::Bool(a != b), IrType::Bool)),
                (BinaryOp::Lt, Value::Int(a), Value::Int(b)) => Ok((Value::Bool(a < b), IrType::Bool)),
                (BinaryOp::Le, Value::Int(a), Value::Int(b)) => Ok((Value::Bool(a <= b), IrType::Bool)),
                (BinaryOp::Gt, Value::Int(a), Value::Int(b)) => Ok((Value::Bool(a > b), IrType::Bool)),
                (BinaryOp::Ge, Value::Int(a), Value::Int(b)) => Ok((Value::Bool(a >= b), IrType::Bool)),
                (BinaryOp::Add, Value::Int(a), Value::Int(b)) => {
                    let s = a.checked_add(b).ok_or_else(|| CompileError::Check(format!("{ctx}: constant overflow")))?;
                    Ok((Value::Int(s), IrType::IntRange { lo: s, hi: s }))
                }
                (BinaryOp::Sub, Value::Int(a), Value::Int(b)) => {
                    let d = a.checked_sub(b).ok_or_else(|| CompileError::Check(format!("{ctx}: constant overflow")))?;
                    Ok((Value::Int(d), IrType::IntRange { lo: d, hi: d }))
                }
                (BinaryOp::Mul, Value::Int(a), Value::Int(b)) => {
                    let p = a.checked_mul(b).ok_or_else(|| CompileError::Check(format!("{ctx}: constant overflow")))?;
                    Ok((Value::Int(p), IrType::IntRange { lo: p, hi: p }))
                }
                (BinaryOp::Div, Value::Int(a), Value::Int(b)) => {
                    if b == 0 {
                        return Err(CompileError::Check(format!("{ctx}: division by zero in constant")));
                    }
                    let q = a.checked_div(b).ok_or_else(|| CompileError::Check(format!("{ctx}: constant overflow")))?;
                    Ok((Value::Int(q), IrType::IntRange { lo: q, hi: q }))
                }
                (BinaryOp::Rem, Value::Int(a), Value::Int(b)) => {
                    if b == 0 {
                        return Err(CompileError::Check(format!("{ctx}: remainder by zero in constant")));
                    }
                    let r = a.checked_rem(b).ok_or_else(|| CompileError::Check(format!("{ctx}: constant overflow")))?;
                    Ok((Value::Int(r), IrType::IntRange { lo: r, hi: r }))
                }
                (BinaryOp::Union, Value::Set(a), Value::Set(b)) if lt == rt => {
                    Ok((Value::Set(a.union(b)), lt))
                }
                (BinaryOp::Intersect, Value::Set(a), Value::Set(b)) if lt == rt => {
                    Ok((Value::Set(a.intersect(b)), lt))
                }
                (BinaryOp::Diff, Value::Set(a), Value::Set(b)) if lt == rt => {
                    Ok((Value::Set(a.diff(b)), lt))
                }
                _ => Err(CompileError::Check(format!(
                    "{ctx}: unsupported constant binary op {op:?}"
                ))),
            }
        }
        Expr::Call(name, args) => match name.as_str() {
            "abs" if args.len() == 1 => {
                let n = eval_const_expr_env(sym, &args[0], env, ctx)?;
                let Value::Int(x) = n.0 else {
                    return Err(CompileError::Check(format!("{ctx}: abs() expects integer")));
                };
                let a = x.checked_abs().ok_or_else(|| CompileError::Check(format!("{ctx}: abs overflow")))?;
                Ok((Value::Int(a), IrType::IntRange { lo: a, hi: a }))
            }
            "min" if args.len() == 2 => {
                let (Value::Int(a), _) = eval_const_expr_env(sym, &args[0], env, ctx)? else {
                    return Err(CompileError::Check(format!("{ctx}: min() expects integers")));
                };
                let (Value::Int(b), _) = eval_const_expr_env(sym, &args[1], env, ctx)? else {
                    return Err(CompileError::Check(format!("{ctx}: min() expects integers")));
                };
                let m = a.min(b);
                Ok((Value::Int(m), IrType::IntRange { lo: m, hi: m }))
            }
            "max" if args.len() == 2 => {
                let (Value::Int(a), _) = eval_const_expr_env(sym, &args[0], env, ctx)? else {
                    return Err(CompileError::Check(format!("{ctx}: max() expects integers")));
                };
                let (Value::Int(b), _) = eval_const_expr_env(sym, &args[1], env, ctx)? else {
                    return Err(CompileError::Check(format!("{ctx}: max() expects integers")));
                };
                let m = a.max(b);
                Ok((Value::Int(m), IrType::IntRange { lo: m, hi: m }))
            }
            "clamp" if args.len() == 3 => {
                let (Value::Int(x), _) = eval_const_expr_env(sym, &args[0], env, ctx)? else {
                    return Err(CompileError::Check(format!("{ctx}: clamp() expects integers")));
                };
                let (Value::Int(lo), _) = eval_const_expr_env(sym, &args[1], env, ctx)? else {
                    return Err(CompileError::Check(format!("{ctx}: clamp() expects integers")));
                };
                let (Value::Int(hi), _) = eval_const_expr_env(sym, &args[2], env, ctx)? else {
                    return Err(CompileError::Check(format!("{ctx}: clamp() expects integers")));
                };
                let c = v1::clamp_i64(x, lo, hi);
                Ok((Value::Int(c), IrType::IntRange { lo: c, hi: c }))
            }
            _ => Err(CompileError::Check(format!(
                "{ctx}: unsupported call '{name}()' in constant expression"
            ))),
        },
        Expr::If {
            cond,
            then_br,
            else_br,
        } => {
            let (Value::Bool(c), _) = eval_const_expr_env(sym, cond, env, ctx)? else {
                return Err(CompileError::Check(format!("{ctx}: constant `if` condition must be bool")));
            };
            if c {
                eval_const_expr_env(sym, then_br, env, ctx)
            } else {
                eval_const_expr_env(sym, else_br, env, ctx)
            }
        }
        Expr::Let { name, value, body } => {
            let (v, t) = eval_const_expr_env(sym, value, env, ctx)?;
            let mut next = env.to_vec();
            next.push((name.clone(), v, t));
            eval_const_expr_env(sym, body, &next, ctx)
        }
        _ => Err(CompileError::Check(format!(
            "{ctx}: expression {expr:?} is not a compile-time constant"
        ))),
    }
}

pub(super) fn register_and_check_pure_defs(sym: &mut SymTab, defs: &[PureDefDecl]) -> Result<(), CompileError> {
    const BUILTINS: &[&str] = &[
        "at", "visit_count", "can_reach", "adjacent", "reachable", "visited", "at_node",
        "enabled", "min", "max", "clamp", "abs", "card", "is_empty",
        "len", "head", "last", "tail", "pop", "nth", "append", "slice", "contains",
        "alive", "dead", "hostile", "captured", "present", "in_party",
    ];
    let mut idx_by_name = HashMap::new();
    let mut names = Vec::with_capacity(defs.len());
    for (i, d) in defs.iter().enumerate() {
        if BUILTINS.contains(&d.name.as_str()) {
            return Err(CompileError::Check(format!(
                "pure def '{}' shadows builtin function",
                d.name
            )));
        }
        if idx_by_name.insert(d.name.clone(), i).is_some() {
            return Err(CompileError::Check(format!(
                "duplicate pure def '{}'",
                d.name
            )));
        }
        let mut pnames = BTreeSet::new();
        for p in &d.params {
            if !pnames.insert(p.name.clone()) {
                return Err(CompileError::Check(format!(
                    "pure def '{}': duplicate parameter '{}'",
                    d.name, p.name
                )));
            }
        }
        names.push(d.name.clone());
        sym.pure_defs.insert(d.name.clone(), d.clone());
    }
    let mut edges = vec![Vec::new(); defs.len()];
    for (i, d) in defs.iter().enumerate() {
        let mut calls = BTreeSet::new();
        collect_ast_calls(&d.body, &mut calls);
        for c in calls {
            if let Some(&j) = idx_by_name.get(&c) {
                edges[i].push(j);
            }
        }
    }
    let _ = check_dag_order(&names, &edges, "pure def")?;
    Ok(())
}

pub(super) fn collect_do_calls(stmts: &[ActionStmt], out: &mut BTreeSet<String>) {
    for s in stmts {
        match s {
            ActionStmt::DoAction { name, .. } => {
                out.insert(name.clone());
            }
            ActionStmt::If {
                then_body,
                else_body,
                ..
            } => {
                collect_do_calls(then_body, out);
                collect_do_calls(else_body, out);
            }
            ActionStmt::Choose {
                body, else_body, ..
            }
            | ActionStmt::Sample {
                body, else_body, ..
            } => {
                collect_do_calls(body, out);
                if let Some(eb) = else_body {
                    collect_do_calls(eb, out);
                }
            }
            ActionStmt::Nondet { branches } | ActionStmt::MatchOutcome { arms: branches } => {
                for (_, b) in branches {
                    collect_do_calls(b, out);
                }
            }
            ActionStmt::Match {
                arms, default_body, ..
            } => {
                for (_, b) in arms {
                    collect_do_calls(b, out);
                }
                if let Some(d) = default_body {
                    collect_do_calls(d, out);
                }
            }
            _ => {}
        }
    }
}

pub(super) fn check_action_call_graph_acyclic(actions: &[ActionDecl]) -> Result<(), CompileError> {
    let mut idx_by_name = HashMap::new();
    let mut names = Vec::with_capacity(actions.len());
    for (i, a) in actions.iter().enumerate() {
        idx_by_name.insert(a.name.clone(), i);
        names.push(a.name.clone());
    }
    let mut edges = vec![Vec::new(); actions.len()];
    for (i, a) in actions.iter().enumerate() {
        let mut calls = BTreeSet::new();
        collect_do_calls(&a.body, &mut calls);
        for c in calls {
            if let Some(&j) = idx_by_name.get(&c) {
                edges[i].push(j);
            }
        }
    }
    let _ = check_dag_order(&names, &edges, "action `do`")?;
    Ok(())
}

pub(super) fn ir_expr_reads_var_mask(expr: &IrExpr) -> BitSet256 {
    let mut mask = BitSet256::EMPTY;
    expr.visit_preorder(|node| match node {
        IrExpr::Var(id) | IrExpr::PrimedVar(id) | IrExpr::OldVar(id) => {
            mask.set(*id as u32);
        }
        IrExpr::At(_)
        | IrExpr::CanReach(_)
        | IrExpr::Adjacent(_, _)
        | IrExpr::Reachable(_, _)
        | IrExpr::Enabled(_) => {
            mask = BitSet256::ALL;
        }
        _ => {}
    });
    mask
}

pub(super) fn ast_expr_uses_old(expr: &Expr) -> bool {
    match expr {
        Expr::OldIdent(_) => true,
        Expr::Unary(_, a) => ast_expr_uses_old(a),
        Expr::Binary(_, a, b) | Expr::Index(a, b) => ast_expr_uses_old(a) || ast_expr_uses_old(b),
        Expr::Call(_, args) => args.iter().any(ast_expr_uses_old),
        Expr::Quantifier { domain, body, .. } => {
            quant_domain_uses_old(domain) || ast_expr_uses_old(body)
        }
        Expr::SetFilter { set, pred, .. } => ast_expr_uses_old(set) || ast_expr_uses_old(pred),
        Expr::Sum { domain, body, .. } => {
            quant_domain_uses_old(domain) || ast_expr_uses_old(body)
        }
        Expr::Fold {
            domain, init, body, ..
        } => quant_domain_uses_old(domain) || ast_expr_uses_old(init) || ast_expr_uses_old(body),
        Expr::ChooseOne {
            domain,
            pred,
            default,
            ..
        } => {
            quant_domain_uses_old(domain)
                || ast_expr_uses_old(pred)
                || ast_expr_uses_old(default)
        }
        Expr::If {
            cond,
            then_br,
            else_br,
        }
        | Expr::MapUpdate {
            map: cond,
            key: then_br,
            value: else_br,
        } => ast_expr_uses_old(cond) || ast_expr_uses_old(then_br) || ast_expr_uses_old(else_br),
        Expr::MapLit(entries) => entries.iter().any(|(_, e)| ast_expr_uses_old(e)),
        Expr::Match { scrutinee, arms } => {
            ast_expr_uses_old(scrutinee) || arms.iter().any(|(_, b)| ast_expr_uses_old(b))
        }
        Expr::MatchTuple {
            scrutinees,
            arms,
            default,
        } => {
            scrutinees.iter().any(ast_expr_uses_old)
                || arms.iter().any(|(_, b)| ast_expr_uses_old(b))
                || default.as_deref().is_some_and(ast_expr_uses_old)
        }
        Expr::Let { value, body, .. } => ast_expr_uses_old(value) || ast_expr_uses_old(body),
        Expr::FieldAccess(base, _) => ast_expr_uses_old(base),
        Expr::RecordLit { fields, .. } => fields.iter().any(|(_, e)| ast_expr_uses_old(e)),
        Expr::RecordUpdate { base, updates } => {
            ast_expr_uses_old(base) || updates.iter().any(|(_, e)| ast_expr_uses_old(e))
        }
        Expr::ListLit(elems) => elems.iter().any(ast_expr_uses_old),
        Expr::InWindow { slot, start, end } => {
            ast_expr_uses_old(slot) || ast_expr_uses_old(start) || ast_expr_uses_old(end)
        }
        _ => false,
    }
}

fn tag_loc_prefix(t: &TagDecl) -> String {
    match (&t.source_file, t.line) {
        (Some(f), l) if l > 0 => format!("{f}:{l}: "),
        (Some(f), _) => format!("{f}: "),
        (None, l) if l > 0 => format!("line {l}: "),
        (None, _) => String::new(),
    }
}

fn collect_free_quant_domain(
    sym: &SymTab,
    domain: &QuantDomain,
    bound: &mut Vec<String>,
    out: &mut BTreeSet<String>,
) {
    match domain {
        QuantDomain::Expr(e) => collect_free_idents(sym, e, bound, out),
        QuantDomain::IntRange { lo, hi } => {
            collect_free_idents(sym, lo, bound, out);
            collect_free_idents(sym, hi, bound, out);
        }
    }
}

/// Collects free identifier occurrences in `expr`, respecting `let` / quantifier / `sum` / `fold` / `choose_one` shadowing,
/// and recursing into acyclic `pure def` bodies so indirect `tag -> pure def -> tag` dependencies and cycles are caught.
fn collect_free_idents(
    sym: &SymTab,
    expr: &Expr,
    bound: &mut Vec<String>,
    out: &mut BTreeSet<String>,
) {
    match expr {
        Expr::Ident(s) => {
            if !bound.iter().any(|b| b == s) {
                out.insert(s.clone());
            }
        }
        Expr::Unary(_, a) => collect_free_idents(sym, a, bound, out),
        Expr::Binary(_, a, b) | Expr::Index(a, b) => {
            collect_free_idents(sym, a, bound, out);
            collect_free_idents(sym, b, bound, out);
        }
        Expr::Call(name, args) => {
            for a in args {
                collect_free_idents(sym, a, bound, out);
            }
            if let Some(pd) = sym.pure_defs.get(name) {
                let saved_len = bound.len();
                for p in &pd.params {
                    bound.push(p.name.clone());
                }
                collect_free_idents(sym, &pd.body, bound, out);
                bound.truncate(saved_len);
            }
        }
        Expr::Quantifier {
            var, domain, body, ..
        }
        | Expr::Sum {
            var, domain, body, ..
        } => {
            collect_free_quant_domain(sym, domain, bound, out);
            bound.push(var.clone());
            collect_free_idents(sym, body, bound, out);
            bound.pop();
        }
        Expr::SetFilter { var, set, pred } => {
            collect_free_idents(sym, set, bound, out);
            bound.push(var.clone());
            collect_free_idents(sym, pred, bound, out);
            bound.pop();
        }
        Expr::Fold {
            acc_var,
            elem_var,
            domain,
            init,
            body,
        } => {
            collect_free_quant_domain(sym, domain, bound, out);
            collect_free_idents(sym, init, bound, out);
            bound.push(acc_var.clone());
            bound.push(elem_var.clone());
            collect_free_idents(sym, body, bound, out);
            bound.pop();
            bound.pop();
        }
        Expr::ChooseOne {
            var,
            domain,
            pred,
            default,
        } => {
            collect_free_quant_domain(sym, domain, bound, out);
            bound.push(var.clone());
            collect_free_idents(sym, pred, bound, out);
            bound.pop();
            collect_free_idents(sym, default, bound, out);
        }
        Expr::If {
            cond,
            then_br,
            else_br,
        }
        | Expr::MapUpdate {
            map: cond,
            key: then_br,
            value: else_br,
        } => {
            collect_free_idents(sym, cond, bound, out);
            collect_free_idents(sym, then_br, bound, out);
            collect_free_idents(sym, else_br, bound, out);
        }
        Expr::MapLit(entries) => {
            for (_, e) in entries {
                collect_free_idents(sym, e, bound, out);
            }
        }
        Expr::Match { scrutinee, arms } => {
            collect_free_idents(sym, scrutinee, bound, out);
            for (_, b) in arms {
                collect_free_idents(sym, b, bound, out);
            }
        }
        Expr::MatchTuple {
            scrutinees,
            arms,
            default,
        } => {
            for s in scrutinees {
                collect_free_idents(sym, s, bound, out);
            }
            for (_, b) in arms {
                collect_free_idents(sym, b, bound, out);
            }
            if let Some(d) = default {
                collect_free_idents(sym, d, bound, out);
            }
        }
        Expr::Let { name, value, body } => {
            collect_free_idents(sym, value, bound, out);
            bound.push(name.clone());
            collect_free_idents(sym, body, bound, out);
            bound.pop();
        }
        Expr::FieldAccess(base, _) => collect_free_idents(sym, base, bound, out),
        Expr::RecordLit { fields, .. } => {
            for (_, e) in fields {
                collect_free_idents(sym, e, bound, out);
            }
        }
        Expr::RecordUpdate { base, updates } => {
            collect_free_idents(sym, base, bound, out);
            for (_, e) in updates {
                collect_free_idents(sym, e, bound, out);
            }
        }
        Expr::ListLit(elems) => {
            for e in elems {
                collect_free_idents(sym, e, bound, out);
            }
        }
        Expr::InWindow { slot, start, end } => {
            collect_free_idents(sym, slot, bound, out);
            collect_free_idents(sym, start, bound, out);
            collect_free_idents(sym, end, bound, out);
        }
        _ => {}
    }
}

/// Validates and lowers `tag Name = <bool_expr>;` declarations in topological DAG order.
///
/// Enforces Hard-Core Invariants I-Tag1 (zero state bits allocated) and I-Tag2 (acyclic DAG,
/// no name collisions, strictly boolean type, no primed/`old` variables).
pub(super) fn resolve_tags(sym: &mut SymTab, tags: &[TagDecl]) -> Result<(), CompileError> {
    if tags.is_empty() {
        return Ok(());
    }
    let mut idx_by_name = HashMap::with_capacity(tags.len());
    let mut names = Vec::with_capacity(tags.len());
    for (i, t) in tags.iter().enumerate() {
        let loc = tag_loc_prefix(t);
        if t.name == "in_dialogue" {
            return Err(CompileError::Check(format!(
                "{loc}tag name 'in_dialogue' collides with built-in predicate"
            )));
        }
        if idx_by_name.insert(t.name.clone(), i).is_some() {
            return Err(CompileError::Check(format!(
                "{loc}duplicate tag declaration '{}'",
                t.name
            )));
        }
        if sym.var_by_name.contains_key(&t.name) || sym.record_vars.contains_key(&t.name) {
            return Err(CompileError::Check(format!(
                "{loc}tag '{}' collides with state variable of the same name",
                t.name
            )));
        }
        if sym.consts.contains_key(&t.name) {
            return Err(CompileError::Check(format!(
                "{loc}tag '{}' collides with const declaration of the same name",
                t.name
            )));
        }
        if sym.region_by_name.contains_key(&t.name) {
            return Err(CompileError::Check(format!(
                "{loc}tag '{}' collides with region of the same name",
                t.name
            )));
        }
        if sym.variants.contains_key(&t.name) {
            return Err(CompileError::Check(format!(
                "{loc}tag '{}' collides with enum variant of the same name",
                t.name
            )));
        }
        if sym.enum_by_name.contains_key(&t.name)
            || sym.records.contains_key(&t.name)
            || sym.pure_defs.contains_key(&t.name)
        {
            return Err(CompileError::Check(format!(
                "{loc}tag '{}' collides with existing type or pure def of the same name",
                t.name
            )));
        }
        names.push(t.name.clone());
    }

    let mut edges = vec![Vec::new(); tags.len()];
    for (i, t) in tags.iter().enumerate() {
        let mut refs = BTreeSet::new();
        let mut bound = Vec::new();
        collect_free_idents(sym, &t.expr, &mut bound, &mut refs);
        for r in refs {
            if let Some(&j) = idx_by_name.get(&r) {
                edges[i].push(j);
            }
        }
    }
    let topo = check_dag_order(&names, &edges, "tag")?;

    // Pre-allocate slots in declaration order so IrTag::id == declaration index.
    let mut lowered: Vec<Option<IrTag>> = vec![None; tags.len()];
    sym.tags = (0..tags.len())
        .map(|i| IrTag {
            id: i as u16,
            name: tags[i].name.clone(),
            expr: IrExpr::Const(Value::Bool(false)),
            read_vars: BitSet256::EMPTY,
            snapshot_compatible: true,
            line: tags[i].line,
            source_file: tags[i].source_file.clone(),
        })
        .collect();
    sym.tag_transitive_deps = vec![Vec::new(); tags.len()];

    let plain_ctx = ExprCtx {
        allow_primed: false,
        allow_old: false,
        quant_env: &[],
        locals: NO_LOCALS,
        let_env: NO_LETS,
        record_lets: NO_RECORD_LETS,
    };

    for i in topo {
        let t = &tags[i];
        let loc = tag_loc_prefix(t);
        sym.active_tag_refs.borrow_mut().clear();
        let (ir_expr, ty) = lower_expr(sym, &t.expr, plain_ctx).map_err(|e| {
            CompileError::Check(format!("{loc}tag '{}': {}", t.name, e.to_string().trim_start_matches("compile error: ")))
        })?;
        if ty != IrType::Bool {
            return Err(CompileError::Check(format!(
                "{loc}tag '{}' must evaluate to bool, got {ty:?}",
                t.name
            )));
        }
        let mut deps: BTreeSet<u16> = sym.active_tag_refs.borrow().iter().copied().collect();
        deps.insert(i as u16);
        let ir_tag = IrTag {
            id: i as u16,
            name: t.name.clone(),
            read_vars: ir_expr.read_var_mask(),
            snapshot_compatible: ir_expr.is_snapshot_compatible(),
            expr: ir_expr,
            line: t.line,
            source_file: t.source_file.clone(),
        };
        sym.tags[i] = ir_tag.clone();
        sym.tag_transitive_deps[i] = deps.into_iter().collect();
        sym.tag_by_name.insert(t.name.clone(), i as u16);
        lowered[i] = Some(ir_tag);
    }
    sym.active_tag_refs.borrow_mut().clear();
    sym.tags = lowered
        .into_iter()
        .map(|opt| opt.expect("every tag lowered in topological order"))
        .collect();
    Ok(())
}
