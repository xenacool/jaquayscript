//! World/host action execution, sampling without replacement, and frame checking.

use super::*;
use crate::bitset::BitSet256;
use crate::error::RuntimeError;
use crate::{ir_program::*, ir_stmts::*, ir_values::*};
use jaquay_kernel::{self, v1};
use jaquay_lang::AssignOp;

/// Visits every concrete argument tuple of `action_id` in canonical lexicographic order without
/// heap allocations for 0- and 1-parameter actions. Stops early if `f` returns `false`.
pub(super) fn for_each_action_arg_tuple(
    prog: &CompiledProgram,
    action_id: u16,
    mut f: impl FnMut(&[Value]) -> bool,
) {
    let params = &prog.actions[action_id as usize].params;
    match params.len() {
        0 => {
            let _ = f(&[]);
        }
        1 => {
            let _ = for_each_param_value(prog, &params[0].ty, |v| f(&[v]));
        }
        n => {
            let mut buf = Vec::with_capacity(n);
            fn rec(
                prog: &CompiledProgram,
                params: &[IrParam],
                idx: usize,
                buf: &mut Vec<Value>,
                f: &mut impl FnMut(&[Value]) -> bool,
            ) -> bool {
                if idx == params.len() {
                    return f(buf);
                }
                for_each_param_value(prog, &params[idx].ty, |v| {
                    buf.push(v);
                    let cont = rec(prog, params, idx + 1, buf, f);
                    buf.pop();
                    cont
                })
            }
            let _ = rec(prog, params, 0, &mut buf, &mut f);
        }
    }
}

pub(super) fn for_each_param_value(
    prog: &CompiledProgram,
    ty: &IrType,
    mut f: impl FnMut(Value) -> bool,
) -> bool {
    match ty {
        IrType::Bool => f(Value::Bool(false)) && f(Value::Bool(true)),
        IrType::Enum(eid) => {
            let n = prog.enums[*eid as usize].variants.len();
            for v in 0..n {
                if !f(Value::Enum(v as u16)) {
                    return false;
                }
            }
            true
        }
        IrType::Region => {
            let n = prog.regions.len();
            for r in 0..n {
                if !f(Value::Region(r as u16)) {
                    return false;
                }
            }
            true
        }
        IrType::IntRange { lo, hi } if (*hi as i128) - (*lo as i128) < 64 => {
            for v in *lo..=*hi {
                if !f(Value::Int(v)) {
                    return false;
                }
            }
            true
        }
        _ => true,
    }
}

/// Computes the diff bitmask of variables that changed between `pre` and `post`,
/// then verifies Hard-Core Invariant I3 via `BitSet256::frame_preserved` (wordwise `v1::frame_preserved`).
pub fn check_var_frame(pre: &[Value], post: &[Value], allowed_mask: BitSet256) -> bool {
    let mut changed_mask = BitSet256::EMPTY;
    for (i, (a, b)) in pre.iter().zip(post.iter()).enumerate() {
        if a != b {
            changed_mask.set(i as u32);
        }
    }
    BitSet256::frame_preserved(BitSet256::EMPTY, changed_mask, allowed_mask)
}

pub(super) fn map_bounds_violation(var: &str, value_ty: &IrType, v: Value) -> RuntimeViolation {
    RuntimeViolation::BoundsOverflow {
        var: var.into(),
        detail: format!("map entry {v:?} outside value type {value_ty:?}"),
    }
}

/// Computes the new value of a slot of type `ty` under `cur op= rhs` (kernel-checked bounds).
pub(super) fn combine_assign(
    ty: &IrType,
    name: &str,
    op: AssignOp,
    cur: Value,
    rhs: Value,
) -> Result<Value, RuntimeViolation> {
    Ok(match (ty, op, cur, rhs) {
        (IrType::IntRange { lo, hi }, AssignOp::Assign, _, Value::Int(v)) => {
            if !v1::in_bounds(v, *lo, *hi) {
                return Err(RuntimeViolation::BoundsOverflow {
                    var: name.into(),
                    detail: format!("assigned {v} outside [{lo}..{hi}]"),
                });
            }
            Value::Int(v)
        }
        (IrType::IntRange { lo, hi }, AssignOp::AddAssign, Value::Int(a), Value::Int(b)) => {
            let sum = jaquay_kernel::checked_add_bounded(a, b, *lo, *hi).ok_or_else(|| {
                RuntimeViolation::BoundsOverflow {
                    var: name.into(),
                    detail: format!("{a} + {b} outside [{lo}..{hi}]"),
                }
            })?;
            Value::Int(sum)
        }
        (IrType::IntRange { lo, hi }, AssignOp::SubAssign, Value::Int(a), Value::Int(b)) => {
            let diff = jaquay_kernel::checked_sub_bounded(a, b, *lo, *hi).ok_or_else(|| {
                RuntimeViolation::BoundsOverflow {
                    var: name.into(),
                    detail: format!("{a} - {b} outside [{lo}..{hi}]"),
                }
            })?;
            Value::Int(diff)
        }
        (IrType::IntRange { lo, hi }, AssignOp::SatAddAssign, Value::Int(a), Value::Int(b)) => {
            Value::Int(v1::sat_add_bounded(a, b, *lo, *hi))
        }
        (IrType::IntRange { lo, hi }, AssignOp::SatSubAssign, Value::Int(a), Value::Int(b)) => {
            Value::Int(v1::sat_sub_bounded(a, b, *lo, *hi))
        }
        (IrType::List { max_len, .. }, AssignOp::Assign, _, Value::List { len, elems }) => {
            if len > *max_len {
                return Err(RuntimeViolation::BoundsOverflow {
                    var: name.into(),
                    detail: format!("assigned list length {len} exceeds capacity {max_len}"),
                });
            }
            Value::List { len, elems }
        }
        (_, AssignOp::Assign, _, v) => v,
        _ => unreachable!("type-checked assignment"),
    })
}

pub(super) fn apply_var_assign(
    prog: &CompiledProgram,
    state: &mut WorldState,
    var_id: u16,
    op: AssignOp,
    expr: &IrExpr,
    old_vars: Option<&[Value]>,
    locals: &[Value],
) -> Result<(), RuntimeViolation> {
    let ctx = EvalCtx {
        prog,
        state,
        post_state: None,
        old_vars,
        quant_bindings: &[],
        locals,
    };
    let rhs = eval_expr(expr, ctx)?;
    let var = &prog.vars[var_id as usize];
    let cur = state.vars[var_id as usize];
    let next_val = combine_assign(&var.ty, &var.name, op, cur, rhs)?;
    state.vars.set(var_id as usize, next_val);
    Ok(())
}

/// `m[k] op= expr` on a total map variable.
#[allow(clippy::too_many_arguments)]
pub(super) fn apply_index_assign(
    prog: &CompiledProgram,
    state: &mut WorldState,
    var_id: u16,
    key: &IrExpr,
    op: AssignOp,
    expr: &IrExpr,
    old_vars: Option<&[Value]>,
    locals: &[Value],
) -> Result<(), RuntimeViolation> {
    let ctx = EvalCtx {
        prog,
        state,
        post_state: None,
        old_vars,
        quant_bindings: &[],
        locals,
    };
    let k = eval_expr(key, ctx)?;
    let rhs = eval_expr(expr, ctx)?;
    let var = &prog.vars[var_id as usize];
    match (&var.ty, state.vars[var_id as usize], k) {
        (IrType::Map { value, .. }, Value::Map(packed), Value::Enum(k)) => {
            let cur = prog.map_get(value, packed, k);
            let name = format!(
                "{}[{}]",
                var.name,
                prog.format_value(&IrType::Enum(map_key(&var.ty)), Value::Enum(k))
            );
            let next = combine_assign(value, &name, op, cur, rhs)?;
            let packed2 = prog
                .map_set(value, packed, k, next)
                .ok_or_else(|| map_bounds_violation(&name, value, next))?;
            state.vars.set(var_id as usize, Value::Map(packed2));
            Ok(())
        }
        (IrType::List { elem, .. }, Value::List { len, mut elems }, Value::Int(idx)) => {
            if idx < 0 || idx >= len as i64 {
                return Err(RuntimeViolation::BoundsOverflow {
                    var: format!("{}[{idx}]", var.name),
                    detail: format!("list index {idx} out of bounds for length {len}"),
                });
            }
            let cur = prog.list_decode_elem(elem, elems[idx as usize]);
            let name = format!("{}[{idx}]", var.name);
            let next = combine_assign(elem, &name, op, cur, rhs)?;
            let raw = prog.list_encode_elem(elem, next).ok_or_else(|| {
                RuntimeViolation::BoundsOverflow {
                    var: name,
                    detail: format!("list element {next:?} outside element type {elem:?}"),
                }
            })?;
            elems[idx as usize] = raw;
            state.vars.set(var_id as usize, Value::List { len, elems });
            Ok(())
        }
        _ => unreachable!("type-checked map/list index assignment"),
    }
}

pub(super) fn map_key(ty: &IrType) -> u16 {
    match ty {
        IrType::Map { key, .. } => *key,
        _ => 0,
    }
}

/// One outcome (nondeterministic branch) of executing an action body.
pub(super) struct ActionBranch {
    pub(super) branch: Option<String>,
    pub(super) picks: Vec<(u16, u16)>,
    pub(super) state: WorldState,
    pub(super) events: Vec<String>,
    pub(super) effects: Vec<EmittedEffect>,
    pub(super) match_arms_hit: Vec<(u16, u16)>,
    pub(super) violation: Option<RuntimeViolation>,
}

impl ActionBranch {
    /// Moves `self` without cloning when `is_last` is true; otherwise clones for an intermediate branch.
    fn fork(&mut self, is_last: bool, branch_override: Option<String>) -> Self {
        if is_last {
            Self {
                branch: branch_override.or_else(|| self.branch.take()),
                picks: std::mem::take(&mut self.picks),
                state: std::mem::replace(
                    &mut self.state,
                    WorldState {
                        vars: StateVars::empty(),
                        visited_nodes: BitSet256::EMPTY,
                        once_choices: BitSet256::EMPTY,
                        dialogue: None,
                        visit_counts: Vec::new(),
                        check_locks: Vec::new(),
                    },
                ),
                events: std::mem::take(&mut self.events),
                effects: std::mem::take(&mut self.effects),
                match_arms_hit: std::mem::take(&mut self.match_arms_hit),
                violation: self.violation.take(),
            }
        } else {
            Self {
                branch: branch_override.or_else(|| self.branch.clone()),
                picks: self.picks.clone(),
                state: self.state.clone(),
                events: self.events.clone(),
                effects: self.effects.clone(),
                match_arms_hit: self.match_arms_hit.clone(),
                violation: None,
            }
        }
    }
}

pub(super) fn ctx_with<'a>(
    prog: &'a CompiledProgram,
    state: &'a WorldState,
    old_vars: Option<&'a [Value]>,
    locals: &'a [Value],
) -> EvalCtx<'a> {
    EvalCtx {
        prog,
        state,
        post_state: None,
        old_vars,
        quant_bindings: &[],
        locals,
    }
}


/// Runs an (enabled) action body for concrete `args`, then checks the frame (I3) and `ensures`.
pub(super) fn run_action(
    prog: &CompiledProgram,
    state: &WorldState,
    act: &IrAction,
    args: &[Value],
    filter_outcome: Option<&str>,
    collect_output: bool,
) -> Vec<ActionBranch> {
    let mut branches =
        exec_action_stmts(prog, state, &act.body, filter_outcome, args, collect_output);
    for b in &mut branches {
        if b.violation.is_none() && !check_var_frame(&state.vars, &b.state.vars, act.modifies_mask)
        {
            // Hard-Core Invariant I3: verify frame mask via jaquay-kernel
            b.violation = Some(RuntimeViolation::FrameViolation {
                context: format!("action '{}'", act.name),
            });
        }
        if b.violation.is_none()
            && let Some(ens) = &act.ensures
        {
            let ectx = EvalCtx {
                prog,
                state: &b.state,
                post_state: Some(&b.state),
                old_vars: Some(&state.vars),
                quant_bindings: &[],
                locals: args,
            };
            match eval_bool_inner(ens, ectx, None) {
                Ok(true) => {}
                Ok(false) => {
                    b.violation = Some(RuntimeViolation::EnsuresFailed {
                        context: format!("action '{}'", act.name),
                    });
                }
                Err(v) => b.violation = Some(v),
            }
        }
    }
    branches
}


/// Executes a specific single (parameterless) action (used by Dafny-style host runtime
/// integration, e.g., when the game engine returns a concrete `Outcome` variant).
pub fn execute_specific_action(
    prog: &CompiledProgram,
    state: &WorldState,
    action_id: u16,
    outcome_variant: Option<&str>,
) -> Result<StepOutput, RuntimeError> {
    execute_specific_action_with_args(prog, state, action_id, &[], outcome_variant)
}

/// Executes action `action_id` with concrete parameter values `args`.
///
/// `choose` statements are resolved deterministically to their first witness (lowest
/// variant id) — a refinement of the nondeterministic spec the model checker verified
/// over *every* witness.
pub fn execute_specific_action_with_args(
    prog: &CompiledProgram,
    state: &WorldState,
    action_id: u16,
    args: &[Value],
    outcome_variant: Option<&str>,
) -> Result<StepOutput, RuntimeError> {
    let branches = validate_and_run_specific_action(prog, state, action_id, args, outcome_variant)?;
    let b = branches.into_iter().next().unwrap();
    Ok(StepOutput {
        next_state: b.state,
        label: TransitionLabel::Action {
            action_id,
            branch: b.branch,
            args: args.to_vec(),
            picks: b.picks,
        },
        emitted_events: b.events,
        emitted_effects: b.effects,
        dialogue_lines: Vec::new(),
        violation: b.violation,
    })
}

/// Validates action preconditions and returns all enabled branches for `(action_id, args, outcome)`.
pub(super) fn validate_and_run_specific_action(
    prog: &CompiledProgram,
    state: &WorldState,
    action_id: u16,
    args: &[Value],
    outcome_variant: Option<&str>,
) -> Result<Vec<ActionBranch>, RuntimeError> {
    if let Some(reason) = explain_blocked_action(prog, state, action_id, args) {
        let action = prog
            .actions
            .get(action_id as usize)
            .map(|a| a.name.clone())
            .unwrap_or_else(|| format!("action#{action_id}"));
        return Err(RuntimeError::ActionBlocked { action, reason });
    }
    let act = &prog.actions[action_id as usize];
    let branches = run_action(prog, state, act, args, outcome_variant, true);
    if branches.is_empty() {
        return Err(RuntimeError::NoMatchingOutcome {
            action: act.name.clone(),
        });
    }
    Ok(branches)
}

/// Executes action `action_id` selecting the exact `choose`/`sample` witness sequence `expected_picks`
/// (fails closed if any requested pick is not currently valid, e.g., already removed from the pool).
pub fn execute_specific_action_with_picks(
    prog: &CompiledProgram,
    state: &WorldState,
    action_id: u16,
    args: &[Value],
    outcome_variant: Option<&str>,
    expected_picks: &[(u16, u16)],
) -> Result<StepOutput, RuntimeError> {
    let branches = validate_and_run_specific_action(prog, state, action_id, args, outcome_variant)?;
    let b = if expected_picks.is_empty() {
        branches.into_iter().next().unwrap()
    } else {
        branches
            .into_iter()
            .find(|br| br.picks.as_slice() == expected_picks)
            .ok_or_else(|| RuntimeError::InvalidPick {
                action: prog.actions[action_id as usize].name.clone(),
                expected_picks: expected_picks.to_vec(),
            })?
    };
    Ok(StepOutput {
        next_state: b.state,
        label: TransitionLabel::Action {
            action_id,
            branch: b.branch,
            args: args.to_vec(),
            picks: b.picks,
        },
        emitted_events: b.events,
        emitted_effects: b.effects,
        dialogue_lines: Vec::new(),
        violation: b.violation,
    })
}

/// Deterministic SplitMix64 step for zero-dependency runtime uniform sampling over verified branches.
#[inline]
pub(super) fn splitmix64_next(state: &mut u64) -> u64 {
    *state = state.wrapping_add(0x9e37_79b9_7f4a_7c15);
    let mut z = *state;
    z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
    z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
    z ^ (z >> 31)
}

/// Executes action `action_id`, uniformly sampling one of the verified enabled branches (e.g.,
/// sampling without replacement from a `sample ... from pool` action) using `rng_state`.
/// Every returned transition is guaranteed to be in `step_all_enabled`.
pub fn execute_specific_action_sampled(
    prog: &CompiledProgram,
    state: &WorldState,
    action_id: u16,
    args: &[Value],
    outcome_variant: Option<&str>,
    rng_state: &mut u64,
) -> Result<StepOutput, RuntimeError> {
    let mut branches =
        validate_and_run_specific_action(prog, state, action_id, args, outcome_variant)?;
    let idx = if branches.len() == 1 {
        0
    } else {
        (splitmix64_next(rng_state) as usize) % branches.len()
    };
    let b = branches.swap_remove(idx);
    Ok(StepOutput {
        next_state: b.state,
        label: TransitionLabel::Action {
            action_id,
            branch: b.branch,
            args: args.to_vec(),
            picks: b.picks,
        },
        emitted_events: b.events,
        emitted_effects: b.effects,
        dialogue_lines: Vec::new(),
        violation: b.violation,
    })
}

/// Returns the valid `(enum_id, variant_id)` witness sequences enabled for an action in `state`.
pub fn available_action_picks(
    prog: &CompiledProgram,
    state: &WorldState,
    action_id: u16,
    args: &[Value],
    outcome_variant: Option<&str>,
) -> Result<Vec<Vec<(u16, u16)>>, RuntimeError> {
    let branches = validate_and_run_specific_action(prog, state, action_id, args, outcome_variant)?;
    Ok(branches.into_iter().map(|b| b.picks).collect())
}

pub(super) fn exec_action_stmts(
    prog: &CompiledProgram,
    initial: &WorldState,
    stmts: &[IrActionStmt],
    filter_outcome: Option<&str>,
    locals: &[Value],
    collect_output: bool,
) -> Vec<ActionBranch> {
    let mut out = Vec::with_capacity(1);
    let init_branch = ActionBranch {
        branch: None,
        picks: Vec::new(),
        state: initial.clone(),
        events: Vec::new(),
        effects: Vec::new(),
        match_arms_hit: Vec::new(),
        violation: None,
    };
    exec_action_stmts_onto(
        prog,
        &initial.vars,
        stmts,
        filter_outcome,
        locals,
        collect_output,
        init_branch,
        &mut out,
    );
    out
}

#[allow(clippy::too_many_arguments)]
pub(super) fn exec_action_stmts_onto(
    prog: &CompiledProgram,
    old_vars: &[Value],
    stmts: &[IrActionStmt],
    filter_outcome: Option<&str>,
    locals: &[Value],
    collect_output: bool,
    mut cur: ActionBranch,
    out: &mut Vec<ActionBranch>,
) {
    for (idx, stmt) in stmts.iter().enumerate() {
        if cur.violation.is_some() {
            out.push(cur);
            return;
        }
        let rest = &stmts[idx + 1..];
        match stmt {
            IrActionStmt::Assign { var_id, op, expr } => {
                if let Err(v) = apply_var_assign(
                    prog,
                    &mut cur.state,
                    *var_id,
                    *op,
                    expr,
                    Some(old_vars),
                    locals,
                ) {
                    cur.violation = Some(v);
                }
            }
            IrActionStmt::AssignIndex {
                var_id,
                key,
                op,
                expr,
            } => {
                if let Err(v) = apply_index_assign(
                    prog,
                    &mut cur.state,
                    *var_id,
                    key,
                    *op,
                    expr,
                    Some(old_vars),
                    locals,
                ) {
                    cur.violation = Some(v);
                }
            }
            IrActionStmt::If {
                cond,
                then_body,
                else_body,
            } => {
                let c = eval_bool_inner(cond, ctx_with(prog, &cur.state, Some(old_vars), locals), None);
                match c {
                    Ok(taken) => {
                        let body = if taken { then_body } else { else_body };
                        if rest.is_empty() {
                            exec_action_stmts_onto(
                                prog,
                                old_vars,
                                body,
                                filter_outcome,
                                locals,
                                collect_output,
                                cur,
                                out,
                            );
                            return;
                        }
                        let mut mid = Vec::with_capacity(1);
                        exec_action_stmts_onto(
                            prog,
                            old_vars,
                            body,
                            filter_outcome,
                            locals,
                            collect_output,
                            cur,
                            &mut mid,
                        );
                        for b in mid {
                            exec_action_stmts_onto(
                                prog,
                                old_vars,
                                rest,
                                filter_outcome,
                                locals,
                                collect_output,
                                b,
                                out,
                            );
                        }
                        return;
                    }
                    Err(v) => {
                        cur.violation = Some(v);
                    }
                }
            }
            IrActionStmt::Choose {
                var: _,
                enum_id,
                is_region,
                cond,
                body,
                else_body,
            } => {
                let n = if *is_region {
                    prog.regions.len()
                } else {
                    prog.enums[*enum_id as usize].variants.len()
                };
                let mut witnesses = Vec::new();
                let mut cond_err = None;
                let mut inner = Vec::with_capacity(locals.len() + 1);
                inner.extend_from_slice(locals);
                inner.push(if *is_region {
                    Value::Region(0)
                } else {
                    Value::Enum(0)
                });
                let last_idx = locals.len();
                for vid in 0..n {
                    inner[last_idx] = if *is_region {
                        Value::Region(vid as u16)
                    } else {
                        Value::Enum(vid as u16)
                    };
                    let holds = match cond {
                        Some(c) => eval_bool_inner(
                            c,
                            ctx_with(prog, &cur.state, Some(old_vars), &inner),
                            None,
                        ),
                        None => Ok(true),
                    };
                    match holds {
                        Ok(true) => witnesses.push(vid as u16),
                        Ok(false) => {}
                        Err(v) => {
                            cond_err = Some(v);
                            break;
                        }
                    }
                }
                if let Some(v) = cond_err {
                    cur.violation = Some(v);
                    out.push(cur);
                    return;
                } else if witnesses.is_empty() {
                    match else_body {
                        Some(eb) => {
                            let mut mid = Vec::with_capacity(1);
                            let nested_old = cur.state.vars.clone();
                            exec_action_stmts_onto(
                                prog,
                                &nested_old,
                                eb,
                                filter_outcome,
                                locals,
                                collect_output,
                                cur,
                                &mut mid,
                            );
                            for b in mid {
                                exec_action_stmts_onto(
                                    prog,
                                    old_vars,
                                    rest,
                                    filter_outcome,
                                    locals,
                                    collect_output,
                                    b,
                                    out,
                                );
                            }
                            return;
                        }
                        None => {
                            let dom_name = if *is_region {
                                "Region".to_string()
                            } else {
                                prog.enums[*enum_id as usize].name.clone()
                            };
                            cur.violation = Some(RuntimeViolation::ChooseNoWitness {
                                context: format!("choose over '{dom_name}' found no witness"),
                            });
                            out.push(cur);
                            return;
                        }
                    }
                } else {
                    let wlen = witnesses.len();
                    for (wi, vid) in witnesses.into_iter().enumerate() {
                        let mut branch_cur = cur.fork(wi + 1 == wlen, None);
                        let pick_eid = if *is_region { u16::MAX } else { *enum_id };
                        branch_cur.picks.push((pick_eid, vid));
                        inner[last_idx] = if *is_region {
                            Value::Region(vid)
                        } else {
                            Value::Enum(vid)
                        };
                        let mut mid = Vec::with_capacity(1);
                        let nested_old = branch_cur.state.vars.clone();
                        exec_action_stmts_onto(
                            prog,
                            &nested_old,
                            body,
                            filter_outcome,
                            &inner,
                            collect_output,
                            branch_cur,
                            &mut mid,
                        );
                        for b in mid {
                            exec_action_stmts_onto(
                                prog,
                                old_vars,
                                rest,
                                filter_outcome,
                                locals,
                                collect_output,
                                b,
                                out,
                            );
                        }
                    }
                    return;
                }
            }
            IrActionStmt::Sample {
                var: _,
                pool_var_id,
                enum_id,
                cond,
                body,
                else_body,
            } => {
                let pool_bits = match cur.state.vars[*pool_var_id as usize] {
                    Value::Set(m) => m,
                    _ => unreachable!("type-checked set pool in Sample"),
                };
                let n = prog.enums[*enum_id as usize].variants.len();
                let mut witnesses = Vec::new();
                let mut cond_err = None;
                let mut inner = Vec::with_capacity(locals.len() + 1);
                inner.extend_from_slice(locals);
                inner.push(Value::Enum(0));
                let last_idx = locals.len();
                for vid in 0..n {
                    if !pool_bits.contains(vid as u32) {
                        continue;
                    }
                    inner[last_idx] = Value::Enum(vid as u16);
                    let holds = match cond {
                        Some(c) => eval_bool_inner(
                            c,
                            ctx_with(prog, &cur.state, Some(old_vars), &inner),
                            None,
                        ),
                        None => Ok(true),
                    };
                    match holds {
                        Ok(true) => witnesses.push(vid as u16),
                        Ok(false) => {}
                        Err(v) => {
                            cond_err = Some(v);
                            break;
                        }
                    }
                }
                if let Some(v) = cond_err {
                    cur.violation = Some(v);
                    out.push(cur);
                    return;
                } else if witnesses.is_empty() {
                    match else_body {
                        Some(eb) => {
                            let mut mid = Vec::with_capacity(1);
                            let nested_old = cur.state.vars.clone();
                            exec_action_stmts_onto(
                                prog,
                                &nested_old,
                                eb,
                                filter_outcome,
                                locals,
                                collect_output,
                                cur,
                                &mut mid,
                            );
                            for b in mid {
                                exec_action_stmts_onto(
                                    prog,
                                    old_vars,
                                    rest,
                                    filter_outcome,
                                    locals,
                                    collect_output,
                                    b,
                                    out,
                                );
                            }
                            return;
                        }
                        None => {
                            cur.violation = Some(RuntimeViolation::ChooseNoWitness {
                                context: format!(
                                    "sample from '{}' found no witness",
                                    prog.vars[*pool_var_id as usize].name
                                ),
                            });
                            out.push(cur);
                            return;
                        }
                    }
                } else {
                    let wlen = witnesses.len();
                    for (wi, vid) in witnesses.into_iter().enumerate() {
                        let mut branch_cur = cur.fork(wi + 1 == wlen, None);
                        // Atomically remove `vid` from the pool before running `body` (without replacement).
                        let next_pool = pool_bits.remove(vid as u32);
                        branch_cur.state.vars.set(*pool_var_id as usize, Value::Set(next_pool));
                        branch_cur.picks.push((*enum_id, vid));
                        inner[last_idx] = Value::Enum(vid);
                        let mut mid = Vec::with_capacity(1);
                        let nested_old = branch_cur.state.vars.clone();
                        exec_action_stmts_onto(
                            prog,
                            &nested_old,
                            body,
                            filter_outcome,
                            &inner,
                            collect_output,
                            branch_cur,
                            &mut mid,
                        );
                        for b in mid {
                            exec_action_stmts_onto(
                                prog,
                                old_vars,
                                rest,
                                filter_outcome,
                                locals,
                                collect_output,
                                b,
                                out,
                            );
                        }
                    }
                    return;
                }
            }
            IrActionStmt::Nondet { branches } | IrActionStmt::MatchOutcome { arms: branches } => {
                let matching: Vec<&(String, Vec<IrActionStmt>)> = branches
                    .iter()
                    .filter(|(bname, _)| filter_outcome.is_none_or(|f| f == bname))
                    .collect();
                let mlen = matching.len();
                for (mi, (bname, body)) in matching.into_iter().enumerate() {
                    let branch_cur = cur.fork(mi + 1 == mlen, Some(bname.clone()));
                    if rest.is_empty() {
                        let prev_len = out.len();
                        exec_action_stmts_onto(
                            prog,
                            old_vars,
                            body,
                            None,
                            locals,
                            collect_output,
                            branch_cur,
                            out,
                        );
                        for b in &mut out[prev_len..] {
                            if b.branch.as_deref() != Some(bname.as_str()) {
                                b.branch = Some(bname.clone());
                            }
                        }
                    } else {
                        let mut mid = Vec::with_capacity(1);
                        exec_action_stmts_onto(
                            prog,
                            old_vars,
                            body,
                            None,
                            locals,
                            collect_output,
                            branch_cur,
                            &mut mid,
                        );
                        for mut b in mid {
                            // Forced outer branch name wins over nested branches (matches original splice).
                            if b.branch.as_deref() != Some(bname.as_str()) {
                                b.branch = Some(bname.clone());
                            }
                            exec_action_stmts_onto(
                                prog,
                                old_vars,
                                rest,
                                filter_outcome,
                                locals,
                                collect_output,
                                b,
                                out,
                            );
                        }
                    }
                }
                return;
            }
            IrActionStmt::Emit { name, args } => {
                match eval_emit_effect(
                    prog,
                    name,
                    args,
                    ctx_with(prog, &cur.state, Some(old_vars), locals),
                    collect_output,
                ) {
                    Ok(Some(eff)) => {
                        cur.events.push(name.clone());
                        cur.effects.push(eff);
                    }
                    Ok(None) => {}
                    Err(v) => cur.violation = Some(v),
                }
            }
            IrActionStmt::Assert(expr) => {
                match eval_bool_inner(
                    expr,
                    ctx_with(prog, &cur.state, Some(old_vars), locals),
                    None,
                ) {
                    Ok(true) => {}
                    Ok(false) => {
                        cur.violation = Some(RuntimeViolation::AssertionFailed {
                            context: format!("action assert failed: {expr:?}"),
                        });
                    }
                    Err(v) => cur.violation = Some(v),
                }
            }
            IrActionStmt::Assume(expr) => {
                match eval_bool_inner(
                    expr,
                    ctx_with(prog, &cur.state, Some(old_vars), locals),
                    None,
                ) {
                    Ok(true) => {}
                    Ok(false) => return, // Assume prunes branch (tracked in receipt!)
                    Err(v) => {
                        cur.violation = Some(v);
                    }
                }
            }
            IrActionStmt::RecordMatchArm { table_id, arm_idx } => {
                cur.match_arms_hit.push((*table_id, *arm_idx));
            }
            IrActionStmt::UncoveredMatch { table_id } => {
                cur.violation = Some(format_uncovered_match(
                    prog,
                    *table_id,
                    ctx_with(prog, &cur.state, Some(old_vars), locals),
                ));
            }
        }
    }
    out.push(cur);
}
