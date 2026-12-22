//! Yarn Spinner dialogue VM execution, detours, termination measures, and choices.

use super::*;
use crate::bitset::BitSet256;
use crate::{ir_program::*, ir_stmts::*, ir_values::*};
use jaquay_kernel::{self, v1};

/// Marks `node_id` visited (only mutating `state.visited_nodes` if observed via `visited(Node)`,
/// while always updating the side-channel `visited_log` for dead-dialogue coverage diagnostics)
/// and bumps its saturating `visit_count` (only for observed nodes).
pub(super) fn mark_visit(
    prog: &CompiledProgram,
    state: &mut WorldState,
    node_id: u16,
    visited_log: Option<&mut BitSet256>,
) {
    if let Some(log) = visited_log {
        log.set(node_id as u32);
    }
    if prog.nodes[node_id as usize].tracks_visited {
        state.visited_nodes.set(node_id as u32);
    }
    if prog.nodes[node_id as usize].counts_visits
        && let Some(c) = state.visit_counts.get_mut(node_id as usize)
    {
        *c = v1::sat_add_bounded(*c as i64, 1, 0, 255) as u8;
    }
}

/// Evaluates `node_id`'s `decreases` measure (if any) in `state`.
pub(super) fn eval_measure(
    prog: &CompiledProgram,
    state: &WorldState,
    node_id: u16,
    old_vars: Option<&[Value]>,
    cached_nav: Option<&[BitSet256]>,
) -> Result<Option<i64>, RuntimeViolation> {
    let Some(d) = &prog.nodes[node_id as usize].decreases else {
        return Ok(None);
    };
    match eval_expr_inner(d, ctx_with(prog, state, old_vars, &[]), cached_nav)? {
        Value::Int(n) => Ok(Some(n)),
        other => Err(RuntimeViolation::AssertionFailed {
            context: format!("decreases measure evaluated to non-integer {other:?}"),
        }),
    }
}

/// Evaluates the `decreases` measure of `target` for a `<<jump>>`/`<<detour>>` edge from the
/// cursor's current node. If the edge is a *loop edge* (both endpoints in the same cyclic SCC of
/// the static dialogue graph) and `target` declares a measure, it must satisfy
/// `0 <= measure(target, now) < measure(source, at source entry)` (well-founded descent),
/// otherwise `RuntimeViolation::DecreasesFailed` is raised.
pub(super) fn loop_edge_measure(
    prog: &CompiledProgram,
    state: &WorldState,
    cursor: &DialogueCursor,
    target: u16,
) -> Result<Option<i64>, RuntimeViolation> {
    let measure = eval_measure(prog, state, target, Some(&cursor.entry_vars), None)?;
    let src = &prog.nodes[cursor.node_id as usize];
    let tgt = &prog.nodes[target as usize];
    if let Some(now) = measure
        && src.loop_group.is_some()
        && src.loop_group == tgt.loop_group
    {
        let Some(prev) = cursor.entry_measure else {
            return Err(RuntimeViolation::DecreasesFailed {
                node: tgt.title.clone(),
                detail: format!(
                    "loop edge '{}' -> '{}' has no recorded entry measure for '{}'",
                    src.title, tgt.title, src.title
                ),
            });
        };
        if now < 0 || now >= prev {
            return Err(RuntimeViolation::DecreasesFailed {
                node: tgt.title.clone(),
                detail: format!(
                    "loop edge '{}' -> '{}' does not strictly decrease the measure: need 0 <= {now} < {prev}",
                    src.title, tgt.title
                ),
            });
        }
    }
    Ok(measure)
}


fn gcd_u128(mut a: u128, mut b: u128) -> u128 {
    while b != 0 {
        let r = a % b;
        a = b;
        b = r;
    }
    a.max(1)
}

/// Evaluates the exact reduced rational pass probability `(num, den)` (`0 <= num <= den`, `den > 0`)
/// of inline check `check_id` in live `state` (Invariant I-Mod1 & I-Mod3).
pub fn eval_check_pass_prob(
    prog: &CompiledProgram,
    state: &WorldState,
    old_vars: Option<&[Value]>,
    check_id: u16,
) -> Result<(u64, u64), RuntimeViolation> {
    let chk = &prog.inline_checks[check_id as usize];
    let ctx = EvalCtx {
        prog,
        state,
        post_state: None,
        old_vars,
        quant_bindings: &[],
        locals: &[],
    };
    let (base_num, base_den) = {
        let mut matched = None;
        for rule in &chk.prob_rules {
            if eval_bool_inner(&rule.cond, ctx, None)? {
                matched = Some((rule.num, rule.den));
                break;
            }
        }
        matched
            .or(chk.pass_prob)
            .filter(|&(_, d)| d > 0)
            .unwrap_or((1, 2))
    };
    let g0 = gcd_u128(base_num as u128, base_den as u128);
    let mut num: i128 = (base_num as u128 / g0) as i128;
    let mut den: u128 = (base_den as u128) / g0;

    for m in &chk.modifiers {
        if eval_bool_inner(&m.cond, ctx, None)? {
            let m_den = m.delta_den.max(1) as u128;
            let g = gcd_u128(den, m_den);
            let lcm_den = (den / g).checked_mul(m_den).ok_or_else(|| {
                RuntimeViolation::BoundsOverflow {
                    var: chk.name.clone(),
                    detail: "rational denominator overflow while summing check modifiers".into(),
                }
            })?;
            let term_a = num
                .checked_mul((m_den / g) as i128)
                .ok_or_else(|| RuntimeViolation::BoundsOverflow {
                    var: chk.name.clone(),
                    detail: "rational numerator overflow while summing check modifiers".into(),
                })?;
            let term_b = (m.delta_num as i128)
                .checked_mul((den / g) as i128)
                .ok_or_else(|| RuntimeViolation::BoundsOverflow {
                    var: chk.name.clone(),
                    detail: "rational numerator overflow while summing check modifiers".into(),
                })?;
            let sum = term_a
                .checked_add(term_b)
                .ok_or_else(|| RuntimeViolation::BoundsOverflow {
                    var: chk.name.clone(),
                    detail: "rational sum overflow while summing check modifiers".into(),
                })?;
            let gr = gcd_u128(sum.unsigned_abs(), lcm_den);
            num = sum / (gr as i128);
            den = lcm_den / gr;
        }
    }

    if num <= 0 {
        return Ok((0, 1));
    }
    let unum = num as u128;
    if unum >= den {
        return Ok((1, 1));
    }
    let g = gcd_u128(unum, den);
    let r_num = unum / g;
    let r_den = den / g;
    let r_num_u64 = u64::try_from(r_num).map_err(|_| RuntimeViolation::BoundsOverflow {
        var: chk.name.clone(),
        detail: format!("reduced check probability numerator {r_num} exceeds u64"),
    })?;
    let r_den_u64 = u64::try_from(r_den).map_err(|_| RuntimeViolation::BoundsOverflow {
        var: chk.name.clone(),
        detail: format!("reduced check probability denominator {r_den} exceeds u64"),
    })?;
    Ok((r_num_u64, r_den_u64))
}

/// Evaluates which named/unnamed dynamic modifiers are currently active for `check_id` in `state`.
pub fn eval_check_active_modifiers(
    prog: &CompiledProgram,
    state: &WorldState,
    old_vars: Option<&[Value]>,
    check_id: u16,
) -> Result<Vec<(i64, u64, Option<String>)>, RuntimeViolation> {
    let chk = &prog.inline_checks[check_id as usize];
    let ctx = EvalCtx {
        prog,
        state,
        post_state: None,
        old_vars,
        quant_bindings: &[],
        locals: &[],
    };
    let mut active = Vec::new();
    for m in &chk.modifiers {
        if eval_bool_inner(&m.cond, ctx, None)? {
            active.push((m.delta_num, m.delta_den, m.label.clone()));
        }
    }
    Ok(active)
}

/// Evaluates whether a locked White Check (`LockedAtWatermark` or `LockedWithTriggers`) has
/// reopened in `state` (Invariant I-Reopen1).
pub fn is_white_check_reopened(
    prog: &CompiledProgram,
    state: &WorldState,
    old_vars: Option<&[Value]>,
    check_id: u16,
    lock: &CheckLockState,
) -> Result<bool, RuntimeViolation> {
    let chk = &prog.inline_checks[check_id as usize];
    let IrInlineCheckKind::White {
        watermark,
        reopen_triggers,
    } = &chk.kind
    else {
        return Ok(false);
    };
    let ctx = EvalCtx {
        prog,
        state,
        post_state: None,
        old_vars,
        quant_bindings: &[],
        locals: &[],
    };
    let cur_wm = match eval_expr_inner(watermark, ctx, None)? {
        Value::Int(n) => n,
        other => {
            return Err(RuntimeViolation::AssertionFailed {
                context: format!(
                    "white check '{}' watermark evaluated to non-integer {other:?}",
                    chk.name
                ),
            });
        }
    };
    match lock {
        CheckLockState::LockedAtWatermark(locked_wm) => Ok(cur_wm > *locked_wm),
        CheckLockState::LockedWithTriggers {
            watermark: locked_wm,
            bool_mask: locked_bools,
            int_snaps: locked_ints,
        } => {
            let mut reopened = cur_wm > *locked_wm;
            let mut b_idx = 0u32;
            let mut i_idx = 0usize;
            for tr in reopen_triggers {
                match tr {
                    IrReopenTrigger::Bool(expr) => {
                        let cur_b = eval_bool_inner(expr, ctx, None)?;
                        let was_true = ((locked_bools >> b_idx) & 1) != 0;
                        if cur_b && !was_true {
                            reopened = true;
                        }
                        b_idx += 1;
                    }
                    IrReopenTrigger::Int(expr) => {
                        let cur_i = match eval_expr_inner(expr, ctx, None)? {
                            Value::Int(n) => n,
                            other => {
                                return Err(RuntimeViolation::AssertionFailed {
                                    context: format!(
                                        "white check '{}' int reopen trigger evaluated to non-integer {other:?}",
                                        chk.name
                                    ),
                                });
                            }
                        };
                        let locked_i = locked_ints.get(i_idx).copied().unwrap_or(cur_i);
                        if cur_i > locked_i {
                            reopened = true;
                        }
                        i_idx += 1;
                    }
                }
            }
            Ok(reopened)
        }
        _ => Ok(false),
    }
}

fn capture_white_check_lock(
    prog: &CompiledProgram,
    state: &WorldState,
    old_vars: Option<&[Value]>,
    check_id: u16,
) -> Result<CheckLockState, RuntimeViolation> {
    let chk = &prog.inline_checks[check_id as usize];
    let IrInlineCheckKind::White {
        watermark,
        reopen_triggers,
    } = &chk.kind
    else {
        return Ok(CheckLockState::Open);
    };
    let ctx = EvalCtx {
        prog,
        state,
        post_state: None,
        old_vars,
        quant_bindings: &[],
        locals: &[],
    };
    let wm = match eval_expr_inner(watermark, ctx, None)? {
        Value::Int(n) => n,
        other => {
            return Err(RuntimeViolation::AssertionFailed {
                context: format!(
                    "white check '{}' watermark evaluated to non-integer {other:?}",
                    chk.name
                ),
            });
        }
    };
    if reopen_triggers.is_empty() {
        return Ok(CheckLockState::LockedAtWatermark(wm));
    }
    let mut bool_mask = 0u64;
    let mut b_idx = 0u32;
    let mut int_snaps = Vec::new();
    for tr in reopen_triggers {
        match tr {
            IrReopenTrigger::Bool(expr) => {
                if eval_bool_inner(expr, ctx, None)? {
                    bool_mask |= 1u64 << b_idx;
                }
                b_idx += 1;
            }
            IrReopenTrigger::Int(expr) => {
                let n = match eval_expr_inner(expr, ctx, None)? {
                    Value::Int(n) => n,
                    other => {
                        return Err(RuntimeViolation::AssertionFailed {
                            context: format!(
                                "white check '{}' int reopen trigger evaluated to non-integer {other:?}",
                                chk.name
                            ),
                        });
                    }
                };
                int_snaps.push(n);
            }
        }
    }
    Ok(CheckLockState::LockedWithTriggers {
        watermark: wm,
        bool_mask,
        int_snaps,
    })
}

pub(super) fn step_dialogue_choices(
    prog: &CompiledProgram,
    state: &WorldState,
    cursor: &DialogueCursor,
    collect_output: bool,
    mut coverage: Option<&mut StepCoverage>,
    out: &mut Vec<StepOutput>,
) {
    let node = &prog.nodes[cursor.node_id as usize];
    let Some(DialogueInstr::Choice { options }) = node.instrs.get(cursor.pc as usize) else {
        // Should only pause at a Choice instruction; advance if called directly
        let branches = advance_dialogue_branches_inner(prog, state.clone(), collect_output, coverage);
        for adv in branches {
            out.push(StepOutput {
                next_state: adv.state,
                label: TransitionLabel::ChooseDialogue {
                    node_id: cursor.node_id,
                    choice_idx: 0,
                    label: "<continue>".into(),
                    outcomes: adv.outcomes,
                    outcome_weights: adv.outcome_weights,
                },
                emitted_events: adv.events,
                emitted_effects: adv.effects,
                dialogue_lines: adv.lines,
                violation: adv.violation,
            });
        }
        return;
    };

    for (idx, opt) in options.iter().enumerate() {
        if let Some(bit) = opt.once_bit
            && state.once_choices.contains(bit)
        {
            continue;
        }
        if let Some(cid) = opt.check_id {
            let lock = state
                .check_locks
                .get(cid as usize)
                .cloned()
                .unwrap_or(CheckLockState::Open);
            match lock {
                CheckLockState::Open => {}
                CheckLockState::Passed | CheckLockState::LockedPermanent => continue,
                CheckLockState::LockedAtWatermark(_) | CheckLockState::LockedWithTriggers { .. } => {
                    match is_white_check_reopened(prog, state, Some(&cursor.entry_vars), cid, &lock)
                    {
                        Ok(true) => {}
                        Ok(false) => continue,
                        Err(v) => {
                            out.push(StepOutput {
                                next_state: state.clone(),
                                label: TransitionLabel::ChooseDialogue {
                                    node_id: cursor.node_id,
                                    choice_idx: idx as u16,
                                    label: opt.label.clone(),
                                    outcomes: Vec::new(),
                                    outcome_weights: Vec::new(),
                                },
                                emitted_events: Vec::new(),
                                emitted_effects: Vec::new(),
                                dialogue_lines: Vec::new(),
                                violation: Some(v),
                            });
                            continue;
                        }
                    }
                }
            }
        }
        let allowed = match &opt.cond {
            Some(c) => eval_bool_inner(
                c,
                EvalCtx {
                    prog,
                    state,
                    post_state: None,
                    old_vars: Some(&cursor.entry_vars),
                    quant_bindings: &[],
                    locals: &[],
                },
                None,
            ),
            None => Ok(true),
        };
        match allowed {
            Ok(false) => continue,
            Err(v) => {
                out.push(StepOutput {
                    next_state: state.clone(),
                    label: TransitionLabel::ChooseDialogue {
                        node_id: cursor.node_id,
                        choice_idx: idx as u16,
                        label: opt.label.clone(),
                        outcomes: Vec::new(),
                        outcome_weights: Vec::new(),
                    },
                    emitted_events: Vec::new(),
                    emitted_effects: Vec::new(),
                    dialogue_lines: Vec::new(),
                    violation: Some(v),
                });
                continue;
            }
            Ok(true) => {}
        }

        let mut next = state.clone();
        if let Some(bit) = opt.once_bit {
            next.once_choices.set(bit);
        }
        if let Some(d) = &mut next.dialogue {
            d.pc = opt.target_pc;
        }
        let branches = advance_dialogue_branches_inner(
            prog,
            next,
            collect_output,
            coverage.as_deref_mut(),
        );
        for adv in branches {
            out.push(StepOutput {
                next_state: adv.state,
                label: TransitionLabel::ChooseDialogue {
                    node_id: cursor.node_id,
                    choice_idx: idx as u16,
                    label: opt.label.clone(),
                    outcomes: adv.outcomes,
                    outcome_weights: adv.outcome_weights,
                },
                emitted_events: adv.events,
                emitted_effects: adv.effects,
                dialogue_lines: adv.lines,
                violation: adv.violation,
            });
        }
    }
}

pub(super) struct DialogueAdvance {
    pub state: WorldState,
    pub events: Vec<String>,
    pub effects: Vec<EmittedEffect>,
    pub lines: Vec<EmittedLine>,
    pub outcomes: Vec<String>,
    pub outcome_weights: Vec<(u64, u64)>,
    pub violation: Option<RuntimeViolation>,
}

/// Advances straight-line Yarn instructions deterministically until either:
/// - a `Choice` instruction is reached (yields control to player choice),
/// - dialogue terminates (`<<stop>>` or `<<return>>` on empty detour stack), or
/// - a `RuntimeViolation` occurs (stack overflow, step limit, assertion, bounds, frame, ensures).
pub fn advance_dialogue_to_pause(
    prog: &CompiledProgram,
    state: WorldState,
) -> (WorldState, Vec<String>, Vec<EmittedLine>, Option<RuntimeViolation>) {
    let fallback_state = state.clone();
    let mut branches = advance_dialogue_branches_inner(prog, state, true, None);
    if branches.is_empty() {
        return (
            fallback_state,
            Vec::new(),
            Vec::new(),
            Some(RuntimeViolation::AssertionFailed {
                context: "dialogue <<assume>> evaluated to false at runtime".into(),
            }),
        );
    }
    let first = branches.remove(0);
    (first.state, first.events, first.lines, first.violation)
}

#[derive(Clone, Default)]
struct DialogueBranchAccum {
    events: Vec<String>,
    effects: Vec<EmittedEffect>,
    lines: Vec<EmittedLine>,
    outcomes: Vec<String>,
    outcome_weights: Vec<(u64, u64)>,
    has_dynamic_weight: bool,
}

impl DialogueBranchAccum {
    fn into_advance(
        self,
        state: WorldState,
        violation: Option<RuntimeViolation>,
    ) -> DialogueAdvance {
        DialogueAdvance {
            state,
            events: self.events,
            effects: self.effects,
            lines: self.lines,
            outcomes: self.outcomes,
            outcome_weights: if self.has_dynamic_weight {
                self.outcome_weights
            } else {
                Vec::new()
            },
            violation,
        }
    }
}

struct DialogueAdvanceSink<'a> {
    collect_output: bool,
    coverage: Option<&'a mut StepCoverage>,
    results: &'a mut Vec<DialogueAdvance>,
}

pub(super) fn advance_dialogue_branches_inner(
    prog: &CompiledProgram,
    state: WorldState,
    collect_output: bool,
    coverage: Option<&mut StepCoverage>,
) -> Vec<DialogueAdvance> {
    let mut results = Vec::with_capacity(1);
    let mut sink = DialogueAdvanceSink {
        collect_output,
        coverage,
        results: &mut results,
    };
    advance_dialogue_rec(
        prog,
        state,
        DialogueBranchAccum::default(),
        MAX_DIALOGUE_STEPS_PER_TURN,
        &mut sink,
    );
    results
}

fn advance_dialogue_rec(
    prog: &CompiledProgram,
    mut state: WorldState,
    mut accum: DialogueBranchAccum,
    remaining_steps: usize,
    sink: &mut DialogueAdvanceSink<'_>,
) {
    macro_rules! finish {
        ($viol:expr) => {{
            sink.results.push(accum.into_advance(state, $viol));
            return;
        }};
    }

    for step in 0..remaining_steps {
        let Some((node_id, pc, detour_stack)) = state
            .dialogue
            .as_ref()
            .map(|d| (d.node_id, d.pc, d.detour_stack))
        else {
            finish!(None);
        };
        let node = &prog.nodes[node_id as usize];
        let Some(instr) = node.instrs.get(pc as usize) else {
            // Fell off end -> treat as Return
            if let Some(v) = finish_or_return_dialogue(prog, &mut state) {
                finish!(Some(v));
            }
            continue;
        };

        match instr {
            DialogueInstr::Choice { .. } => {
                finish!(None);
            }
            DialogueInstr::NondetBranch { targets } => {
                let left = remaining_steps.saturating_sub(step + 1);
                for (tag, target_pc) in targets {
                    let mut st_b = state.clone();
                    st_b.dialogue.as_mut().unwrap().pc = *target_pc;
                    let mut accum_b = accum.clone();
                    accum_b.outcomes.push(tag.clone());
                    advance_dialogue_rec(prog, st_b, accum_b, left, sink);
                }
                return;
            }
            DialogueInstr::InlineCheck {
                check_id,
                pass_pc,
                fail_pc,
            } => {
                let chk = &prog.inline_checks[*check_id as usize];
                let left = remaining_steps.saturating_sub(step + 1);
                let old_vars = state.dialogue.as_ref().map(|d| d.entry_vars.as_slice());
                let (p_num, p_den) = if chk.has_dynamic_prob() {
                    match eval_check_pass_prob(prog, &state, old_vars, *check_id) {
                        Ok(r) => r,
                        Err(viol) => finish!(Some(viol)),
                    }
                } else {
                    chk.pass_prob.filter(|&(_, d)| d > 0).unwrap_or((1, 2))
                };
                let next_dyn = accum.has_dynamic_weight || chk.has_dynamic_prob();

                // Branch 1: Pass
                let mut st_pass = state.clone();
                if !matches!(chk.kind, IrInlineCheckKind::Passive)
                    && let Some(slot) = st_pass.check_locks.get_mut(*check_id as usize)
                {
                    *slot = CheckLockState::Passed;
                }
                st_pass.dialogue.as_mut().unwrap().pc = *pass_pc;
                let mut accum_pass = accum.clone();
                accum_pass.outcomes.push(format!("{}::Pass", chk.name));
                accum_pass.outcome_weights.push((p_num, p_den));
                accum_pass.has_dynamic_weight = next_dyn;
                advance_dialogue_rec(prog, st_pass, accum_pass, left, sink);

                // Branch 2: Fail
                let mut st_fail = state;
                accum.outcomes.push(format!("{}::Fail", chk.name));
                accum
                    .outcome_weights
                    .push((p_den.saturating_sub(p_num), p_den));
                accum.has_dynamic_weight = next_dyn;
                match &chk.kind {
                    IrInlineCheckKind::Passive => {}
                    IrInlineCheckKind::Red => {
                        if let Some(slot) = st_fail.check_locks.get_mut(*check_id as usize) {
                            *slot = CheckLockState::LockedPermanent;
                        }
                    }
                    IrInlineCheckKind::White { .. } => {
                        let old_v = st_fail.dialogue.as_ref().map(|d| d.entry_vars.as_slice());
                        match capture_white_check_lock(prog, &st_fail, old_v, *check_id) {
                            Ok(lock_state) => {
                                if let Some(slot) = st_fail.check_locks.get_mut(*check_id as usize) {
                                    *slot = lock_state;
                                }
                            }
                            Err(viol) => {
                                sink.results.push(accum.into_advance(st_fail, Some(viol)));
                                return;
                            }
                        }
                    }
                }
                st_fail.dialogue.as_mut().unwrap().pc = *fail_pc;
                advance_dialogue_rec(prog, st_fail, accum, left, sink);
                return;
            }
            DialogueInstr::Line {
                speaker,
                text,
                interpolations,
                tags,
                line_id,
            } => {
                let ctx = EvalCtx {
                    prog,
                    state: &state,
                    post_state: None,
                    old_vars: state.dialogue.as_ref().map(|d| d.entry_vars.as_slice()),
                    quant_bindings: &[],
                    locals: &[],
                };
                if sink.collect_output {
                    // Evaluate interpolations to check bounds/div-by-zero & render text
                    let mut rendered = text.clone();
                    let mut rendered_vals: Vec<String> = Vec::with_capacity(interpolations.len());
                    for ie in interpolations {
                        let val = match eval_expr_inner(ie, ctx, None) {
                            Ok(v) => v,
                            Err(viol) => finish!(Some(viol)),
                        };
                        rendered_vals.push(match val {
                            Value::Bool(b) => b.to_string(),
                            Value::Int(n) => n.to_string(),
                            Value::Region(r) => prog.regions[r as usize].clone(),
                            Value::Enum(e) => format!("variant#{e}"),
                            Value::Set(m) => format!("set#{m:#x}"),
                            Value::Map(m) => format!("map#{m:#x}"),
                            Value::List { len, elems } => {
                                let items: Vec<String> = elems[..(len as usize).min(MAX_LIST_LEN)]
                                    .iter()
                                    .map(|x| x.to_string())
                                    .collect();
                                format!("[{}]", items.join(", "))
                            }
                        });
                    }
                    // Splice rendered values into the brace-balanced `{...}` groups (right to left).
                    if let Ok(spans) = jaquay_lang::interpolation_spans(&rendered) {
                        for ((open, close), val_s) in spans.into_iter().zip(rendered_vals).rev() {
                            rendered.replace_range(open..close + 1, &val_s);
                        }
                    }
                    accum.lines.push(EmittedLine {
                        speaker: speaker.clone(),
                        text: rendered,
                        tags: tags.clone(),
                        line_id: line_id.clone(),
                    });
                } else {
                    // Still evaluate every interpolation to catch bounds/div-by-zero violations.
                    for ie in interpolations {
                        if let Err(viol) = eval_expr_inner(ie, ctx, None) {
                            finish!(Some(viol));
                        }
                    }
                }
                state.dialogue.as_mut().unwrap().pc += 1;
            }
            DialogueInstr::Set { var_id, op, expr } => {
                let old_val = state.vars[*var_id as usize];
                let rhs = {
                    let ctx = EvalCtx {
                        prog,
                        state: &state,
                        post_state: None,
                        old_vars: state.dialogue.as_ref().map(|d| d.entry_vars.as_slice()),
                        quant_bindings: &[],
                        locals: &[],
                    };
                    match eval_expr_inner(expr, ctx, None) {
                        Ok(v) => v,
                        Err(viol) => finish!(Some(viol)),
                    }
                };
                let var = &prog.vars[*var_id as usize];
                let next_val = match combine_assign(&var.ty, &var.name, *op, old_val, rhs) {
                    Ok(v) => v,
                    Err(viol) => finish!(Some(viol)),
                };
                state.vars.set(*var_id as usize, next_val);
                let changed_mask = if next_val != old_val {
                    BitSet256::singleton(*var_id as u32)
                } else {
                    BitSet256::EMPTY
                };
                if !BitSet256::frame_preserved(BitSet256::EMPTY, changed_mask, node.modifies_mask) {
                    finish!(Some(RuntimeViolation::FrameViolation {
                        context: format!("dialogue node '{}'", node.title),
                    }));
                }
                state.dialogue.as_mut().unwrap().pc += 1;
            }
            DialogueInstr::SetIndex {
                var_id,
                key,
                op,
                expr,
            } => {
                let old_val = state.vars[*var_id as usize];
                let (k, rhs) = {
                    let ctx = EvalCtx {
                        prog,
                        state: &state,
                        post_state: None,
                        old_vars: state.dialogue.as_ref().map(|d| d.entry_vars.as_slice()),
                        quant_bindings: &[],
                        locals: &[],
                    };
                    let k = match eval_expr_inner(key, ctx, None) {
                        Ok(v) => v,
                        Err(viol) => finish!(Some(viol)),
                    };
                    let rhs = match eval_expr_inner(expr, ctx, None) {
                        Ok(v) => v,
                        Err(viol) => finish!(Some(viol)),
                    };
                    (k, rhs)
                };
                let var = &prog.vars[*var_id as usize];
                let (IrType::Map { value, .. }, Value::Map(packed), Value::Enum(k)) =
                    (&var.ty, old_val, k)
                else {
                    unreachable!("type-checked map index assignment");
                };
                let cur = prog.map_get(value, packed, k);
                let name = format!(
                    "{}[{}]",
                    var.name,
                    prog.format_value(&IrType::Enum(map_key(&var.ty)), Value::Enum(k))
                );
                let next = match combine_assign(value, &name, *op, cur, rhs) {
                    Ok(v) => v,
                    Err(viol) => finish!(Some(viol)),
                };
                let packed2 = match prog.map_set(value, packed, k, next) {
                    Some(p) => p,
                    None => {
                        finish!(Some(map_bounds_violation(&name, value, next)));
                    }
                };
                let next_val = Value::Map(packed2);
                state.vars.set(*var_id as usize, next_val);
                let changed_mask = if next_val != old_val {
                    BitSet256::singleton(*var_id as u32)
                } else {
                    BitSet256::EMPTY
                };
                if !BitSet256::frame_preserved(BitSet256::EMPTY, changed_mask, node.modifies_mask) {
                    finish!(Some(RuntimeViolation::FrameViolation {
                        context: format!("dialogue node '{}'", node.title),
                    }));
                }
                state.dialogue.as_mut().unwrap().pc += 1;
            }
            DialogueInstr::JumpIfFalse { cond, target_pc } => {
                let c = match eval_bool_inner(
                    cond,
                    EvalCtx {
                        prog,
                        state: &state,
                        post_state: None,
                        old_vars: state.dialogue.as_ref().map(|d| d.entry_vars.as_slice()),
                        quant_bindings: &[],
                        locals: &[],
                    },
                    None,
                ) {
                    Ok(b) => b,
                    Err(viol) => finish!(Some(viol)),
                };
                let d = state.dialogue.as_mut().unwrap();
                d.pc = if c { d.pc + 1 } else { *target_pc };
            }
            DialogueInstr::Goto(target) => {
                state.dialogue.as_mut().unwrap().pc = *target;
            }
            DialogueInstr::JumpNode(target_node) => {
                let measure = {
                    let cursor = state.dialogue.as_ref().unwrap();
                    match loop_edge_measure(prog, &state, cursor, *target_node) {
                        Ok(m) => m,
                        Err(viol) => finish!(Some(viol)),
                    }
                };
                mark_visit(
                    prog,
                    &mut state,
                    *target_node,
                    sink.coverage.as_deref_mut().map(|c| &mut c.nodes_visited),
                );
                let d = state.dialogue.as_mut().unwrap();
                d.node_id = *target_node;
                d.pc = 0;
                d.entry_measure = measure;
            }
            DialogueInstr::DetourNode {
                target_node,
                return_pc,
            } => {
                if !v1::detour_can_push(detour_stack) {
                    finish!(Some(RuntimeViolation::DetourStackOverflow {
                        node: node.title.clone(),
                    }));
                }
                let measure = {
                    let cursor = state.dialogue.as_ref().unwrap();
                    match loop_edge_measure(prog, &state, cursor, *target_node) {
                        Ok(m) => m,
                        Err(viol) => finish!(Some(viol)),
                    }
                };
                mark_visit(
                    prog,
                    &mut state,
                    *target_node,
                    sink.coverage.as_deref_mut().map(|c| &mut c.nodes_visited),
                );
                let d = state.dialogue.as_mut().unwrap();
                let ret_addr = jaquay_kernel::encode_ret_addr(d.node_id, *return_pc)
                    .expect("compiled node_id/pc fit in 15-bit return address");
                d.detour_stack = v1::detour_push_packed(d.detour_stack, ret_addr);
                d.saved_measures.push(d.entry_measure);
                d.node_id = *target_node;
                d.pc = 0;
                d.entry_measure = measure;
            }
            DialogueInstr::Return => {
                if let Some(viol) = finish_or_return_dialogue(prog, &mut state) {
                    finish!(Some(viol));
                }
            }
            DialogueInstr::Stop => {
                if let Some(viol) = exit_dialogue_and_check_ensures(prog, &mut state) {
                    finish!(Some(viol));
                }
                finish!(None);
            }
            DialogueInstr::DoAction(aid) => {
                let act = &prog.actions[*aid as usize];
                let d = state.dialogue.take();
                let branches =
                    exec_action_stmts(prog, &state, &act.body, None, &[], sink.collect_output);
                if branches.len() > 1 {
                    let left = remaining_steps.saturating_sub(step + 1);
                    for (bi, b) in branches.into_iter().enumerate() {
                        if let Some(cov) = sink.coverage.as_deref_mut() {
                            cov.do_fired.push((*aid, b.branch.clone()));
                            cov.match_arms_hit.extend_from_slice(&b.match_arms_hit);
                        }
                        let mut st_b = b.state;
                        st_b.dialogue = d.clone();
                        let mut accum_b = accum.clone();
                        accum_b.events.extend(b.events);
                        accum_b.effects.extend(b.effects);
                        let tag = b
                            .branch
                            .unwrap_or_else(|| format!("{}#{bi}", act.name));
                        accum_b.outcomes.push(tag);
                        if let Some(v) = b.violation {
                            sink.results.push(accum_b.into_advance(st_b, Some(v)));
                            continue;
                        }
                        st_b.dialogue.as_mut().unwrap().pc += 1;
                        advance_dialogue_rec(prog, st_b, accum_b, left, sink);
                    }
                    return;
                }
                if let Some(b) = branches.into_iter().next() {
                    if let Some(cov) = sink.coverage.as_deref_mut() {
                        cov.do_fired.push((*aid, b.branch));
                        cov.match_arms_hit.extend_from_slice(&b.match_arms_hit);
                    }
                    state = b.state;
                    state.dialogue = d;
                    accum.events.extend(b.events);
                    accum.effects.extend(b.effects);
                    if let Some(v) = b.violation {
                        finish!(Some(v));
                    }
                } else {
                    state.dialogue = d;
                }
                state.dialogue.as_mut().unwrap().pc += 1;
            }
            DialogueInstr::DoActionWith { action_id, args } => {
                let act = &prog.actions[*action_id as usize];
                let mut arg_vals = Vec::with_capacity(args.len());
                {
                    let old_vars = state.dialogue.as_ref().map(|d| d.entry_vars.as_slice());
                    for (a, p) in args.iter().zip(act.params.iter()) {
                        let v = match eval_expr_inner(
                            a,
                            ctx_with(prog, &state, old_vars, &[]),
                            None,
                        ) {
                            Ok(v) => v,
                            Err(viol) => finish!(Some(viol)),
                        };
                        if !prog.value_in_param_domain(&p.ty, v) {
                            finish!(Some(RuntimeViolation::BoundsOverflow {
                                var: format!("{}({})", act.name, p.name),
                                detail: format!(
                                    "argument {v:?} outside parameter domain {:?}",
                                    p.ty
                                ),
                            }));
                        }
                        arg_vals.push(v);
                    }
                }
                let d = state.dialogue.take();
                let branches = exec_action_stmts(
                    prog,
                    &state,
                    &act.body,
                    None,
                    &arg_vals,
                    sink.collect_output,
                );
                if branches.len() > 1 {
                    let left = remaining_steps.saturating_sub(step + 1);
                    for (bi, b) in branches.into_iter().enumerate() {
                        if let Some(cov) = sink.coverage.as_deref_mut() {
                            cov.do_fired.push((*action_id, b.branch.clone()));
                            cov.match_arms_hit.extend_from_slice(&b.match_arms_hit);
                        }
                        let mut st_b = b.state;
                        st_b.dialogue = d.clone();
                        let mut accum_b = accum.clone();
                        accum_b.events.extend(b.events);
                        accum_b.effects.extend(b.effects);
                        let tag = b
                            .branch
                            .unwrap_or_else(|| format!("{}#{bi}", act.name));
                        accum_b.outcomes.push(tag);
                        if let Some(v) = b.violation {
                            sink.results.push(accum_b.into_advance(st_b, Some(v)));
                            continue;
                        }
                        st_b.dialogue.as_mut().unwrap().pc += 1;
                        advance_dialogue_rec(prog, st_b, accum_b, left, sink);
                    }
                    return;
                }
                if let Some(b) = branches.into_iter().next() {
                    if let Some(cov) = sink.coverage.as_deref_mut() {
                        cov.do_fired.push((*action_id, b.branch));
                        cov.match_arms_hit.extend_from_slice(&b.match_arms_hit);
                    }
                    state = b.state;
                    state.dialogue = d;
                    accum.events.extend(b.events);
                    accum.effects.extend(b.effects);
                    if let Some(v) = b.violation {
                        finish!(Some(v));
                    }
                } else {
                    state.dialogue = d;
                }
                state.dialogue.as_mut().unwrap().pc += 1;
            }
            DialogueInstr::Emit { name, args } => {
                let ctx = EvalCtx {
                    prog,
                    state: &state,
                    post_state: None,
                    old_vars: state.dialogue.as_ref().map(|d| d.entry_vars.as_slice()),
                    quant_bindings: &[],
                    locals: &[],
                };
                match eval_emit_effect(prog, name, args, ctx, sink.collect_output) {
                    Ok(Some(eff)) => {
                        accum.events.push(name.clone());
                        accum.effects.push(eff);
                    }
                    Ok(None) => {}
                    Err(v) => finish!(Some(v)),
                }
                state.dialogue.as_mut().unwrap().pc += 1;
            }
            DialogueInstr::Assert(expr) => {
                let ok = match eval_bool_inner(
                    expr,
                    EvalCtx {
                        prog,
                        state: &state,
                        post_state: None,
                        old_vars: state.dialogue.as_ref().map(|d| d.entry_vars.as_slice()),
                        quant_bindings: &[],
                        locals: &[],
                    },
                    None,
                ) {
                    Ok(b) => b,
                    Err(viol) => finish!(Some(viol)),
                };
                if !ok {
                    finish!(Some(RuntimeViolation::AssertionFailed {
                        context: format!("dialogue node '{}'", node.title),
                    }));
                }
                state.dialogue.as_mut().unwrap().pc += 1;
            }
            DialogueInstr::Assume(expr) => {
                // Already recorded in CompiledProgram.assumptions (I6); evaluate and prune false branches
                // to match `IrActionStmt::Assume`.
                let ok = match eval_bool_inner(
                    expr,
                    EvalCtx {
                        prog,
                        state: &state,
                        post_state: None,
                        old_vars: state.dialogue.as_ref().map(|d| d.entry_vars.as_slice()),
                        quant_bindings: &[],
                        locals: &[],
                    },
                    None,
                ) {
                    Ok(b) => b,
                    Err(viol) => finish!(Some(viol)),
                };
                if !ok {
                    return;
                }
                state.dialogue.as_mut().unwrap().pc += 1;
            }
            DialogueInstr::RecordMatchArm { table_id, arm_idx } => {
                if let Some(cov) = sink.coverage.as_deref_mut() {
                    cov.match_arms_hit.push((*table_id, *arm_idx));
                }
                state.dialogue.as_mut().unwrap().pc += 1;
            }
            DialogueInstr::RecordInterjection { interjection_id } => {
                if let Some(cov) = sink.coverage.as_deref_mut() {
                    cov.interjections_hit.push(*interjection_id);
                }
                state.dialogue.as_mut().unwrap().pc += 1;
            }
            DialogueInstr::RecordPassiveCheck { passive_id } => {
                if let Some(cov) = sink.coverage.as_deref_mut() {
                    cov.passives_hit.push(*passive_id);
                }
                state.dialogue.as_mut().unwrap().pc += 1;
            }
            DialogueInstr::GuardOnce { once_bit, skip_pc } => {
                if state.once_choices.contains(*once_bit) {
                    state.dialogue.as_mut().unwrap().pc = *skip_pc;
                } else {
                    state.once_choices.set(*once_bit);
                    state.dialogue.as_mut().unwrap().pc += 1;
                }
            }
            DialogueInstr::UncoveredMatch { table_id } => {
                let viol = format_uncovered_match(
                    prog,
                    *table_id,
                    EvalCtx {
                        prog,
                        state: &state,
                        post_state: None,
                        old_vars: state.dialogue.as_ref().map(|d| d.entry_vars.as_slice()),
                        quant_bindings: &[],
                        locals: &[],
                    },
                );
                finish!(Some(viol));
            }
        }
    }

    let node_name = state
        .dialogue
        .as_ref()
        .map(|d| prog.nodes[d.node_id as usize].title.clone())
        .unwrap_or_default();
    finish!(Some(RuntimeViolation::DialogueStepLimitExceeded {
        node: node_name
    }));
}

pub(super) fn finish_or_return_dialogue(
    prog: &CompiledProgram,
    state: &mut WorldState,
) -> Option<RuntimeViolation> {
    let depth = state
        .dialogue
        .as_ref()
        .map(|d| v1::detour_depth(d.detour_stack))
        .unwrap_or(0);
    if depth > 0 {
        let d = state.dialogue.as_mut().unwrap();
        let ret_addr = v1::detour_top_packed(d.detour_stack);
        d.detour_stack = v1::detour_pop_packed(d.detour_stack);
        let (ret_node, ret_pc) = jaquay_kernel::decode_ret_addr(ret_addr);
        d.entry_measure = d.saved_measures.pop().flatten();
        d.node_id = ret_node;
        d.pc = ret_pc;
        None
    } else {
        exit_dialogue_and_check_ensures(prog, state)
    }
}

pub(super) fn exit_dialogue_and_check_ensures(
    prog: &CompiledProgram,
    state: &mut WorldState,
) -> Option<RuntimeViolation> {
    let cursor = state.dialogue.take()?;
    let entry_node = &prog.nodes[cursor.entry_node as usize];
    if let Some(ens) = &entry_node.ensures {
        let ectx = EvalCtx {
            prog,
            state,
            post_state: Some(state),
            old_vars: Some(&cursor.entry_vars),
            quant_bindings: &[],
            locals: &[],
        };
        match eval_bool(ens, ectx) {
            Ok(true) => {}
            Ok(false) => {
                return Some(RuntimeViolation::EnsuresFailed {
                    context: format!("dialogue node '{}'", entry_node.title),
                });
            }
            Err(v) => return Some(v),
        }
    }
    None
}

/// Evaluates an `EnterDialogue` or `ChooseDialogue` transition (with exact `outcomes` matching)
/// and returns the deduplicated list of `IrInterjection` IDs fired along that step.
/// Zero-state-cost side-channel helper for `jaquay tags`, `jaquay stats`, and `jaquay blindspots`.
pub fn interjections_fired_by_dialogue_step(
    prog: &CompiledProgram,
    state: &WorldState,
    label: &TransitionLabel,
) -> Vec<u16> {
    if prog.interjections.is_empty() {
        return Vec::new();
    }
    let mut cov = StepCoverage::default();
    match label {
        TransitionLabel::EnterDialogue { node_id, .. } => {
            let mut out = Vec::new();
            enter_dialogue_for_checker(prog, state, *node_id, &mut cov, &mut out);
        }
        TransitionLabel::ChooseDialogue {
            node_id,
            choice_idx,
            ..
        } => {
            let Some(cursor) = state.dialogue.as_ref() else {
                return Vec::new();
            };
            if cursor.node_id != *node_id {
                return Vec::new();
            }
            let node = &prog.nodes[cursor.node_id as usize];
            let Some(DialogueInstr::Choice { options }) = node.instrs.get(cursor.pc as usize) else {
                return Vec::new();
            };
            let Some(opt) = options.get(*choice_idx as usize) else {
                return Vec::new();
            };
            let mut next = state.clone();
            if let Some(bit) = opt.once_bit {
                next.once_choices.set(bit);
            }
            next.dialogue.as_mut().unwrap().pc = opt.target_pc;
            let _ = advance_dialogue_branches_inner(prog, next, false, Some(&mut cov));
        }
        _ => return Vec::new(),
    }
    cov.interjections_hit.sort_unstable();
    cov.interjections_hit.dedup();
    cov.interjections_hit
}

/// Evaluates an `ambient` dialogue node against `state` and returns the deduplicated list of
/// `IrInterjection` IDs fired without mutating `state`.
pub fn interjections_fired_by_ambient(
    prog: &CompiledProgram,
    state: &WorldState,
    node_id: u16,
) -> Vec<u16> {
    if prog.interjections.is_empty() {
        return Vec::new();
    }
    let mut cov = StepCoverage::default();
    let mut out = Vec::new();
    enter_dialogue_for_checker(prog, state, node_id, &mut cov, &mut out);
    cov.interjections_hit.sort_unstable();
    cov.interjections_hit.dedup();
    cov.interjections_hit
}

/// Evaluates an `EnterDialogue` or `ChooseDialogue` transition and returns the deduplicated list
/// of zero-state-cost `IrPassiveCheck` IDs fired along that step.
pub fn passives_fired_by_dialogue_step(
    prog: &CompiledProgram,
    state: &WorldState,
    label: &TransitionLabel,
) -> Vec<u16> {
    if prog.passive_checks.is_empty() {
        return Vec::new();
    }
    let mut cov = StepCoverage::default();
    match label {
        TransitionLabel::EnterDialogue { node_id, .. } => {
            let mut out = Vec::new();
            enter_dialogue_for_checker(prog, state, *node_id, &mut cov, &mut out);
        }
        TransitionLabel::ChooseDialogue {
            node_id,
            choice_idx,
            ..
        } => {
            let Some(cursor) = state.dialogue.as_ref() else {
                return Vec::new();
            };
            if cursor.node_id != *node_id {
                return Vec::new();
            }
            let node = &prog.nodes[cursor.node_id as usize];
            let Some(DialogueInstr::Choice { options }) = node.instrs.get(cursor.pc as usize) else {
                return Vec::new();
            };
            let Some(opt) = options.get(*choice_idx as usize) else {
                return Vec::new();
            };
            let mut next = state.clone();
            if let Some(bit) = opt.once_bit {
                next.once_choices.set(bit);
            }
            next.dialogue.as_mut().unwrap().pc = opt.target_pc;
            let _ = advance_dialogue_branches_inner(prog, next, false, Some(&mut cov));
        }
        _ => return Vec::new(),
    }
    cov.passives_hit.sort_unstable();
    cov.passives_hit.dedup();
    cov.passives_hit
}

/// Evaluates an `ambient` dialogue node against `state` and returns the deduplicated list of
/// `IrPassiveCheck` IDs fired without mutating `state`.
pub fn passives_fired_by_ambient(
    prog: &CompiledProgram,
    state: &WorldState,
    node_id: u16,
) -> Vec<u16> {
    if prog.passive_checks.is_empty() {
        return Vec::new();
    }
    let mut cov = StepCoverage::default();
    let mut out = Vec::new();
    enter_dialogue_for_checker(prog, state, node_id, &mut cov, &mut out);
    cov.passives_hit.sort_unstable();
    cov.passives_hit.dedup();
    cov.passives_hit
}
