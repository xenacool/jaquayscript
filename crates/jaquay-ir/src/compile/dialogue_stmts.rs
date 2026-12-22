//! Lowering for Yarn dialogue statements, interjections, and passive/anti-passive voice checks.

use super::*;
use crate::bitset::{BitSet256, MAX_BITSET_BITS};
use crate::{ir_program::*, ir_stmts::*, ir_values::*};
use jaquay_lang::*;


pub(super) fn lower_dialogue_stmts(
    sym: &mut SymTab,
    actions: &[IrAction],
    node_id: u16,
    stmts: &[DialogueStmt],
    modifies_mask: BitSet256,
    ctx_label: &str,
    out: &mut Vec<DialogueInstr>,
) -> Result<(), CompileError> {
    let ctx = ExprCtx {
        allow_primed: false,
        allow_old: false,
        quant_env: &[],
        locals: NO_LOCALS,
        let_env: NO_LETS,
        record_lets: NO_RECORD_LETS,
    };
    for s in stmts {
        match s {
            DialogueStmt::Line {
                speaker,
                text,
                interpolations,
                tags,
                line_id,
            } => {
                let mut ir_interps = Vec::new();
                for ie in interpolations {
                    let (e, _) = lower_expr(sym, ie, ctx)?;
                    ir_interps.push(e);
                }
                out.push(DialogueInstr::Line {
                    speaker: speaker.clone(),
                    text: text.clone(),
                    interpolations: ir_interps,
                    tags: tags.clone(),
                    line_id: line_id.clone(),
                });
            }
            DialogueStmt::Set { var, op, expr } => {
                if sym.ambient_nodes.contains(node_id as u32) {
                    return Err(CompileError::Check(format!(
                        "{ctx_label}: ambient read-only dialogue node cannot mutate state via `<<set {var} ...>>`"
                    )));
                }
                if let Some((rec_name, field_vids)) = sym.record_vars.get(var).cloned() {
                    if *op != AssignOp::Assign {
                        return Err(CompileError::Check(format!(
                            "{ctx_label}: compound assignment {op:?} is not valid on record '{var}'"
                        )));
                    }
                    let (rhs_rec, rhs_fields) = lower_record_expr(sym, expr, ctx, Some(&rec_name))?;
                    if rhs_rec != rec_name {
                        return Err(CompileError::Check(format!(
                            "{ctx_label}: cannot assign record '{rhs_rec}' to '{var}' of record '{rec_name}'"
                        )));
                    }
                    let mut written_mask = BitSet256::EMPTY;
                    for ((fname, vid), (_, field_ir, field_ty)) in
                        field_vids.iter().zip(rhs_fields)
                    {
                        if field_ir == IrExpr::Var(*vid) {
                            continue;
                        }
                        if !modifies_mask.contains(*vid as u32) {
                            return Err(CompileError::Check(format!(
                                "{ctx_label}: `<<set {var} ...>>` mutates '{var}.{fname}' without listing '{var}' or '{var}.{fname}' in `modifies:` (Hard-Core Invariant I3)"
                            )));
                        }
                        if ir_expr_reads_var_mask(&field_ir).intersects(written_mask) {
                            return Err(CompileError::Check(format!(
                                "{ctx_label}: record assignment to '{var}.{fname}' reads an earlier-updated field of '{var}' (cross-field aliasing hazard)"
                            )));
                        }
                        let vty = sym.vars[*vid as usize].ty.clone();
                        check_assign_types(&vty, AssignOp::Assign, &field_ty, &format!("{var}.{fname}"), ctx_label)?;
                        written_mask.set(*vid as u32);
                        out.push(DialogueInstr::Set {
                            var_id: *vid,
                            op: AssignOp::Assign,
                            expr: field_ir,
                        });
                    }
                    continue;
                }
                let v = sym.lookup_var(var)?.clone();
                if !modifies_mask.contains(v.id as u32) {
                    return Err(CompileError::Check(format!(
                        "{ctx_label}: `<<set {var} ...>>` mutates '{var}' without listing it in `modifies:` (Hard-Core Invariant I3)"
                    )));
                }
                let (ir_e, ety) = lower_expr_hint(sym, expr, ctx, Some(&v.ty))?;
                check_assign_types(&v.ty, *op, &ety, var, ctx_label)?;
                out.push(DialogueInstr::Set {
                    var_id: v.id,
                    op: *op,
                    expr: ir_e,
                });
            }
            DialogueStmt::SetField {
                var,
                field,
                op,
                expr,
            } => {
                if sym.ambient_nodes.contains(node_id as u32) {
                    return Err(CompileError::Check(format!(
                        "{ctx_label}: ambient read-only dialogue node cannot mutate state via `<<set {var}.{field} ...>>`"
                    )));
                }
                let flat_name = format!("{var}.{field}");
                let v = sym.lookup_var(&flat_name).map_err(|_| {
                    CompileError::Check(format!(
                        "{ctx_label}: unknown record or actor field '{flat_name}'"
                    ))
                })?.clone();
                if !modifies_mask.contains(v.id as u32) {
                    return Err(CompileError::Check(format!(
                        "{ctx_label}: `<<set {flat_name} ...>>` mutates '{flat_name}' without listing '{var}' or '{flat_name}' in `modifies:` (Hard-Core Invariant I3)"
                    )));
                }
                let (ir_e, ety) = lower_expr_hint(sym, expr, ctx, Some(&v.ty))?;
                check_assign_types(&v.ty, *op, &ety, &flat_name, ctx_label)?;
                out.push(DialogueInstr::Set {
                    var_id: v.id,
                    op: *op,
                    expr: ir_e,
                });
                if field == "status"
                    && let Some(&aid) = sym.actor_by_name.get(var)
                {
                    maybe_emit_party_cleanup_dialogue(sym, aid, modifies_mask, ctx_label, out)?;
                }
            }
            DialogueStmt::KillActor(actor_expr) => {
                lower_kill_actor_dialogue(sym, node_id, actor_expr, modifies_mask, ctx, ctx_label, out)?;
            }
            DialogueStmt::MoveActor { actor, target } => {
                lower_move_actor_dialogue(sym, node_id, actor, target, modifies_mask, ctx, ctx_label, out)?;
            }
            DialogueStmt::RecruitActor(actor_expr) => {
                lower_recruit_actor_dialogue(sym, node_id, actor_expr, modifies_mask, ctx, ctx_label, out)?;
            }
            DialogueStmt::DismissActor(actor_expr) => {
                lower_dismiss_actor_dialogue(sym, node_id, actor_expr, modifies_mask, ctx, ctx_label, out)?;
            }
            DialogueStmt::TickClock { clock, delta } => {
                lower_tick_clock_dialogue(
                    sym,
                    node_id,
                    clock,
                    delta.as_ref(),
                    modifies_mask,
                    ctx,
                    ctx_label,
                    out,
                )?;
            }
            DialogueStmt::RestClock { clock, delta } => {
                lower_rest_clock_dialogue(
                    sym,
                    node_id,
                    clock,
                    delta.as_ref(),
                    modifies_mask,
                    ctx,
                    ctx_label,
                    out,
                )?;
            }
            DialogueStmt::Interject {
                actor,
                cond,
                once,
                body,
                line,
            } => {
                lower_single_interjection(
                    sym,
                    actions,
                    node_id,
                    InterjectionSpec {
                        actor_name: actor,
                        slot: None,
                        cond: cond.as_ref(),
                        once: *once,
                        body,
                        line: *line,
                        source_file: None,
                    },
                    ctx,
                    ctx_label,
                    out,
                )?;
            }
            DialogueStmt::InterjectSlot {
                name,
                max_triggers,
                line: _,
            } => {
                sym.used_slots.insert(name.clone());
                let hooks = sym.slot_hooks.get(name).cloned().unwrap_or_default();
                let priority_one = *max_triggers == Some(1);
                let mut slot_end_jumps = Vec::new();
                for hook in &hooks {
                    let jump_slot = lower_single_interjection(
                        sym,
                        actions,
                        node_id,
                        InterjectionSpec {
                            actor_name: &hook.actor,
                            slot: Some(name.clone()),
                            cond: hook.cond.as_ref(),
                            once: hook.once,
                            body: &hook.body,
                            line: hook.line,
                            source_file: hook.source_file.clone(),
                        },
                        ctx,
                        ctx_label,
                        out,
                    )?;
                    if priority_one {
                        slot_end_jumps.push(jump_slot);
                    }
                }
                if priority_one {
                    let slot_end_pc = out.len() as u16;
                    for jmp_idx in slot_end_jumps {
                        out[jmp_idx] = DialogueInstr::Goto(slot_end_pc);
                    }
                }
            }
            DialogueStmt::SetIndex { var, key, op, expr } => {
                if sym.ambient_nodes.contains(node_id as u32) {
                    return Err(CompileError::Check(format!(
                        "{ctx_label}: ambient read-only dialogue node cannot mutate state via `<<set {var}[..] ...>>`"
                    )));
                }
                let v = sym.lookup_var(var)?.clone();
                if !modifies_mask.contains(v.id as u32) {
                    return Err(CompileError::Check(format!(
                        "{ctx_label}: `<<set {var}[..] ...>>` mutates '{var}' without listing it in `modifies:` (Hard-Core Invariant I3)"
                    )));
                }
                let (ir_k, ir_e) = lower_index_assign(sym, &v, key, *op, expr, ctx, ctx_label)?;
                out.push(DialogueInstr::SetIndex {
                    var_id: v.id,
                    key: ir_k,
                    op: *op,
                    expr: ir_e,
                });
            }
            DialogueStmt::If {
                branches,
                else_body,
            } => {
                let mut end_jumps = Vec::new();
                for (cond, body) in branches {
                    let (ir_c, cty) = lower_expr(sym, cond, ctx)?;
                    if cty != IrType::Bool {
                        return Err(CompileError::Check(format!(
                            "{ctx_label}: <<if>> condition must be bool"
                        )));
                    }
                    let jif_idx = out.len();
                    out.push(DialogueInstr::JumpIfFalse {
                        cond: ir_c,
                        target_pc: 0,
                    });
                    lower_dialogue_stmts(
                        sym,
                        actions,
                        node_id,
                        body,
                        modifies_mask,
                        ctx_label,
                        out,
                    )?;
                    let end_jmp = out.len();
                    out.push(DialogueInstr::Goto(0));
                    end_jumps.push(end_jmp);
                    let next_pc = out.len() as u16;
                    if let DialogueInstr::JumpIfFalse { target_pc, .. } = &mut out[jif_idx] {
                        *target_pc = next_pc;
                    }
                }
                lower_dialogue_stmts(
                    sym,
                    actions,
                    node_id,
                    else_body,
                    modifies_mask,
                    ctx_label,
                    out,
                )?;
                let after_pc = out.len() as u16;
                for jmp_idx in end_jumps {
                    out[jmp_idx] = DialogueInstr::Goto(after_pc);
                }
            }
            DialogueStmt::Match {
                scrutinees,
                exhaustive_reachable,
                arms,
                default_body,
                has_default,
            } => {
                if *exhaustive_reachable && *has_default {
                    return Err(CompileError::Check(format!(
                        "{ctx_label}: `<<match ... exhaustive_reachable>>` forbids `<<default>>`; handle every reachable combination explicitly"
                    )));
                }
                if scrutinees.is_empty() {
                    return Err(CompileError::Check(format!(
                        "{ctx_label}: `<<match>>` requires at least one scrutinee"
                    )));
                }
                let mut ir_scruts = Vec::with_capacity(scrutinees.len());
                let mut scrut_tys = Vec::with_capacity(scrutinees.len());
                for sc in scrutinees {
                    let (is, sty) = lower_expr(sym, sc, ctx)?;
                    ir_scruts.push(is);
                    scrut_tys.push(sty);
                }
                let table_id = sym.reaction_tables.len() as u16;
                let mut ir_arms_meta = Vec::with_capacity(arms.len());
                let mut seen_pats: Vec<Vec<Option<Value>>> = Vec::new();
                for (pats, _) in arms {
                    if pats.len() != scrutinees.len() {
                        return Err(CompileError::Check(format!(
                            "{ctx_label}: <<case>> has {} pattern(s), expected {}",
                            pats.len(),
                            scrutinees.len()
                        )));
                    }
                    let mut vals = Vec::with_capacity(pats.len());
                    for (p, sty) in pats.iter().zip(scrut_tys.iter()) {
                        vals.push(lower_match_pattern_val(sym, p, sty)?);
                    }
                    let pat_label = format_match_pattern_label(pats);
                    if seen_pats.contains(&vals) {
                        return Err(CompileError::Check(format!(
                            "{ctx_label}: duplicate <<case {pat_label}>> arm"
                        )));
                    }
                    seen_pats.push(vals.clone());
                    let cond = build_tuple_arm_cond(&ir_scruts, &vals);
                    ir_arms_meta.push(IrReactionArm {
                        pattern_label: pat_label,
                        values: vals,
                        cond,
                    });
                }
                let arm_conds: Vec<IrExpr> = ir_arms_meta.iter().map(|a| a.cond.clone()).collect();
                sym.reaction_tables.push(IrReactionTable {
                    id: table_id,
                    name: ctx_label.to_string(),
                    node_id: Some(node_id),
                    scrutinee_types: scrut_tys,
                    scrutinees: ir_scruts,
                    arms: ir_arms_meta,
                    has_default: *has_default,
                    exhaustive_reachable: *exhaustive_reachable,
                });
                let mut end_jumps = Vec::new();
                for (arm_idx, ((_, body), cond)) in arms.iter().zip(arm_conds).enumerate() {
                    let jif_idx = out.len();
                    out.push(DialogueInstr::JumpIfFalse {
                        cond,
                        target_pc: 0,
                    });
                    out.push(DialogueInstr::RecordMatchArm {
                        table_id,
                        arm_idx: arm_idx as u16,
                    });
                    lower_dialogue_stmts(
                        sym,
                        actions,
                        node_id,
                        body,
                        modifies_mask,
                        ctx_label,
                        out,
                    )?;
                    let end_jmp = out.len();
                    out.push(DialogueInstr::Goto(0));
                    end_jumps.push(end_jmp);
                    let next_pc = out.len() as u16;
                    if let DialogueInstr::JumpIfFalse { target_pc, .. } = &mut out[jif_idx] {
                        *target_pc = next_pc;
                    }
                }
                if *has_default {
                    lower_dialogue_stmts(
                        sym,
                        actions,
                        node_id,
                        default_body,
                        modifies_mask,
                        ctx_label,
                        out,
                    )?;
                } else {
                    out.push(DialogueInstr::UncoveredMatch { table_id });
                }
                let after_pc = out.len() as u16;
                for jmp_idx in end_jumps {
                    out[jmp_idx] = DialogueInstr::Goto(after_pc);
                }
            }
            DialogueStmt::Jump(target) => {
                let &tid = sym.node_by_name.get(target).ok_or_else(|| {
                    CompileError::Check(format!(
                        "{ctx_label}: <<jump {target}>> targets unknown dialogue node"
                    ))
                })?;
                if sym.ambient_nodes.contains(node_id as u32)
                    && !sym.ambient_nodes.contains(tid as u32)
                {
                    return Err(CompileError::Check(format!(
                        "{ctx_label}: ambient read-only dialogue node cannot <<jump {target}>> to non-ambient node"
                    )));
                }
                out.push(DialogueInstr::JumpNode(tid));
            }
            DialogueStmt::Detour(target) => {
                let &tid = sym.node_by_name.get(target).ok_or_else(|| {
                    CompileError::Check(format!(
                        "{ctx_label}: <<detour {target}>> targets unknown dialogue node"
                    ))
                })?;
                if sym.ambient_nodes.contains(node_id as u32)
                    && !sym.ambient_nodes.contains(tid as u32)
                {
                    return Err(CompileError::Check(format!(
                        "{ctx_label}: ambient read-only dialogue node cannot <<detour {target}>> to non-ambient node"
                    )));
                }
                let ret_pc = (out.len() + 1) as u16;
                out.push(DialogueInstr::DetourNode {
                    target_node: tid,
                    return_pc: ret_pc,
                });
            }
            DialogueStmt::Return => out.push(DialogueInstr::Return),
            DialogueStmt::Stop => out.push(DialogueInstr::Stop),
            DialogueStmt::DoAction(name) => {
                if sym.ambient_nodes.contains(node_id as u32) {
                    return Err(CompileError::Check(format!(
                        "{ctx_label}: ambient read-only dialogue node cannot invoke `<<do {name}>>`"
                    )));
                }
                let &aid = sym.action_by_name.get(name).ok_or_else(|| {
                    CompileError::Check(format!(
                        "{ctx_label}: <<do {name}>> targets unknown action"
                    ))
                })?;
                if !actions[aid as usize].modifies_mask.is_subset_of(modifies_mask) {
                    return Err(CompileError::Check(format!(
                        "{ctx_label}: <<do {name}>> modifies variables not declared in node's `modifies:`"
                    )));
                }
                if !actions[aid as usize].params.is_empty() {
                    return Err(CompileError::Check(format!(
                        "{ctx_label}: <<do {name}>> requires {} argument(s): use <<do {name}(...)>>",
                        actions[aid as usize].params.len()
                    )));
                }
                out.push(DialogueInstr::DoAction(aid));
            }
            DialogueStmt::DoActionWith(name, args) => {
                if sym.ambient_nodes.contains(node_id as u32) {
                    return Err(CompileError::Check(format!(
                        "{ctx_label}: ambient read-only dialogue node cannot invoke `<<do {name}(...)>>`"
                    )));
                }
                let &aid = sym.action_by_name.get(name).ok_or_else(|| {
                    CompileError::Check(format!(
                        "{ctx_label}: <<do {name}(..)>> targets unknown action"
                    ))
                })?;
                let act = &actions[aid as usize];
                if !act.modifies_mask.is_subset_of(modifies_mask) {
                    return Err(CompileError::Check(format!(
                        "{ctx_label}: <<do {name}(..)>> modifies variables not declared in node's `modifies:`"
                    )));
                }
                if args.len() != act.params.len() {
                    return Err(CompileError::Check(format!(
                        "{ctx_label}: <<do {name}(..)>> expects {} argument(s), got {}",
                        act.params.len(),
                        args.len()
                    )));
                }
                let mut ir_args = Vec::new();
                for (a, p) in args.iter().zip(act.params.iter()) {
                    let (ia, aty) = lower_expr(sym, a, ctx)?;
                    if !types_compatible(&p.ty, &aty) {
                        return Err(CompileError::Check(format!(
                            "{ctx_label}: <<do {name}(..)>> argument for '{}' has type {aty:?}, expected {:?}",
                            p.name, p.ty
                        )));
                    }
                    ir_args.push(ia);
                }
                out.push(DialogueInstr::DoActionWith {
                    action_id: aid,
                    args: ir_args,
                });
            }
            DialogueStmt::Emit { name, args } => {
                sym.events.insert(name.clone());
                let mut ir_args = Vec::with_capacity(args.len());
                for a in args {
                    match a {
                        EmitArg::Str(s) => ir_args.push(IrEmitArg::Str(s.clone())),
                        EmitArg::Expr(e) => {
                            let (ie, ty) = lower_expr(sym, e, ctx)?;
                            ir_args.push(IrEmitArg::Expr { expr: ie, ty });
                        }
                    }
                }
                out.push(DialogueInstr::Emit {
                    name: name.clone(),
                    args: ir_args,
                });
            }
            DialogueStmt::Assert(e) => {
                let (ir_e, ty) = lower_expr(sym, e, ctx)?;
                if ty != IrType::Bool {
                    return Err(CompileError::Check(format!(
                        "{ctx_label}: <<assert>> must be bool"
                    )));
                }
                out.push(DialogueInstr::Assert(ir_e));
            }
            DialogueStmt::Assume(e) => {
                let (ir_e, ty) = lower_expr(sym, e, ctx)?;
                if ty != IrType::Bool {
                    return Err(CompileError::Check(format!(
                        "{ctx_label}: <<assume>> must be bool"
                    )));
                }
                sym.assumptions
                    .push(format!("{ctx_label}: <<assume {e:?}>>"));
                out.push(DialogueInstr::Assume(ir_e));
            }
            DialogueStmt::ChoiceGroup(choices) => {
                let choice_idx = out.len();
                out.push(DialogueInstr::Choice {
                    options: Vec::new(),
                });
                let mut ir_opts = Vec::new();
                let mut end_jumps = Vec::new();
                for ch in choices {
                    let cond = match &ch.cond {
                        Some(c) => {
                            let (ic, ty) = lower_expr(sym, c, ctx)?;
                            if ty != IrType::Bool {
                                return Err(CompileError::Check(format!(
                                    "{ctx_label}: choice '{}' <<if>> condition must be bool",
                                    ch.label
                                )));
                            }
                            Some(ic)
                        }
                        None => None,
                    };
                    let once_bit = if ch.once {
                        if sym.ambient_nodes.contains(node_id as u32) {
                            return Err(CompileError::Check(format!(
                                "{ctx_label}: ambient read-only dialogue node cannot use `<<once>>` on choice '{}'",
                                ch.label
                            )));
                        }
                        let bit = sym.once_choice_count;
                        if (bit as usize) >= MAX_BITSET_BITS {
                            return Err(CompileError::Check(format!(
                                "at most {MAX_BITSET_BITS} <<once>> choices supported by BitSet256"
                            )));
                        }
                        sym.once_choice_count += 1;
                        Some(bit)
                    } else {
                        None
                    };
                    let target_pc = out.len() as u16;
                    lower_dialogue_stmts(
                        sym,
                        actions,
                        node_id,
                        &ch.body,
                        modifies_mask,
                        ctx_label,
                        out,
                    )?;
                    // Automatically bind White/Red check lock gating to this choice when the
                    // choice's entry instruction is a lockable `InlineCheck`.
                    let check_id = match out.get(target_pc as usize) {
                        Some(DialogueInstr::InlineCheck { check_id, .. })
                            if !matches!(
                                sym.inline_checks[*check_id as usize].kind,
                                IrInlineCheckKind::Passive
                            ) =>
                        {
                            Some(*check_id)
                        }
                        _ => None,
                    };
                    ir_opts.push(IrChoiceOption {
                        label: ch.label.clone(),
                        cond,
                        once_bit,
                        check_id,
                        target_pc,
                    });
                    let jmp_idx = out.len();
                    out.push(DialogueInstr::Goto(0));
                    end_jumps.push(jmp_idx);
                }
                let after_pc = out.len() as u16;
                for j in end_jumps {
                    out[j] = DialogueInstr::Goto(after_pc);
                }
                out[choice_idx] = DialogueInstr::Choice { options: ir_opts };
            }
            DialogueStmt::InlineCheck {
                name,
                kind,
                pass_prob,
                prob_rules,
                modifiers,
                pass_body,
                fail_body,
            } => {
                if sym.ambient_nodes.contains(node_id as u32)
                    && !matches!(kind, InlineCheckKind::Passive)
                {
                    return Err(CompileError::Check(format!(
                        "{ctx_label}: ambient read-only dialogue node cannot use stateful Red/White check '{name}' (only passive <<check>> is allowed)"
                    )));
                }
                if !sym.inline_check_names.insert(name.clone()) {
                    return Err(CompileError::Check(format!(
                        "{ctx_label}: duplicate inline check name '{name}'"
                    )));
                }
                let mut ir_prob_rules = Vec::with_capacity(prob_rules.len());
                for rule in prob_rules {
                    let (rc, rty) = lower_expr(sym, &rule.cond, ctx)?;
                    if rty != IrType::Bool {
                        return Err(CompileError::Check(format!(
                            "{ctx_label}: check '{name}' `prob_when` condition must be bool, got {rty:?}"
                        )));
                    }
                    ir_prob_rules.push(IrCheckProbRule {
                        cond: rc,
                        num: rule.num,
                        den: rule.den,
                    });
                }
                let mut ir_modifiers = Vec::with_capacity(modifiers.len());
                for m in modifiers {
                    let (mc, mty) = lower_expr(sym, &m.cond, ctx)?;
                    if mty != IrType::Bool {
                        return Err(CompileError::Check(format!(
                            "{ctx_label}: check '{name}' modifier `when` condition must be bool, got {mty:?}"
                        )));
                    }
                    ir_modifiers.push(IrCheckModifier {
                        delta_num: m.delta_num,
                        delta_den: m.delta_den,
                        label: m.label.clone(),
                        cond: mc,
                    });
                }
                let ir_kind = match kind {
                    InlineCheckKind::Passive => IrInlineCheckKind::Passive,
                    InlineCheckKind::Red => IrInlineCheckKind::Red,
                    InlineCheckKind::White {
                        watermark,
                        reopen_on,
                        reopen_on_mods,
                    } => {
                        let (wm_ir, wm_ty) = lower_expr(sym, watermark, ctx)?;
                        if !is_int_type(&wm_ty) {
                            return Err(CompileError::Check(format!(
                                "{ctx_label}: white check '{name}' watermark expression must evaluate to int, got {wm_ty:?}"
                            )));
                        }
                        let mut triggers = Vec::new();
                        let mut bool_count = 0usize;
                        for tr in reopen_on {
                            let (tr_ir, tr_ty) = lower_expr(sym, tr, ctx)?;
                            if tr_ty == IrType::Bool {
                                let item = IrReopenTrigger::Bool(tr_ir);
                                if !triggers.contains(&item) {
                                    bool_count += 1;
                                    triggers.push(item);
                                }
                            } else if is_int_type(&tr_ty) {
                                let item = IrReopenTrigger::Int(tr_ir);
                                if !triggers.contains(&item) {
                                    triggers.push(item);
                                }
                            } else {
                                return Err(CompileError::Check(format!(
                                    "{ctx_label}: white check '{name}' `reopen_on` expression must be bool or int, got {tr_ty:?}"
                                )));
                            }
                        }
                        if *reopen_on_mods {
                            for m in &ir_modifiers {
                                if m.delta_num > 0 {
                                    let item = IrReopenTrigger::Bool(m.cond.clone());
                                    if !triggers.contains(&item) {
                                        bool_count += 1;
                                        triggers.push(item);
                                    }
                                }
                            }
                        }
                        if bool_count > 64 {
                            return Err(CompileError::Check(format!(
                                "{ctx_label}: white check '{name}' has {bool_count} boolean `reopen_on` triggers (maximum 64 supported)"
                            )));
                        }
                        IrInlineCheckKind::White {
                            watermark: wm_ir,
                            reopen_triggers: triggers,
                        }
                    }
                };
                let cid = sym.inline_checks.len() as u16;
                sym.inline_checks.push(IrInlineCheck {
                    id: cid,
                    name: name.clone(),
                    node_id,
                    kind: ir_kind,
                    pass_prob: *pass_prob,
                    prob_rules: ir_prob_rules,
                    modifiers: ir_modifiers,
                });
                let chk_idx = out.len();
                out.push(DialogueInstr::InlineCheck {
                    check_id: cid,
                    pass_pc: 0,
                    fail_pc: 0,
                });
                let pass_pc = out.len() as u16;
                lower_dialogue_stmts(
                    sym,
                    actions,
                    node_id,
                    pass_body,
                    modifies_mask,
                    ctx_label,
                    out,
                )?;
                let pass_end_jmp = out.len();
                out.push(DialogueInstr::Goto(0));
                let fail_pc = out.len() as u16;
                lower_dialogue_stmts(
                    sym,
                    actions,
                    node_id,
                    fail_body,
                    modifies_mask,
                    ctx_label,
                    out,
                )?;
                let after_pc = out.len() as u16;
                out[pass_end_jmp] = DialogueInstr::Goto(after_pc);
                out[chk_idx] = DialogueInstr::InlineCheck {
                    check_id: cid,
                    pass_pc,
                    fail_pc,
                };
            }
            DialogueStmt::PassiveCheck {
                name,
                kind,
                cond,
                body,
                line,
            } => {
                check_passive_body_pure(sym, body, ctx_label)?;
                let saved_tags = std::mem::take(&mut *sym.active_tag_refs.borrow_mut());
                let (guard, gty) = lower_expr(sym, cond, ctx)?;
                if gty != IrType::Bool {
                    *sym.active_tag_refs.borrow_mut() = saved_tags;
                    return Err(CompileError::Check(format!(
                        "{ctx_label}: passive/antipassive check '{name}' `when` guard must be bool, got {gty:?}"
                    )));
                }
                let passive_id = sym.passive_checks.len() as u16;
                let jif_idx = out.len();
                out.push(DialogueInstr::JumpIfFalse {
                    cond: guard.clone(),
                    target_pc: 0,
                });
                out.push(DialogueInstr::RecordPassiveCheck { passive_id });
                let lower_res = lower_dialogue_stmts(
                    sym,
                    actions,
                    node_id,
                    body,
                    BitSet256::EMPTY,
                    ctx_label,
                    out,
                );
                let passive_tags: Vec<u16> = sym.active_tag_refs.borrow().iter().copied().collect();
                {
                    let mut refs = sym.active_tag_refs.borrow_mut();
                    for t in saved_tags {
                        refs.insert(t);
                    }
                }
                lower_res?;
                let after_pc = out.len() as u16;
                if let DialogueInstr::JumpIfFalse { target_pc, .. } = &mut out[jif_idx] {
                    *target_pc = after_pc;
                }
                sym.passive_checks.push(IrPassiveCheck {
                    id: passive_id,
                    name: name.clone(),
                    kind: *kind,
                    node_id,
                    guard,
                    direct_tag_refs: passive_tags,
                    line: *line,
                    source_file: None,
                });
            }
        }
    }
    Ok(())
}

pub(super) fn check_interjection_body_pure(stmts: &[DialogueStmt], ctx_label: &str) -> Result<(), CompileError> {
    for st in stmts {
        match st {
            DialogueStmt::Line { .. }
            | DialogueStmt::Emit { .. }
            | DialogueStmt::Assert(_)
            | DialogueStmt::Assume(_) => {}
            DialogueStmt::If { branches, else_body } => {
                for (_, b) in branches {
                    check_interjection_body_pure(b, ctx_label)?;
                }
                check_interjection_body_pure(else_body, ctx_label)?;
            }
            DialogueStmt::Match { arms, default_body, .. } => {
                for (_, b) in arms {
                    check_interjection_body_pure(b, ctx_label)?;
                }
                check_interjection_body_pure(default_body, ctx_label)?;
            }
            DialogueStmt::InlineCheck {
                name,
                kind,
                pass_body,
                fail_body,
                ..
            } => {
                if !matches!(kind, InlineCheckKind::Passive) {
                    return Err(CompileError::Check(format!(
                        "{ctx_label}: companion interjection cannot use stateful Red/White check '{name}' (only passive <<check>> is allowed — Invariant I-Interject1)"
                    )));
                }
                check_interjection_body_pure(pass_body, ctx_label)?;
                check_interjection_body_pure(fail_body, ctx_label)?;
            }
            DialogueStmt::Set { .. }
            | DialogueStmt::SetField { .. }
            | DialogueStmt::SetIndex { .. }
            | DialogueStmt::DoAction(_)
            | DialogueStmt::DoActionWith(_, _)
            | DialogueStmt::KillActor(_)
            | DialogueStmt::MoveActor { .. }
            | DialogueStmt::RecruitActor(_)
            | DialogueStmt::DismissActor(_)
            | DialogueStmt::TickClock { .. }
            | DialogueStmt::RestClock { .. } => {
                return Err(CompileError::Check(format!(
                    "{ctx_label}: companion interjection is read-only and cannot mutate state or invoke actions (Invariant I-Interject1)"
                )));
            }
            DialogueStmt::Jump(_)
            | DialogueStmt::Detour(_)
            | DialogueStmt::Return
            | DialogueStmt::Stop
            | DialogueStmt::ChoiceGroup(_) => {
                return Err(CompileError::Check(format!(
                    "{ctx_label}: companion interjection cannot present choices or transfer dialogue control flow (Invariant I-Interject1)"
                )));
            }
            DialogueStmt::Interject { .. } | DialogueStmt::InterjectSlot { .. } => {
                return Err(CompileError::Check(format!(
                    "{ctx_label}: companion interjection blocks cannot be nested"
                )));
            }
            DialogueStmt::PassiveCheck { body, .. } => {
                check_interjection_body_pure(body, ctx_label)?;
            }
        }
    }
    Ok(())
}

pub(super) fn check_passive_body_pure(
    sym: &SymTab,
    stmts: &[DialogueStmt],
    ctx_label: &str,
) -> Result<(), CompileError> {
    for st in stmts {
        match st {
            DialogueStmt::Line { .. }
            | DialogueStmt::Emit { .. }
            | DialogueStmt::Assert(_)
            | DialogueStmt::Assume(_) => {}
            DialogueStmt::If { branches, else_body } => {
                for (_, b) in branches {
                    check_passive_body_pure(sym, b, ctx_label)?;
                }
                check_passive_body_pure(sym, else_body, ctx_label)?;
            }
            DialogueStmt::Match { arms, default_body, .. } => {
                for (_, b) in arms {
                    check_passive_body_pure(sym, b, ctx_label)?;
                }
                check_passive_body_pure(sym, default_body, ctx_label)?;
            }
            DialogueStmt::PassiveCheck { body, .. } => {
                check_passive_body_pure(sym, body, ctx_label)?;
            }
            DialogueStmt::InlineCheck {
                name,
                kind,
                pass_body,
                fail_body,
                ..
            } => {
                if !matches!(kind, InlineCheckKind::Passive) {
                    return Err(CompileError::Check(format!(
                        "{ctx_label}: <<passive>>/<<antipassive>> block is read-only and cannot use stateful Red/White check '{name}' (Invariant I-Passive2)"
                    )));
                }
                check_passive_body_pure(sym, pass_body, ctx_label)?;
                check_passive_body_pure(sym, fail_body, ctx_label)?;
            }
            DialogueStmt::Jump(target) | DialogueStmt::Detour(target) => {
                let is_amb = sym
                    .node_by_name
                    .get(target)
                    .is_some_and(|&tid| sym.ambient_nodes.contains(tid as u32));
                if !is_amb {
                    return Err(CompileError::Check(format!(
                        "{ctx_label}: <<passive>>/<<antipassive>> block can only <<jump>>/<<detour>> to an `ambient: true` node, not '{target}' (Invariant I-Passive2)"
                    )));
                }
            }
            DialogueStmt::Set { .. }
            | DialogueStmt::SetField { .. }
            | DialogueStmt::SetIndex { .. }
            | DialogueStmt::DoAction(_)
            | DialogueStmt::DoActionWith(_, _)
            | DialogueStmt::KillActor(_)
            | DialogueStmt::MoveActor { .. }
            | DialogueStmt::RecruitActor(_)
            | DialogueStmt::DismissActor(_)
            | DialogueStmt::TickClock { .. }
            | DialogueStmt::RestClock { .. } => {
                return Err(CompileError::Check(format!(
                    "{ctx_label}: <<passive>>/<<antipassive>> block is read-only and cannot mutate state or invoke actions (Invariant I-Passive2)"
                )));
            }
            DialogueStmt::Return
            | DialogueStmt::Stop
            | DialogueStmt::ChoiceGroup(_)
            | DialogueStmt::Interject { .. }
            | DialogueStmt::InterjectSlot { .. } => {
                return Err(CompileError::Check(format!(
                    "{ctx_label}: <<passive>>/<<antipassive>> block cannot present choices, interjections, or terminate dialogue (Invariant I-Passive2)"
                )));
            }
        }
    }
    Ok(())
}

struct InterjectionSpec<'a> {
    actor_name: &'a str,
    slot: Option<String>,
    cond: Option<&'a Expr>,
    once: bool,
    body: &'a [DialogueStmt],
    line: usize,
    source_file: Option<String>,
}

fn lower_single_interjection(
    sym: &mut SymTab,
    actions: &[IrAction],
    node_id: u16,
    spec: InterjectionSpec<'_>,
    ctx: ExprCtx<'_>,
    ctx_label: &str,
    out: &mut Vec<DialogueInstr>,
) -> Result<usize, CompileError> {
    let InterjectionSpec {
        actor_name,
        slot,
        cond,
        once,
        body,
        line,
        source_file,
    } = spec;
    let &actor_id = sym.actor_by_name.get(actor_name).ok_or_else(|| {
        CompileError::Check(format!(
            "{ctx_label}: interjection references unknown actor '{actor_name}'"
        ))
    })?;
    if once && sym.ambient_nodes.contains(node_id as u32) {
        return Err(CompileError::Check(format!(
            "{ctx_label}: ambient read-only dialogue node cannot use stateful `once` on interjection for '{actor_name}'"
        )));
    }
    check_interjection_body_pure(body, ctx_label)?;

    // Capture tag references specifically touched by this interjection (while preserving enclosing node's refs).
    let saved_tags = std::mem::take(&mut *sym.active_tag_refs.borrow_mut());

    let present_guard = actor_present_expr(sym, IrExpr::Const(Value::Enum(actor_id)))?;
    let full_guard = match cond {
        Some(c) => {
            let (ir_c, cty) = lower_expr(sym, c, ctx)?;
            if cty != IrType::Bool {
                *sym.active_tag_refs.borrow_mut() = saved_tags;
                return Err(CompileError::Check(format!(
                    "{ctx_label}: interjection `when` guard for '{actor_name}' must be bool"
                )));
            }
            IrExpr::Binary(BinaryOp::And, Box::new(present_guard), Box::new(ir_c))
        }
        None => present_guard,
    };

    let once_bit = if once {
        let bit = sym.once_choice_count;
        if (bit as usize) >= MAX_BITSET_BITS {
            *sym.active_tag_refs.borrow_mut() = saved_tags;
            return Err(CompileError::Check(format!(
                "at most {MAX_BITSET_BITS} `once` choices/interjections supported by BitSet256"
            )));
        }
        sym.once_choice_count += 1;
        Some(bit)
    } else {
        None
    };

    let interjection_id = sym.interjections.len() as u16;
    let jif_idx = out.len();
    out.push(DialogueInstr::JumpIfFalse {
        cond: full_guard.clone(),
        target_pc: 0,
    });
    let guard_once_idx = if let Some(bit) = once_bit {
        let idx = out.len();
        out.push(DialogueInstr::GuardOnce {
            once_bit: bit,
            skip_pc: 0,
        });
        Some(idx)
    } else {
        None
    };
    out.push(DialogueInstr::RecordInterjection { interjection_id });
    let lower_res = lower_dialogue_stmts(
        sym,
        actions,
        node_id,
        body,
        BitSet256::EMPTY,
        ctx_label,
        out,
    );

    let interj_tags: Vec<u16> = sym.active_tag_refs.borrow().iter().copied().collect();
    {
        let mut refs = sym.active_tag_refs.borrow_mut();
        for t in saved_tags {
            refs.insert(t);
        }
    }
    lower_res?;

    // Placeholder `Goto` used only when caller chains `max 1` priority slots (patched to next pc if unused).
    let slot_jmp_idx = out.len();
    out.push(DialogueInstr::Goto((slot_jmp_idx + 1) as u16));

    let after_pc = out.len() as u16;
    if let DialogueInstr::JumpIfFalse { target_pc, .. } = &mut out[jif_idx] {
        *target_pc = after_pc;
    }
    if let Some(gidx) = guard_once_idx
        && let DialogueInstr::GuardOnce { skip_pc, .. } = &mut out[gidx]
    {
        *skip_pc = after_pc;
    }

    sym.interjections.push(IrInterjection {
        id: interjection_id,
        node_id,
        actor_id,
        slot,
        guard: full_guard,
        once_bit,
        direct_tag_refs: interj_tags,
        line,
        source_file,
    });

    Ok(slot_jmp_idx)
}
