//! Consequence-depth & host-effect collapse audit (Issue #28).
//!
//! Pure post-IR analysis folded into `BlindspotReport` (`jaquay blindspots`) and
//! `jaquay graph --format html`:
//! 1. **Write-only / terminal-prose convergence variable detection:** audits non-`loc` variables
//!    mutated inside `<<match>>` arms or dialogue `Choice` branches, excluding pure self-once-guards
//!    and distinguishing mechanical downstream readers (navmap guards, downstream actions,
//!    non-terminal dialogue gates, distinct evaluated `<<emit>>` payloads) from write-only or
//!    terminal-prose-only variables.
//! 2. **Host-effect collapse ratio (`<<emit>>` audit):** compares each `IrReactionTable`'s
//!    reachable arm count against the cardinality of distinct evaluated host-effect signatures
//!    emitted by those arms, flagging high-cardinality narrative collapses that lack mechanical
//!    downstream consequences.

use crate::shared::{
    ambient_node_matches_state, dialogue_table_trigger_points, eval_table_tuple,
    find_owning_action_id,
};
use crate::{StateGraph, Verdict};
use jaquay_ir::{
    BitSet256, CompiledProgram, DialogueInstr, EvalCtx, IrAction, IrActionStmt, IrEmitArg,
    IrReactionTable, IrReopenTrigger, TransitionLabel, Value, eval_expr,
};
use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, BTreeSet};

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
pub enum ConsequenceKind {
    WriteOnly,
    TerminalProseOnly,
    Mechanical,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct ConsequenceDepthEntry {
    pub var_name: String,
    pub reachable_distinct_values: usize,
    pub written_in_tables: Vec<String>,
    pub written_in_choice_nodes: Vec<String>,
    pub navmap_edges_reading: usize,
    pub action_guards_reading: usize,
    pub dialogue_gates_reading: usize,
    pub distinct_emit_signatures: usize,
    pub prose_only_reads: usize,
    pub kind: ConsequenceKind,
    pub verdict: Verdict,
    pub detail: String,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct ArmEffectProfile {
    pub arm_index: usize,
    pub pattern_label: String,
    pub hit_states: usize,
    pub emit_signatures: Vec<String>,
    pub writes_vars: Vec<String>,
}

#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct EmitCollapseAudit {
    pub table_id: u16,
    pub table_name: String,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub node_title: Option<String>,
    pub declared_arm_count: usize,
    pub reachable_arm_count: usize,
    pub distinct_emit_signatures: usize,
    pub total_emits_present: bool,
    /// `1.0 - min(distinct_emit_signatures, reachable_arm_count) / reachable_arm_count` (0.0 if < 2 reachable arms).
    pub emit_collapse_ratio: f64,
    pub has_mechanical_downstream: bool,
    pub pure_emit_collapse: bool,
    pub flagged: bool,
    pub verdict: Verdict,
    pub written_vars: Vec<String>,
    pub arm_profiles: Vec<ArmEffectProfile>,
    pub detail: String,
}

#[derive(Clone)]
struct ExtractedEmit {
    name: String,
    args: Vec<IrEmitArg>,
}

#[derive(Default)]
struct ArmBodySummary {
    writes: BTreeSet<u16>,
    emits: Vec<ExtractedEmit>,
    jumps_to_nodes: BTreeSet<u16>,
}

fn collect_action_writes_and_emits(
    stmts: &[IrActionStmt],
    writes: &mut BTreeSet<u16>,
    emits: &mut Vec<ExtractedEmit>,
) {
    for stmt in stmts {
        match stmt {
            IrActionStmt::Assign { var_id, .. } | IrActionStmt::AssignIndex { var_id, .. } => {
                writes.insert(*var_id);
            }
            IrActionStmt::Emit { name, args } => {
                emits.push(ExtractedEmit {
                    name: name.clone(),
                    args: args.clone(),
                });
            }
            IrActionStmt::If {
                then_body,
                else_body,
                ..
            } => {
                collect_action_writes_and_emits(then_body, writes, emits);
                collect_action_writes_and_emits(else_body, writes, emits);
            }
            IrActionStmt::Choose { body, .. } | IrActionStmt::Sample { body, .. } => {
                collect_action_writes_and_emits(body, writes, emits);
            }
            IrActionStmt::Nondet { branches } => {
                for (_, b) in branches {
                    collect_action_writes_and_emits(b, writes, emits);
                }
            }
            IrActionStmt::MatchOutcome { arms } => {
                for (_, b) in arms {
                    collect_action_writes_and_emits(b, writes, emits);
                }
            }
            IrActionStmt::Assert(_)
            | IrActionStmt::Assume(_)
            | IrActionStmt::RecordMatchArm { .. }
            | IrActionStmt::UncoveredMatch { .. } => {}
        }
    }
}

/// Extracts exact per-arm writes and `<<emit>>`s for action-owned `IrReactionTable`s.
fn extract_action_table_arms(
    prog: &CompiledProgram,
    stmts: &[IrActionStmt],
    out: &mut BTreeMap<(u16, usize), ArmBodySummary>,
) {
    for stmt in stmts {
        match stmt {
            IrActionStmt::If {
                then_body,
                else_body,
                ..
            } => {
                if let Some(IrActionStmt::RecordMatchArm { table_id, arm_idx }) = then_body.first() {
                    let entry = out.entry((*table_id, *arm_idx as usize)).or_default();
                    collect_action_writes_and_emits(
                        &then_body[1..],
                        &mut entry.writes,
                        &mut entry.emits,
                    );
                    // Also handle nested match tables inside this arm.
                    extract_action_table_arms(prog, &then_body[1..], out);

                    // Check if `else_body` continues the same table's if-else chain or is its default arm.
                    let continues_same = matches!(
                        else_body.first(),
                        Some(IrActionStmt::If { then_body: tb, .. })
                            if matches!(tb.first(), Some(IrActionStmt::RecordMatchArm { table_id: tid, .. }) if tid == table_id)
                    );
                    if continues_same {
                        extract_action_table_arms(prog, else_body, out);
                    } else if let Some(tbl) = prog.reaction_tables.get(*table_id as usize)
                        && tbl.has_default
                        && !else_body.is_empty()
                    {
                        let def_idx = tbl.arms.len();
                        let def_entry = out.entry((*table_id, def_idx)).or_default();
                        collect_action_writes_and_emits(
                            else_body,
                            &mut def_entry.writes,
                            &mut def_entry.emits,
                        );
                        extract_action_table_arms(prog, else_body, out);
                    } else {
                        extract_action_table_arms(prog, else_body, out);
                    }
                } else {
                    extract_action_table_arms(prog, then_body, out);
                    extract_action_table_arms(prog, else_body, out);
                }
            }
            IrActionStmt::Choose { body, .. } | IrActionStmt::Sample { body, .. } => {
                extract_action_table_arms(prog, body, out);
            }
            IrActionStmt::Nondet { branches } => {
                for (_, b) in branches {
                    extract_action_table_arms(prog, b, out);
                }
            }
            IrActionStmt::MatchOutcome { arms } => {
                for (_, b) in arms {
                    extract_action_table_arms(prog, b, out);
                }
            }
            _ => {}
        }
    }
}

fn collect_dialogue_slice_summary(
    prog: &CompiledProgram,
    instrs: &[DialogueInstr],
    summary: &mut ArmBodySummary,
) {
    for ins in instrs {
        match ins {
            DialogueInstr::Set { var_id, .. } | DialogueInstr::SetIndex { var_id, .. } => {
                summary.writes.insert(*var_id);
            }
            DialogueInstr::Emit { name, args } => {
                summary.emits.push(ExtractedEmit {
                    name: name.clone(),
                    args: args.clone(),
                });
            }
            DialogueInstr::DoAction(aid) | DialogueInstr::DoActionWith { action_id: aid, .. } => {
                if let Some(act) = prog.actions.get(*aid as usize) {
                    collect_action_writes_and_emits(&act.body, &mut summary.writes, &mut summary.emits);
                }
            }
            DialogueInstr::JumpNode(tid)
            | DialogueInstr::DetourNode {
                target_node: tid, ..
            } => {
                summary.jumps_to_nodes.insert(*tid);
            }
            _ => {}
        }
    }
}

/// Extracts exact per-arm writes and `<<emit>>`s for dialogue-owned `IrReactionTable`s.
fn extract_dialogue_table_arms(
    prog: &CompiledProgram,
    out: &mut BTreeMap<(u16, usize), ArmBodySummary>,
) {
    for node in &prog.nodes {
        // Track `(max_next_pc, after_pc)` per table_id seen in this node so we can locate `<<default>>`.
        let mut table_spans: BTreeMap<u16, (usize, usize)> = BTreeMap::new();
        for (pc, ins) in node.instrs.iter().enumerate() {
            let DialogueInstr::RecordMatchArm { table_id, arm_idx } = ins else {
                continue;
            };
            let next_pc = if pc > 0
                && let DialogueInstr::JumpIfFalse { target_pc, .. } = node.instrs[pc - 1]
            {
                (target_pc as usize).min(node.instrs.len())
            } else {
                node.instrs.len()
            };
            let body_end = if next_pc > pc + 1
                && let DialogueInstr::Goto(after) = node.instrs[next_pc - 1]
            {
                let after_usize = (after as usize).min(node.instrs.len());
                let span = table_spans.entry(*table_id).or_insert((next_pc, after_usize));
                span.0 = span.0.max(next_pc);
                span.1 = span.1.max(after_usize);
                next_pc - 1
            } else {
                next_pc
            };
            let entry = out.entry((*table_id, *arm_idx as usize)).or_default();
            if pc + 1 < body_end {
                collect_dialogue_slice_summary(prog, &node.instrs[pc + 1..body_end], entry);
            }
        }
        for (table_id, (def_start, after_pc)) in table_spans {
            if let Some(tbl) = prog.reaction_tables.get(table_id as usize)
                && tbl.has_default
                && def_start < after_pc
                && after_pc <= node.instrs.len()
            {
                let def_idx = tbl.arms.len();
                let def_entry = out.entry((table_id, def_idx)).or_default();
                collect_dialogue_slice_summary(prog, &node.instrs[def_start..after_pc], def_entry);
            }
        }
    }
}

/// Collects variables mutated inside dialogue `Choice` option bodies (`var_id -> node_titles`).
fn extract_choice_branch_writes(prog: &CompiledProgram) -> BTreeMap<u16, BTreeSet<String>> {
    let mut out: BTreeMap<u16, BTreeSet<String>> = BTreeMap::new();
    for node in &prog.nodes {
        for (pc, ins) in node.instrs.iter().enumerate() {
            let DialogueInstr::Choice { options } = ins else {
                continue;
            };
            // Option target PCs are emitted in ascending order; each option runs up to the next
            // option's target_pc (or trailing Goto join target).
            let mut starts: Vec<usize> = options
                .iter()
                .map(|o| o.target_pc as usize)
                .filter(|&p| p > pc && p < node.instrs.len())
                .collect();
            starts.sort_unstable();
            starts.dedup();
            let mut join_end = node.instrs.len();
            for (idx, &start) in starts.iter().enumerate() {
                let raw_end = if idx + 1 < starts.len() {
                    starts[idx + 1]
                } else {
                    join_end
                };
                if raw_end > start
                    && raw_end <= node.instrs.len()
                    && let DialogueInstr::Goto(after) = node.instrs[raw_end - 1]
                    && (after as usize) >= raw_end
                {
                    join_end = join_end.min(after as usize);
                }
                let end = raw_end.min(node.instrs.len());
                if start < end {
                    let mut sum = ArmBodySummary::default();
                    collect_dialogue_slice_summary(prog, &node.instrs[start..end], &mut sum);
                    for vid in sum.writes {
                        out.entry(vid).or_default().insert(node.title.clone());
                    }
                }
            }
        }
    }
    out
}

fn eval_emit_signature(
    prog: &CompiledProgram,
    st: &jaquay_ir::WorldState,
    emit: &ExtractedEmit,
) -> Option<String> {
    if emit.args.is_empty() {
        return Some(emit.name.clone());
    }
    let ctx = EvalCtx::new(prog, st);
    let mut rendered_args = Vec::with_capacity(emit.args.len());
    for arg in &emit.args {
        match arg {
            IrEmitArg::Str(s) => rendered_args.push(format!("{s:?}")),
            IrEmitArg::Expr { expr, ty } => {
                let v = eval_expr(expr, ctx).ok()?;
                rendered_args.push(prog.format_value(ty, v));
            }
        }
    }
    Some(format!("{}({})", emit.name, rendered_args.join(", ")))
}

fn action_body_reads_var_mechanically(
    stmts: &[IrActionStmt],
    vid: u16,
    inside_var_branch: bool,
    emits_depending_on_var: &mut Vec<ExtractedEmit>,
) -> bool {
    let mut mech = false;
    for stmt in stmts {
        match stmt {
            IrActionStmt::Assign { var_id, expr, .. } => {
                if *var_id != vid && (inside_var_branch || expr.read_var_mask().contains(vid as u32)) {
                    mech = true;
                }
            }
            IrActionStmt::AssignIndex {
                var_id, key, expr, ..
            } => {
                if *var_id != vid
                    && (inside_var_branch
                        || key.read_var_mask().contains(vid as u32)
                        || expr.read_var_mask().contains(vid as u32))
                {
                    mech = true;
                }
            }
            IrActionStmt::Emit { name, args } => {
                let arg_reads = args.iter().any(|a| match a {
                    IrEmitArg::Expr { expr, .. } => expr.read_var_mask().contains(vid as u32),
                    IrEmitArg::Str(_) => false,
                });
                if inside_var_branch || arg_reads {
                    emits_depending_on_var.push(ExtractedEmit {
                        name: name.clone(),
                        args: args.clone(),
                    });
                }
            }
            IrActionStmt::If {
                cond,
                then_body,
                else_body,
            } => {
                let next_in = inside_var_branch || cond.read_var_mask().contains(vid as u32);
                if action_body_reads_var_mechanically(
                    then_body,
                    vid,
                    next_in,
                    emits_depending_on_var,
                ) {
                    mech = true;
                }
                if action_body_reads_var_mechanically(
                    else_body,
                    vid,
                    next_in,
                    emits_depending_on_var,
                ) {
                    mech = true;
                }
            }
            IrActionStmt::Choose { body, .. } | IrActionStmt::Sample { body, .. } => {
                if action_body_reads_var_mechanically(
                    body,
                    vid,
                    inside_var_branch,
                    emits_depending_on_var,
                ) {
                    mech = true;
                }
            }
            IrActionStmt::Nondet { branches } => {
                for (_, b) in branches {
                    if action_body_reads_var_mechanically(
                        b,
                        vid,
                        inside_var_branch,
                        emits_depending_on_var,
                    ) {
                        mech = true;
                    }
                }
            }
            IrActionStmt::MatchOutcome { arms } => {
                for (_, b) in arms {
                    if action_body_reads_var_mechanically(
                        b,
                        vid,
                        inside_var_branch,
                        emits_depending_on_var,
                    ) {
                        mech = true;
                    }
                }
            }
            _ => {}
        }
    }
    mech
}

fn action_is_pure_self_guard_for(act: &IrAction, vid: u16) -> bool {
    let mut other_mask = act.modifies_mask;
    other_mask.clear(vid as u32);
    other_mask.is_empty()
}

fn dialogue_node_has_mechanical_effects_other_than(
    prog: &CompiledProgram,
    node: &jaquay_ir::IrDialogueNode,
    excluded_vid: Option<u16>,
) -> bool {
    let mut m = node.modifies_mask;
    if let Some(v) = excluded_vid {
        m.clear(v as u32);
    }
    if !m.is_empty() {
        return true;
    }
    for ins in &node.instrs {
        match ins {
            DialogueInstr::Choice { .. }
            | DialogueInstr::JumpNode(_)
            | DialogueInstr::DetourNode { .. }
            | DialogueInstr::InlineCheck { .. } => return true,
            DialogueInstr::DoAction(aid) | DialogueInstr::DoActionWith { action_id: aid, .. } => {
                if let Some(act) = prog.actions.get(*aid as usize) {
                    let mut am = act.modifies_mask;
                    if let Some(v) = excluded_vid {
                        am.clear(v as u32);
                    }
                    if !am.is_empty() {
                        return true;
                    }
                }
            }
            _ => {}
        }
    }
    false
}

fn slice_has_mechanical_effect_other_than(
    prog: &CompiledProgram,
    slice: &[DialogueInstr],
    vid: u16,
    emits_out: &mut Vec<ExtractedEmit>,
) -> bool {
    let mut mech = false;
    for ins in slice {
        match ins {
            DialogueInstr::Set { var_id, .. } | DialogueInstr::SetIndex { var_id, .. } => {
                if *var_id != vid {
                    mech = true;
                }
            }
            DialogueInstr::Choice { .. }
            | DialogueInstr::JumpNode(_)
            | DialogueInstr::DetourNode { .. }
            | DialogueInstr::InlineCheck { .. } => {
                mech = true;
            }
            DialogueInstr::DoAction(aid) | DialogueInstr::DoActionWith { action_id: aid, .. } => {
                if let Some(act) = prog.actions.get(*aid as usize) {
                    let mut am = act.modifies_mask;
                    am.clear(vid as u32);
                    if !am.is_empty() {
                        mech = true;
                    }
                    let mut dummy_w = BTreeSet::new();
                    collect_action_writes_and_emits(&act.body, &mut dummy_w, emits_out);
                }
            }
            DialogueInstr::Emit { name, args } => {
                emits_out.push(ExtractedEmit {
                    name: name.clone(),
                    args: args.clone(),
                });
            }
            _ => {}
        }
    }
    mech
}

fn match_table_arm_for_tuple(table: &IrReactionTable, raw: &[Value]) -> Option<usize> {
    for (idx, arm) in table.arms.iter().enumerate() {
        let mut ok = true;
        for (pat, val) in arm.values.iter().zip(raw.iter()) {
            if let Some(expected) = pat
                && expected != val
            {
                ok = false;
                break;
            }
        }
        if ok {
            return Some(idx);
        }
    }
    if table.has_default {
        Some(table.arms.len())
    } else {
        None
    }
}

/// Computes `#28` consequence-depth entries and `<<match>>` host-effect collapse audits on `graph`.
pub(crate) fn compute_consequence_and_emit_audits(
    prog: &CompiledProgram,
    graph: &StateGraph,
) -> (Vec<ConsequenceDepthEntry>, Vec<EmitCollapseAudit>) {
    // 1. Extract all `<<match>>` arm bodies (actions + dialogues) and `Choice` branch writes.
    let mut table_arms: BTreeMap<(u16, usize), ArmBodySummary> = BTreeMap::new();
    for act in &prog.actions {
        extract_action_table_arms(prog, &act.body, &mut table_arms);
    }
    extract_dialogue_table_arms(prog, &mut table_arms);
    let choice_writes = extract_choice_branch_writes(prog);

    // Map `var_id -> tables that write it`.
    let mut var_tables: BTreeMap<u16, BTreeSet<String>> = BTreeMap::new();
    let mut table_written_vars: BTreeMap<u16, BTreeSet<u16>> = BTreeMap::new();
    for (&(tid, _), sum) in &table_arms {
        let tname = prog
            .reaction_tables
            .get(tid as usize)
            .map(|t| t.name.clone())
            .unwrap_or_else(|| format!("table#{tid}"));
        for &vid in &sum.writes {
            if Some(vid) == prog.loc_var_id {
                continue;
            }
            var_tables.entry(vid).or_default().insert(tname.clone());
            table_written_vars.entry(tid).or_default().insert(vid);
        }
    }

    let mut candidate_vars: BTreeSet<u16> = BTreeSet::new();
    candidate_vars.extend(var_tables.keys().copied());
    for &vid in choice_writes.keys() {
        if Some(vid) != prog.loc_var_id {
            candidate_vars.insert(vid);
        }
    }

    // Precompute reachable distinct value count per variable across `graph.states`.
    let mut distinct_vals: BTreeMap<u16, usize> = BTreeMap::new();
    for &vid in &candidate_vars {
        let mut vals = BTreeSet::new();
        for st in &graph.states {
            vals.insert(st.vars[vid as usize]);
        }
        distinct_vals.insert(vid, vals.len());
    }

    // Precompute inline check modifier/prob_when read masks per node.
    let mut inline_check_reads: BitSet256 = BitSet256::EMPTY;
    for chk in &prog.inline_checks {
        for m in &chk.modifiers {
            inline_check_reads = inline_check_reads.union(m.cond.read_var_mask());
        }
        for pw in &chk.prob_rules {
            inline_check_reads = inline_check_reads.union(pw.cond.read_var_mask());
        }
        if let jaquay_ir::IrInlineCheckKind::White {
            ref watermark,
            ref reopen_triggers,
            ..
        } = chk.kind
        {
            inline_check_reads = inline_check_reads.union(watermark.read_var_mask());
            for trig in reopen_triggers {
                match trig {
                    IrReopenTrigger::Bool(e) | IrReopenTrigger::Int(e) => {
                        inline_check_reads = inline_check_reads.union(e.read_var_mask());
                    }
                }
            }
        }
    }

    // 2. Audit each candidate variable for downstream consequence depth.
    let mut consequence_entries = Vec::new();
    let mut mechanical_vars: BTreeSet<u16> = BTreeSet::new();

    for vid in candidate_vars {
        let var_name = prog.vars[vid as usize].name.clone();
        let r_distinct = distinct_vals.get(&vid).copied().unwrap_or(0);
        // Only audit variables that actually vary (`>= 2` reachable values) unless truncated.
        if !graph.truncated && r_distinct < 2 {
            continue;
        }

        // (a) NavMap edge guards reading `vid`.
        let navmap_reads = prog
            .nav_edges
            .iter()
            .filter(|e| e.guard.read_var_mask().contains(vid as u32))
            .count();

        // (b) Downstream actions reading `vid` (excluding pure self-once-guards).
        let mut action_reads = 0usize;
        let mut dep_emits: Vec<(Option<u16>, Option<u16>, ExtractedEmit)> = Vec::new();
        for act in &prog.actions {
            let mut req_reads = false;
            for req in &act.requires {
                if req.expr.read_var_mask().contains(vid as u32) {
                    req_reads = true;
                    break;
                }
            }
            let req_counts = req_reads && !action_is_pure_self_guard_for(act, vid);
            let mut act_emits = Vec::new();
            let body_mech =
                action_body_reads_var_mechanically(&act.body, vid, req_counts, &mut act_emits);
            for em in act_emits {
                dep_emits.push((Some(act.id), None, em));
            }
            if req_counts || body_mech {
                action_reads += 1;
            }
        }

        // (c) Non-terminal dialogue gates & terminal prose reads.
        let mut dialogue_gate_reads = 0usize;
        let mut prose_reads = 0usize;
        if inline_check_reads.contains(vid as u32) {
            dialogue_gate_reads += 1;
        }
        for node in &prog.nodes {
            let node_mech = dialogue_node_has_mechanical_effects_other_than(prog, node, Some(vid));
            let mut node_req_reads = false;
            for req in &node.requires {
                if req.expr.read_var_mask().contains(vid as u32) {
                    node_req_reads = true;
                    break;
                }
            }
            let writes_only_vid = {
                let mut m = node.modifies_mask;
                m.clear(vid as u32);
                node.modifies_mask.contains(vid as u32) && m.is_empty() && !node_mech
            };
            if node_req_reads && !writes_only_vid {
                if node_mech {
                    dialogue_gate_reads += 1;
                } else {
                    // Check if node emits host effects; if so, capture them as dependent emits.
                    let mut node_emits = Vec::new();
                    for ins in &node.instrs {
                        if let DialogueInstr::Emit { name, args } = ins {
                            node_emits.push(ExtractedEmit {
                                name: name.clone(),
                                args: args.clone(),
                            });
                        }
                    }
                    if node_emits.is_empty() {
                        prose_reads += 1;
                    } else {
                        for em in node_emits {
                            dep_emits.push((None, Some(node.id), em));
                        }
                    }
                }
            }

            for (pc, ins) in node.instrs.iter().enumerate() {
                match ins {
                    DialogueInstr::Choice { options } => {
                        for opt in options {
                            if let Some(c) = &opt.cond
                                && c.read_var_mask().contains(vid as u32)
                            {
                                dialogue_gate_reads += 1;
                            }
                        }
                    }
                    DialogueInstr::JumpIfFalse { cond, target_pc } => {
                        if cond.read_var_mask().contains(vid as u32) {
                            let end = (*target_pc as usize).min(node.instrs.len());
                            let slice = if pc + 1 < end {
                                &node.instrs[pc + 1..end]
                            } else {
                                &[]
                            };
                            let mut br_emits = Vec::new();
                            if slice_has_mechanical_effect_other_than(prog, slice, vid, &mut br_emits)
                            {
                                dialogue_gate_reads += 1;
                            } else if br_emits.is_empty() {
                                prose_reads += 1;
                            } else {
                                for em in br_emits {
                                    dep_emits.push((None, Some(node.id), em));
                                }
                            }
                        }
                    }
                    DialogueInstr::Set { var_id, expr, .. } => {
                        if *var_id != vid && expr.read_var_mask().contains(vid as u32) {
                            dialogue_gate_reads += 1;
                        }
                    }
                    DialogueInstr::SetIndex {
                        var_id, key, expr, ..
                    } => {
                        if *var_id != vid
                            && (key.read_var_mask().contains(vid as u32)
                                || expr.read_var_mask().contains(vid as u32))
                        {
                            dialogue_gate_reads += 1;
                        }
                    }
                    DialogueInstr::Emit { name, args } => {
                        let arg_reads = args.iter().any(|a| match a {
                            IrEmitArg::Expr { expr, .. } => expr.read_var_mask().contains(vid as u32),
                            IrEmitArg::Str(_) => false,
                        });
                        if arg_reads {
                            dep_emits.push((
                                None,
                                Some(node.id),
                                ExtractedEmit {
                                    name: name.clone(),
                                    args: args.clone(),
                                },
                            ));
                        }
                    }
                    DialogueInstr::Line { interpolations, .. }
                        if interpolations
                            .iter()
                            .any(|e| e.read_var_mask().contains(vid as u32))
                        => {
                            prose_reads += 1;
                        }
                    _ => {}
                }
            }
        }

        // (d) Evaluate dependent `<<emit>>` payloads across reachable states where they can fire.
        let mut distinct_emit_sigs: BTreeSet<String> = BTreeSet::new();
        for (act_opt, node_opt, em) in &dep_emits {
            for (sid, st) in graph.states.iter().enumerate() {
                let active_here = match (act_opt, node_opt) {
                    (Some(aid), None) => {
                        let fired_direct = graph.edges[sid].iter().any(|(lbl, _)| {
                            matches!(lbl, TransitionLabel::Action { action_id, .. } if action_id == aid)
                        });
                        if fired_direct {
                            true
                        } else {
                            // Also allow evaluating on states after `vid` took a value if called via `<<do>>`.
                            graph.edges[sid].iter().any(|(lbl, _)| {
                                matches!(
                                    lbl,
                                    TransitionLabel::EnterDialogue { .. }
                                        | TransitionLabel::ChooseDialogue { .. }
                                )
                            })
                        }
                    }
                    (None, Some(nid)) => {
                        let node = &prog.nodes[*nid as usize];
                        if node.ambient {
                            ambient_node_matches_state(prog, *nid, st)
                        } else {
                            st.dialogue.as_ref().is_some_and(|d| d.node_id == *nid)
                                || graph.edges[sid].iter().any(|(lbl, _)| {
                                    matches!(
                                        lbl,
                                        TransitionLabel::EnterDialogue { node_id, .. }
                                            | TransitionLabel::ChooseDialogue { node_id, .. }
                                            if node_id == nid
                                    )
                                })
                        }
                    }
                    _ => true,
                };
                if active_here
                    && let Some(sig) = eval_emit_signature(prog, st, em)
                {
                    distinct_emit_sigs.insert(sig);
                }
            }
        }
        let distinct_emits = distinct_emit_sigs.len();

        let has_mechanical =
            navmap_reads > 0 || action_reads > 0 || dialogue_gate_reads > 0 || distinct_emits >= 2;
        if has_mechanical {
            mechanical_vars.insert(vid);
        }

        let kind = if has_mechanical {
            ConsequenceKind::Mechanical
        } else if prose_reads > 0 || distinct_emits == 1 {
            ConsequenceKind::TerminalProseOnly
        } else {
            ConsequenceKind::WriteOnly
        };

        let (verdict, detail) = if has_mechanical {
            (
                Verdict::Pass,
                format!(
                    "mechanically consequential ({r_distinct} values; navmap={navmap_reads}, actions={action_reads}, dialogue_gates={dialogue_gate_reads}, distinct_emits={distinct_emits})"
                ),
            )
        } else if graph.truncated {
            (
                Verdict::BoundedUnknown,
                format!(
                    "no static mechanical reader found for '{var_name}' before truncation ({} states); withheld fail-closed",
                    graph.states.len()
                ),
            )
        } else {
            let tag = match kind {
                ConsequenceKind::WriteOnly => "WRITE-ONLY CONVERGENCE VAR",
                ConsequenceKind::TerminalProseOnly => "TERMINAL-PROSE-ONLY CONVERGENCE VAR",
                ConsequenceKind::Mechanical => unreachable!(),
            };
            (
                Verdict::Fail,
                format!(
                    "{tag}: '{var_name}' takes {r_distinct} distinct values across convergence/choices but drives 0 navmap guards, 0 downstream actions, 0 non-terminal dialogue gates, and {distinct_emits} distinct host effect(s) (prose_reads={prose_reads})"
                ),
            )
        };

        consequence_entries.push(ConsequenceDepthEntry {
            var_name,
            reachable_distinct_values: r_distinct,
            written_in_tables: var_tables
                .get(&vid)
                .map(|s| s.iter().cloned().collect())
                .unwrap_or_default(),
            written_in_choice_nodes: choice_writes
                .get(&vid)
                .map(|s| s.iter().cloned().collect())
                .unwrap_or_default(),
            navmap_edges_reading: navmap_reads,
            action_guards_reading: action_reads,
            dialogue_gates_reading: dialogue_gate_reads,
            distinct_emit_signatures: distinct_emits,
            prose_only_reads: prose_reads,
            kind,
            verdict,
            detail,
        });
    }

    // 3. Audit each `IrReactionTable` for host-effect collapse ratio.
    let mut emit_audits = Vec::with_capacity(prog.reaction_tables.len());
    for table in &prog.reaction_tables {
        let tid = table.id;
        let declared_arm_count = table.arms.len() + usize::from(table.has_default);

        // Identify states where this table triggers and which arm each state matches.
        let mut arm_hit_states: BTreeMap<usize, Vec<usize>> = BTreeMap::new();
        let is_ambient = table
            .node_id
            .is_some_and(|nid| prog.nodes[nid as usize].ambient);
        if is_ambient {
            let nid = table.node_id.unwrap();
            for (sid, st) in graph.states.iter().enumerate() {
                if !ambient_node_matches_state(prog, nid, st) {
                    continue;
                }
                if let Some((raw, _)) = eval_table_tuple(prog, st, table)
                    && let Some(aidx) = match_table_arm_for_tuple(table, &raw)
                {
                    arm_hit_states.entry(aidx).or_default().push(sid);
                }
            }
        } else if let Some(nid) = table.node_id {
            let (on_enter, on_choices) = dialogue_table_trigger_points(prog, nid, tid);
            for (sid, st) in graph.states.iter().enumerate() {
                let triggers = graph.edges[sid].iter().any(|(lbl, _)| match lbl {
                    TransitionLabel::EnterDialogue { node_id, .. } => on_enter && *node_id == nid,
                    TransitionLabel::ChooseDialogue {
                        node_id,
                        choice_idx,
                        ..
                    } => *node_id == nid && on_choices.contains(choice_idx),
                    _ => false,
                });
                if !triggers {
                    continue;
                }
                if let Some((raw, _)) = eval_table_tuple(prog, st, table)
                    && let Some(aidx) = match_table_arm_for_tuple(table, &raw)
                {
                    arm_hit_states.entry(aidx).or_default().push(sid);
                }
            }
        } else {
            let owning_aid = find_owning_action_id(prog, table);
            // Also find dialogue nodes invoking this action via `DoAction`/`DoActionWith`.
            let calling_nodes: BTreeSet<u16> = if let Some(aid) = owning_aid {
                prog.nodes
                    .iter()
                    .filter(|n| {
                        n.instrs.iter().any(|ins| {
                            matches!(
                                ins,
                                DialogueInstr::DoAction(a) | DialogueInstr::DoActionWith { action_id: a, .. }
                                if *a == aid
                            )
                        })
                    })
                    .map(|n| n.id)
                    .collect()
            } else {
                BTreeSet::new()
            };
            for (sid, st) in graph.states.iter().enumerate() {
                let triggers = graph.edges[sid].iter().any(|(lbl, _)| match lbl {
                    TransitionLabel::Action { action_id, .. } => Some(*action_id) == owning_aid,
                    TransitionLabel::EnterDialogue { node_id, .. }
                    | TransitionLabel::ChooseDialogue { node_id, .. } => {
                        calling_nodes.contains(node_id)
                    }
                    _ => false,
                });
                if !triggers {
                    continue;
                }
                if let Some((raw, _)) = eval_table_tuple(prog, st, table)
                    && let Some(aidx) = match_table_arm_for_tuple(table, &raw)
                {
                    arm_hit_states.entry(aidx).or_default().push(sid);
                }
            }
        }

        let mut arm_profiles = Vec::new();
        let mut distinct_non_empty_profiles: BTreeSet<Vec<String>> = BTreeSet::new();
        let mut total_emits_present = false;
        let mut any_arm_mech_jump = false;

        for aidx in 0..declared_arm_count {
            let hit_sids = arm_hit_states.get(&aidx).cloned().unwrap_or_default();
            let pattern_label = if aidx < table.arms.len() {
                table.arms[aidx].pattern_label.clone()
            } else {
                "default".into()
            };
            let sum = table_arms.get(&(tid, aidx));
            let mut sigs: BTreeSet<String> = BTreeSet::new();
            let mut writes_names: Vec<String> = Vec::new();
            if let Some(s) = sum {
                if !s.emits.is_empty() {
                    total_emits_present = true;
                }
                for &target_nid in &s.jumps_to_nodes {
                    if let Some(tn) = prog.nodes.get(target_nid as usize)
                        && dialogue_node_has_mechanical_effects_other_than(prog, tn, None)
                    {
                        any_arm_mech_jump = true;
                    }
                }
                for &vid in &s.writes {
                    if let Some(v) = prog.vars.get(vid as usize) {
                        writes_names.push(v.name.clone());
                    }
                }
                if !hit_sids.is_empty() {
                    for em in &s.emits {
                        for &sid in &hit_sids {
                            if let Some(sig) = eval_emit_signature(prog, &graph.states[sid], em) {
                                sigs.insert(sig);
                            }
                        }
                    }
                }
            }
            let sig_vec: Vec<String> = sigs.into_iter().collect();
            if !hit_sids.is_empty() && !sig_vec.is_empty() {
                distinct_non_empty_profiles.insert(sig_vec.clone());
            }
            arm_profiles.push(ArmEffectProfile {
                arm_index: aidx,
                pattern_label,
                hit_states: hit_sids.len(),
                emit_signatures: sig_vec,
                writes_vars: writes_names,
            });
        }

        // Also check distinct non-empty evaluated `<<emit>>` signatures directly if parameterized
        // arms diversify across states!
        let union_sigs: BTreeSet<&String> = arm_profiles
            .iter()
            .filter(|p| p.hit_states > 0)
            .flat_map(|p| p.emit_signatures.iter())
            .collect();
        let reachable_arm_count = arm_profiles.iter().filter(|p| p.hit_states > 0).count();
        let distinct_emit_signatures = distinct_non_empty_profiles.len().max(union_sigs.len());

        let emit_collapse_ratio = if reachable_arm_count < 2 {
            0.0
        } else {
            (1.0 - (distinct_emit_signatures.min(reachable_arm_count) as f64
                / reachable_arm_count as f64))
                .clamp(0.0, 1.0)
        };

        let written_ids = table_written_vars.get(&tid).cloned().unwrap_or_default();
        let written_vars: Vec<String> = written_ids
            .iter()
            .filter_map(|&vid| prog.vars.get(vid as usize).map(|v| v.name.clone()))
            .collect();
        let has_mechanical_downstream = any_arm_mech_jump
            || written_ids.iter().any(|vid| mechanical_vars.contains(vid));

        let pure_emit_collapse = reachable_arm_count >= 2
            && total_emits_present
            && distinct_emit_signatures < reachable_arm_count;

        let (flagged, verdict, detail) = if graph.truncated && !has_mechanical_downstream {
            (
                true,
                Verdict::BoundedUnknown,
                format!(
                    "table '{}' truncated before verifying downstream consequences / emit signatures",
                    table.name
                ),
            )
        } else if reachable_arm_count >= 2
            && !has_mechanical_downstream
            && distinct_emit_signatures < reachable_arm_count
        {
            (
                true,
                Verdict::Fail,
                format!(
                    "HOST-EFFECT / CONSEQUENCE COLLAPSE: {} reachable arms collapse to {} distinct <<emit>> signature(s) (collapse={:.1}%) with zero mechanical downstream consequences",
                    reachable_arm_count,
                    distinct_emit_signatures,
                    emit_collapse_ratio * 100.0
                ),
            )
        } else {
            (
                false,
                Verdict::Pass,
                format!(
                    "{} reachable arm(s), {} distinct <<emit>> signature(s) (collapse={:.1}%, mechanical_downstream={})",
                    reachable_arm_count,
                    distinct_emit_signatures,
                    emit_collapse_ratio * 100.0,
                    has_mechanical_downstream
                ),
            )
        };

        emit_audits.push(EmitCollapseAudit {
            table_id: tid,
            table_name: table.name.clone(),
            node_title: table.node_id.map(|nid| prog.nodes[nid as usize].title.clone()),
            declared_arm_count,
            reachable_arm_count,
            distinct_emit_signatures,
            total_emits_present,
            emit_collapse_ratio,
            has_mechanical_downstream,
            pure_emit_collapse,
            flagged,
            verdict,
            written_vars,
            arm_profiles,
            detail,
        });
    }

    (consequence_entries, emit_audits)
}
