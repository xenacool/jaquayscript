//! Threshold-accrual budget audits & multi-axis alignment/reputation reachability (`jaquay budget`,
//! Issue #30).
//!
//! Pure post-IR analysis over `CompiledProgram` and its explicit `StateGraph` / SIVI `MdpModel`:
//! 1. Mines earned thresholds (`v >= T`, `v > T-1`, `v <= T`, `v < T+1`) on bounded integer
//!    counters across navmap guards, actions, dialogue nodes, checks, tags, and properties.
//! 2. Computes exact reachable `[min, max]`, opportunity slack (`max - T` or `T - min`),
//!    distinct increment/decrement sources, exact missable-source analysis, exact SIVI policy
//!    hitting probability, and replayed witness traces.
//! 3. Detects spread-starvation traps across multi-counter families where spreading progress
//!    across `>= 2` counters traps the player outside `EF(any threshold reached)`.
//! 4. Detects unintended decay / reset transitions that decrease accrual counters (distinguishing
//!    fatal unrecoverable resets from advisory recoverable drops).
//! 5. Evaluates multi-axis alignment/reputation region reachability (explicit `--axes v1,v2[,v3]`
//!    or auto-detected bipolar `lo < 0 && hi > 0` alignment planes), with exact SIVI policy mass
//!    and replayed witnesses per quadrant/band cell.

use crate::clocks::{depth_from_root, reconstruct_verified_trace};
use crate::stats::{MdpModel, PolicyKind, ProbInterval};
use crate::{CheckOptions, StateGraph, TraceStep};
use jaquay_ir::{
    BinaryOp, CompiledProgram, DialogueInstr, IrActionStmt, IrCtlFormula, IrEmitArg, IrExpr,
    IrInlineCheckKind, IrLtlFormula, IrLtlProp, IrProperty, IrReopenTrigger, IrType,
    TransitionLabel, Value,
};
use jaquay_lang::UnaryOp;
use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, BTreeSet, VecDeque};

const MAX_AXIS_CELLS: usize = 64;

#[derive(Debug, Clone, Copy)]
pub struct BudgetConfig {
    pub max_states: usize,
    pub policy: PolicyKind,
    pub epsilon: f64,
    pub max_iters: usize,
}

impl Default for BudgetConfig {
    fn default() -> Self {
        Self {
            max_states: 100_000,
            policy: PolicyKind::Uniform,
            epsilon: 1e-9,
            max_iters: 100_000,
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Serialize, Deserialize)]
pub enum ThresholdDirection {
    AtLeast,
    AtMost,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
pub enum ThresholdStatus {
    Healthy,
    ZeroSlack,
    Unreachable,
    BoundedUnknown,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct ThresholdAudit {
    pub direction: ThresholdDirection,
    pub threshold: i64,
    pub slack: i64,
    pub reachable: bool,
    pub status: ThresholdStatus,
    pub consumer_sites: Vec<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub policy_mass: Option<ProbInterval>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub witness_trace: Vec<TraceStep>,
    pub trace_replayed: bool,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct CounterBudgetAudit {
    pub var_name: String,
    pub domain_lo: i64,
    pub domain_hi: i64,
    pub init_value: i64,
    pub min_reachable: i64,
    pub max_reachable: i64,
    pub increment_sources: Vec<String>,
    pub decrement_sources: Vec<String>,
    pub missable_sources: Vec<String>,
    pub thresholds: Vec<ThresholdAudit>,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct SpreadStarvationTrap {
    pub counters: Vec<String>,
    pub thresholds: Vec<i64>,
    pub trap_state_summary: String,
    pub witness_trace: Vec<TraceStep>,
    pub trace_replayed: bool,
    pub detail: String,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct DecayResetFinding {
    pub var_name: String,
    pub transition: String,
    pub value_before: i64,
    pub value_after: i64,
    pub affected_threshold: i64,
    pub fatal: bool,
    pub witness_trace: Vec<TraceStep>,
    pub trace_replayed: bool,
    pub detail: String,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct AxisBand {
    pub label: String,
    pub lo: i64,
    pub hi: i64,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct AxisCellReport {
    pub cell_label: String,
    pub bands: Vec<AxisBand>,
    pub reachable: bool,
    pub reachable_states: usize,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub policy_mass: Option<ProbInterval>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub witness_trace: Vec<TraceStep>,
    pub trace_replayed: bool,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct AxisPlaneReport {
    pub axes: Vec<String>,
    pub explicit: bool,
    pub axis_bands: Vec<Vec<AxisBand>>,
    pub total_cells: usize,
    pub reachable_cells: usize,
    pub unreachable_cells: Vec<String>,
    pub cells: Vec<AxisCellReport>,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct BudgetReport {
    pub states_explored: usize,
    pub truncated: bool,
    pub policy: PolicyKind,
    pub counters: Vec<CounterBudgetAudit>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub spread_starvation: Vec<SpreadStarvationTrap>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub decay_resets: Vec<DecayResetFinding>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub axis_planes: Vec<AxisPlaneReport>,
    pub overall_pass: bool,
    pub strict_pass: bool,
}

fn const_ir_int(e: &IrExpr) -> Option<i64> {
    match e {
        IrExpr::Const(Value::Int(k)) => Some(*k),
        IrExpr::Unary(UnaryOp::Neg, inner) => const_ir_int(inner)?.checked_neg(),
        IrExpr::Unary(UnaryOp::Abs, inner) => const_ir_int(inner)?.checked_abs(),
        _ => None,
    }
}

/// Mines `(var_id, direction, normalized_threshold) -> consumer_sites` from `expr`.
fn mine_expr_thresholds(
    prog: &CompiledProgram,
    expr: &IrExpr,
    site: &str,
    excluded_vars: &BTreeSet<u16>,
    out: &mut BTreeMap<(u16, ThresholdDirection, i64), BTreeSet<String>>,
) {
    expr.visit_preorder(|node: &IrExpr| {
        let IrExpr::Binary(op, lhs, rhs) = node else {
            return;
        };
        let extracted = if let (IrExpr::Var(vid), Some(k)) = (lhs.as_ref(), const_ir_int(rhs)) {
            match op {
                BinaryOp::Ge => Some((*vid, ThresholdDirection::AtLeast, k)),
                BinaryOp::Gt => Some((*vid, ThresholdDirection::AtLeast, k.saturating_add(1))),
                BinaryOp::Le => Some((*vid, ThresholdDirection::AtMost, k)),
                BinaryOp::Lt => Some((*vid, ThresholdDirection::AtMost, k.saturating_sub(1))),
                _ => None,
            }
        } else if let (Some(k), IrExpr::Var(vid)) = (const_ir_int(lhs), rhs.as_ref()) {
            match op {
                BinaryOp::Le => Some((*vid, ThresholdDirection::AtLeast, k)),
                BinaryOp::Lt => Some((*vid, ThresholdDirection::AtLeast, k.saturating_add(1))),
                BinaryOp::Ge => Some((*vid, ThresholdDirection::AtMost, k)),
                BinaryOp::Gt => Some((*vid, ThresholdDirection::AtMost, k.saturating_sub(1))),
                _ => None,
            }
        } else {
            None
        };
        let Some((vid, dir, thresh)) = extracted else {
            return;
        };
        if excluded_vars.contains(&vid) {
            return;
        }
        let Some(var) = prog.vars.get(vid as usize) else {
            return;
        };
        let IrType::IntRange { lo, hi } = var.ty else {
            return;
        };
        let Value::Int(init) = var.init else {
            return;
        };
        // Keep only earned non-tautological thresholds (moving strictly away from `init`).
        let earned = match dir {
            ThresholdDirection::AtLeast => thresh > init && thresh > lo,
            ThresholdDirection::AtMost => thresh < init && thresh < hi,
        };
        if earned {
            out.entry((vid, dir, thresh))
                .or_default()
                .insert(site.to_string());
        }
    });
}

fn mine_ctl_thresholds(
    prog: &CompiledProgram,
    f: &IrCtlFormula,
    site: &str,
    excluded: &BTreeSet<u16>,
    out: &mut BTreeMap<(u16, ThresholdDirection, i64), BTreeSet<String>>,
) {
    use IrCtlFormula::*;
    match f {
        Atom(e) => mine_expr_thresholds(prog, e, site, excluded, out),
        Not(a) | EX(a) | AX(a) | EF(a) | AF(a) | EG(a) | AG(a) => {
            mine_ctl_thresholds(prog, a, site, excluded, out)
        }
        And(a, b) | Or(a, b) | Implies(a, b) | EU(a, b) | AU(a, b) | EW(a, b) | AW(a, b)
        | ER(a, b) | AR(a, b) => {
            mine_ctl_thresholds(prog, a, site, excluded, out);
            mine_ctl_thresholds(prog, b, site, excluded, out);
        }
    }
}

fn mine_ltl_formula_thresholds(
    prog: &CompiledProgram,
    f: &IrLtlFormula,
    site: &str,
    excluded: &BTreeSet<u16>,
    out: &mut BTreeMap<(u16, ThresholdDirection, i64), BTreeSet<String>>,
) {
    use IrLtlFormula::*;
    match f {
        Atom(e) => mine_expr_thresholds(prog, e, site, excluded, out),
        Not(a) | Next(a) | Eventually(a) | Always(a) => {
            mine_ltl_formula_thresholds(prog, a, site, excluded, out)
        }
        And(a, b) | Or(a, b) | Implies(a, b) | Iff(a, b) | LeadsTo(a, b) | Until(a, b)
        | WeakUntil(a, b) | Release(a, b) => {
            mine_ltl_formula_thresholds(prog, a, site, excluded, out);
            mine_ltl_formula_thresholds(prog, b, site, excluded, out);
        }
    }
}

fn mine_ltl_prop_thresholds(
    prog: &CompiledProgram,
    p: &IrLtlProp,
    site: &str,
    excluded: &BTreeSet<u16>,
    out: &mut BTreeMap<(u16, ThresholdDirection, i64), BTreeSet<String>>,
) {
    match p {
        IrLtlProp::Always(e) | IrLtlProp::Eventually(e) => {
            mine_expr_thresholds(prog, e, site, excluded, out)
        }
        IrLtlProp::LeadsTo(a, b) | IrLtlProp::Until(a, b) | IrLtlProp::WeakUntil(a, b) => {
            mine_expr_thresholds(prog, a, site, excluded, out);
            mine_expr_thresholds(prog, b, site, excluded, out);
        }
        IrLtlProp::Formula(f) => mine_ltl_formula_thresholds(prog, f, site, excluded, out),
    }
}

fn mine_action_stmt_thresholds(
    prog: &CompiledProgram,
    stmts: &[IrActionStmt],
    site: &str,
    excluded: &BTreeSet<u16>,
    out: &mut BTreeMap<(u16, ThresholdDirection, i64), BTreeSet<String>>,
) {
    for stmt in stmts {
        match stmt {
            IrActionStmt::Assign { expr, .. } => {
                mine_expr_thresholds(prog, expr, site, excluded, out);
            }
            IrActionStmt::AssignIndex { key, expr, .. } => {
                mine_expr_thresholds(prog, key, site, excluded, out);
                mine_expr_thresholds(prog, expr, site, excluded, out);
            }
            IrActionStmt::If {
                cond,
                then_body,
                else_body,
            } => {
                mine_expr_thresholds(prog, cond, site, excluded, out);
                mine_action_stmt_thresholds(prog, then_body, site, excluded, out);
                mine_action_stmt_thresholds(prog, else_body, site, excluded, out);
            }
            IrActionStmt::Choose {
                cond,
                body,
                else_body,
                ..
            }
            | IrActionStmt::Sample {
                cond,
                body,
                else_body,
                ..
            } => {
                if let Some(g) = cond {
                    mine_expr_thresholds(prog, g, site, excluded, out);
                }
                mine_action_stmt_thresholds(prog, body, site, excluded, out);
                if let Some(eb) = else_body {
                    mine_action_stmt_thresholds(prog, eb, site, excluded, out);
                }
            }
            IrActionStmt::Nondet { branches } => {
                for (_, b) in branches {
                    mine_action_stmt_thresholds(prog, b, site, excluded, out);
                }
            }
            IrActionStmt::MatchOutcome { arms } => {
                for (_, b) in arms {
                    mine_action_stmt_thresholds(prog, b, site, excluded, out);
                }
            }
            IrActionStmt::Emit { args, .. } => {
                for a in args {
                    if let IrEmitArg::Expr { expr, .. } = a {
                        mine_expr_thresholds(prog, expr, site, excluded, out);
                    }
                }
            }
            IrActionStmt::Assert(e) | IrActionStmt::Assume(e) => {
                mine_expr_thresholds(prog, e, site, excluded, out);
            }
            IrActionStmt::RecordMatchArm { .. } | IrActionStmt::UncoveredMatch { .. } => {}
        }
    }
}

fn mine_all_thresholds(
    prog: &CompiledProgram,
) -> BTreeMap<(u16, ThresholdDirection, i64), BTreeSet<String>> {
    // Exclude scalarized clock `.day`/`.slot` variables (audited by `--audit-clocks`).
    let mut excluded = BTreeSet::new();
    for clk in &prog.clocks {
        excluded.insert(clk.day_var_id);
        excluded.insert(clk.slot_var_id);
    }

    let mut out: BTreeMap<(u16, ThresholdDirection, i64), BTreeSet<String>> = BTreeMap::new();

    for e in &prog.nav_edges {
        let site = format!(
            "navmap '{} -> {}'",
            prog.regions[e.from as usize], prog.regions[e.to as usize]
        );
        mine_expr_thresholds(prog, &e.guard, &site, &excluded, &mut out);
    }
    for act in &prog.actions {
        let site = format!("action '{}'", act.name);
        for req in &act.requires {
            mine_expr_thresholds(prog, &req.expr, &site, &excluded, &mut out);
        }
        mine_action_stmt_thresholds(prog, &act.body, &site, &excluded, &mut out);
    }
    for node in &prog.nodes {
        let site = format!("dialogue '{}'", node.title);
        for req in &node.requires {
            mine_expr_thresholds(prog, &req.expr, &site, &excluded, &mut out);
        }
        for ins in &node.instrs {
            match ins {
                DialogueInstr::Choice { options } => {
                    for opt in options {
                        if let Some(c) = &opt.cond {
                            mine_expr_thresholds(prog, c, &site, &excluded, &mut out);
                        }
                    }
                }
                DialogueInstr::JumpIfFalse { cond, .. } => {
                    mine_expr_thresholds(prog, cond, &site, &excluded, &mut out);
                }
                DialogueInstr::Set { expr, .. } => {
                    mine_expr_thresholds(prog, expr, &site, &excluded, &mut out);
                }
                DialogueInstr::SetIndex { key, expr, .. } => {
                    mine_expr_thresholds(prog, key, &site, &excluded, &mut out);
                    mine_expr_thresholds(prog, expr, &site, &excluded, &mut out);
                }
                DialogueInstr::Assert(e) | DialogueInstr::Assume(e) => {
                    mine_expr_thresholds(prog, e, &site, &excluded, &mut out);
                }
                _ => {}
            }
        }
    }
    for chk in &prog.inline_checks {
        let site = format!("check '{}'", chk.name);
        for m in &chk.modifiers {
            mine_expr_thresholds(prog, &m.cond, &site, &excluded, &mut out);
        }
        for r in &chk.prob_rules {
            mine_expr_thresholds(prog, &r.cond, &site, &excluded, &mut out);
        }
        if let IrInlineCheckKind::White {
            watermark,
            reopen_triggers,
        } = &chk.kind
        {
            mine_expr_thresholds(prog, watermark, &site, &excluded, &mut out);
            for t in reopen_triggers {
                match t {
                    IrReopenTrigger::Bool(e) | IrReopenTrigger::Int(e) => {
                        mine_expr_thresholds(prog, e, &site, &excluded, &mut out);
                    }
                }
            }
        }
    }
    for ij in &prog.interjections {
        let site = format!("interject '{}'", prog.nodes[ij.node_id as usize].title);
        mine_expr_thresholds(prog, &ij.guard, &site, &excluded, &mut out);
    }
    for pc in &prog.passive_checks {
        let site = format!("passive '{}'", pc.name);
        mine_expr_thresholds(prog, &pc.guard, &site, &excluded, &mut out);
    }
    for tag in &prog.tags {
        let site = format!("tag '{}'", tag.name);
        mine_expr_thresholds(prog, &tag.expr, &site, &excluded, &mut out);
    }
    for prop in &prog.properties {
        match prop {
            IrProperty::Invariant { name, expr }
            | IrProperty::Reachable { name, expr } => {
                mine_expr_thresholds(prog, expr, &format!("property '{name}'"), &excluded, &mut out);
            }
            IrProperty::NoSoftlock { name, formula } | IrProperty::Ctl { name, formula } => {
                mine_ctl_thresholds(prog, formula, &format!("property '{name}'"), &excluded, &mut out);
            }
            IrProperty::Temporal { name, prop, .. } => {
                mine_ltl_prop_thresholds(
                    prog,
                    prop,
                    &format!("property '{name}'"),
                    &excluded,
                    &mut out,
                );
            }
            IrProperty::DeadlineFeasible {
                name,
                before_deadline_target,
                ..
            } => {
                mine_expr_thresholds(
                    prog,
                    before_deadline_target,
                    &format!("property '{name}'"),
                    &excluded,
                    &mut out,
                );
            }
            IrProperty::RestSafe { name, formula, .. } => {
                mine_ctl_thresholds(prog, formula, &format!("property '{name}'"), &excluded, &mut out);
            }
            _ => {}
        }
    }
    out
}

/// Exact reverse BFS (`EF(targets)`) over `graph.preds`.
fn backward_ef(graph: &StateGraph, targets: &[bool]) -> Vec<bool> {
    let n = graph.states.len();
    let mut can_reach = vec![false; n];
    let mut q = VecDeque::new();
    for (sid, &is_t) in targets.iter().enumerate() {
        if is_t {
            can_reach[sid] = true;
            q.push_back(sid);
        }
    }
    while let Some(u) = q.pop_front() {
        for &p in &graph.preds[u] {
            if !can_reach[p] {
                can_reach[p] = true;
                q.push_back(p);
            }
        }
    }
    can_reach
}

fn transition_source_key(prog: &CompiledProgram, lbl: &TransitionLabel) -> String {
    match lbl {
        TransitionLabel::Action { action_id, .. } => {
            format!("action:{}", prog.actions[*action_id as usize].name)
        }
        TransitionLabel::EnterDialogue { node_id, .. } => {
            format!("dialogue:{}", prog.nodes[*node_id as usize].title)
        }
        TransitionLabel::ChooseDialogue {
            node_id,
            choice_idx,
            ..
        } => {
            format!(
                "choice:{}#{}",
                prog.nodes[*node_id as usize].title, choice_idx
            )
        }
        TransitionLabel::Move { from, to } => {
            format!(
                "move:{}->{}",
                prog.regions[*from as usize], prog.regions[*to as usize]
            )
        }
    }
}

fn find_root_ids(graph: &StateGraph) -> Vec<usize> {
    (0..graph.states.len())
        .filter(|&sid| graph.parent[sid].is_none())
        .collect()
}

/// Checks if increment source `src` for `vid` is missable:
/// there exists a state reachable WITHOUT ever firing `src` (increasing `vid`) from which `src`
/// can no longer ever fire to increase `vid`.
fn is_increment_source_missable(
    prog: &CompiledProgram,
    graph: &StateGraph,
    roots: &[usize],
    vid: u16,
    src_key: &str,
) -> bool {
    let n = graph.states.len();
    let mut fires_here = vec![false; n];
    for (sid, edges) in graph.edges.iter().enumerate() {
        let Value::Int(v0) = graph.states[sid].vars[vid as usize] else {
            continue;
        };
        for (lbl, nxt) in edges {
            if let Value::Int(v1) = graph.states[*nxt].vars[vid as usize]
                && v1 > v0
                && transition_source_key(prog, lbl) == src_key
            {
                fires_here[sid] = true;
                break;
            }
        }
    }
    let can_still_fire = backward_ef(graph, &fires_here);

    // Forward BFS from roots avoiding edges where `src_key` increases `vid`.
    let mut visited_without = vec![false; n];
    let mut q = VecDeque::new();
    for &r in roots {
        visited_without[r] = true;
        q.push_back(r);
    }
    while let Some(u) = q.pop_front() {
        if !can_still_fire[u] {
            return true;
        }
        let Value::Int(v0) = graph.states[u].vars[vid as usize] else {
            continue;
        };
        for (lbl, nxt) in &graph.edges[u] {
            let is_this_inc = matches!(graph.states[*nxt].vars[vid as usize], Value::Int(v1) if v1 > v0)
                && transition_source_key(prog, lbl) == src_key;
            if !is_this_inc && !visited_without[*nxt] {
                visited_without[*nxt] = true;
                q.push_back(*nxt);
            }
        }
    }
    false
}

/// Partitions a bounded integer axis `vid` into disjoint contiguous bands covering `[lo, hi]`.
fn build_axis_bands(
    prog: &CompiledProgram,
    vid: u16,
    mined_thresholds: &BTreeMap<(u16, ThresholdDirection, i64), BTreeSet<String>>,
) -> Vec<AxisBand> {
    let var = &prog.vars[vid as usize];
    let IrType::IntRange { lo, hi } = var.ty else {
        return Vec::new();
    };

    // Priority 1: Declared `phase` bands on this variable.
    if let Some(ph) = prog.phases.iter().find(|p| p.var_id == vid && !p.bands.is_empty()) {
        return ph
            .bands
            .iter()
            .map(|b| AxisBand {
                label: b.label.clone(),
                lo: b.lo,
                hi: b.hi,
            })
            .collect();
    }

    // Priority 2: Mined threshold cutpoints on this variable.
    // A cutpoint `c` means `[.., c-1]` and `[c, ..]`.
    let mut cuts: BTreeSet<i64> = BTreeSet::new();
    for &(v, dir, t) in mined_thresholds.keys() {
        if v != vid {
            continue;
        }
        let c = match dir {
            ThresholdDirection::AtLeast => t,
            ThresholdDirection::AtMost => t.saturating_add(1),
        };
        if c > lo && c <= hi {
            cuts.insert(c);
        }
    }
    if !cuts.is_empty() {
        let mut bands = Vec::new();
        let mut cur = lo;
        for c in cuts {
            let band_hi = c - 1;
            if cur <= band_hi {
                bands.push(AxisBand {
                    label: format!("{cur}..={band_hi}"),
                    lo: cur,
                    hi: band_hi,
                });
            }
            cur = c;
        }
        if cur <= hi {
            bands.push(AxisBand {
                label: format!("{cur}..={hi}"),
                lo: cur,
                hi,
            });
        }
        // Give ergonomic names when a bipolar axis splits cleanly into 3 bands (Neg/Neutral/Pos).
        if lo < 0 && hi > 0 && bands.len() == 3 {
            bands[0].label = format!("Low({}..={})", bands[0].lo, bands[0].hi);
            bands[1].label = format!("Neutral({}..={})", bands[1].lo, bands[1].hi);
            bands[2].label = format!("High({}..={})", bands[2].lo, bands[2].hi);
        }
        return bands;
    }

    // Priority 3: Bipolar axis (`lo < 0 && hi > 0`) -> Negative / Zero / Positive.
    if lo < 0 && hi > 0 {
        return vec![
            AxisBand {
                label: format!("Negative({lo}..=-1)"),
                lo,
                hi: -1,
            },
            AxisBand {
                label: "Neutral(0)".into(),
                lo: 0,
                hi: 0,
            },
            AxisBand {
                label: format!("Positive(1..={hi})"),
                lo: 1,
                hi,
            },
        ];
    }

    // Priority 4: General bounded integer -> up to 3 contiguous bands.
    let span = hi.saturating_sub(lo).saturating_add(1);
    if span <= 3 {
        return (lo..=hi)
            .map(|v| AxisBand {
                label: v.to_string(),
                lo: v,
                hi: v,
            })
            .collect();
    }
    let step = span / 3;
    let b1 = lo + step - 1;
    let b2 = lo + 2 * step - 1;
    vec![
        AxisBand {
            label: format!("Low({lo}..={b1})"),
            lo,
            hi: b1,
        },
        AxisBand {
            label: format!("Mid({}..={b2})", b1 + 1),
            lo: b1 + 1,
            hi: b2,
        },
        AxisBand {
            label: format!("High({}..={hi})", b2 + 1),
            lo: b2 + 1,
            hi,
        },
    ]
}

fn eval_axis_plane(
    prog: &CompiledProgram,
    graph: &StateGraph,
    mdp_dtmc: Option<(&MdpModel, &MdpModel)>,
    cfg: BudgetConfig,
    axis_vids: &[u16],
    explicit: bool,
    mined_thresholds: &BTreeMap<(u16, ThresholdDirection, i64), BTreeSet<String>>,
) -> Result<AxisPlaneReport, String> {
    let axes: Vec<String> = axis_vids
        .iter()
        .map(|&vid| prog.vars[vid as usize].name.clone())
        .collect();
    let axis_bands: Vec<Vec<AxisBand>> = axis_vids
        .iter()
        .map(|&vid| build_axis_bands(prog, vid, mined_thresholds))
        .collect();

    // Build Cartesian product of bands (bounded by MAX_AXIS_CELLS).
    let mut combos: Vec<Vec<AxisBand>> = vec![Vec::new()];
    for bands in &axis_bands {
        let mut next = Vec::new();
        for prefix in &combos {
            for b in bands {
                if next.len() >= MAX_AXIS_CELLS {
                    break;
                }
                let mut row = prefix.clone();
                row.push(b.clone());
                next.push(row);
            }
            if next.len() >= MAX_AXIS_CELLS {
                break;
            }
        }
        combos = next;
    }

    let n = graph.states.len();
    let mut cells = Vec::with_capacity(combos.len());
    let mut unreachable_cells = Vec::new();
    let mut reachable_cells = 0usize;

    for combo in combos {
        let cell_label = axes
            .iter()
            .zip(combo.iter())
            .map(|(an, b)| format!("{an}={}", b.label))
            .collect::<Vec<_>>()
            .join(" x ");

        let mut target_mask = vec![false; n];
        let mut best_sid: Option<(usize, usize)> = None;
        let mut count = 0usize;

        for (sid, st) in graph.states.iter().enumerate() {
            let mut in_cell = true;
            for (&vid, band) in axis_vids.iter().zip(combo.iter()) {
                let Value::Int(v) = st.vars[vid as usize] else {
                    in_cell = false;
                    break;
                };
                if v < band.lo || v > band.hi {
                    in_cell = false;
                    break;
                }
            }
            if in_cell {
                target_mask[sid] = true;
                count += 1;
                let d = depth_from_root(graph, sid);
                if best_sid.is_none_or(|(bd, _)| d < bd) {
                    best_sid = Some((d, sid));
                }
            }
        }

        let reachable = count > 0;
        if reachable {
            reachable_cells += 1;
        } else {
            unreachable_cells.push(cell_label.clone());
        }

        let policy_mass = if let Some((mdp, dtmc)) = mdp_dtmc {
            if reachable {
                let v = dtmc.reach_prob_max(&target_mask, cfg.epsilon, cfg.max_iters)?;
                Some(mdp.aggregate_init_avg(&v))
            } else {
                Some(ProbInterval::ZERO)
            }
        } else {
            None
        };

        let (witness_trace, trace_replayed) = if let Some((_, sid)) = best_sid {
            reconstruct_verified_trace(prog, graph, sid)
        } else {
            (Vec::new(), false)
        };

        cells.push(AxisCellReport {
            cell_label,
            bands: combo,
            reachable,
            reachable_states: count,
            policy_mass,
            witness_trace,
            trace_replayed,
        });
    }

    Ok(AxisPlaneReport {
        axes,
        explicit,
        axis_bands,
        total_cells: cells.len(),
        reachable_cells,
        unreachable_cells,
        cells,
    })
}

/// Runs the `#30` threshold-accrual budget & multi-axis alignment/reputation reachability audit.
pub fn audit_budget(
    prog: &CompiledProgram,
    cfg: BudgetConfig,
    explicit_axes: Option<&[String]>,
) -> Result<BudgetReport, String> {
    // Validate explicit `--axes` upfront.
    let explicit_axis_vids: Option<Vec<u16>> = if let Some(names) = explicit_axes {
        if names.is_empty() || names.len() > 3 {
            return Err("--axes expects 1 to 3 comma-separated bounded integer variable names".into());
        }
        let mut vids = Vec::with_capacity(names.len());
        for name in names {
            let Some(var) = prog.vars.iter().find(|v| v.name == *name) else {
                return Err(format!("unknown state variable '{name}' in --axes"));
            };
            if !matches!(var.ty, IrType::IntRange { .. }) {
                return Err(format!(
                    "variable '{name}' in --axes must be a bounded integer (`int` range), got {:?}",
                    var.ty
                ));
            }
            vids.push(var.id);
        }
        Some(vids)
    } else {
        None
    };

    let opts = CheckOptions {
        max_states: cfg.max_states,
        use_por: false,
        use_symmetry: false,
    };
    let (graph, _) = StateGraph::explore_with_options_inner(prog, prog.initial_states(), opts);
    let n = graph.states.len();
    let truncated = graph.truncated;
    let roots = find_root_ids(&graph);

    let mdp_dtmc = if !truncated {
        let mdp = MdpModel::from_graph(prog, &graph);
        let dtmc = mdp.induce_dtmc(cfg.policy);
        Some((mdp, dtmc))
    } else {
        None
    };

    let mined = mine_all_thresholds(prog);

    // Group mined thresholds by `vid`.
    let mut vars_with_thresholds: BTreeMap<u16, Vec<(ThresholdDirection, i64, Vec<String>)>> =
        BTreeMap::new();
    for ((vid, dir, thresh), sites) in &mined {
        vars_with_thresholds.entry(*vid).or_default().push((
            *dir,
            *thresh,
            sites.iter().cloned().collect(),
        ));
    }

    let mut counters = Vec::with_capacity(vars_with_thresholds.len());
    let mut has_error = truncated;
    let mut has_warning = false;

    // Track individually reachable `AtLeast` counters for spread-starvation & decay detection.
    let mut positive_family: Vec<(u16, i64, i64)> = Vec::new(); // (vid, init, min_earned_threshold)
    let mut decay_resets = Vec::new();

    for (vid, tlist) in &vars_with_thresholds {
        let var = &prog.vars[*vid as usize];
        let IrType::IntRange { lo, hi } = var.ty else {
            continue;
        };
        let Value::Int(init_val) = var.init else {
            continue;
        };

        let mut min_r = i64::MAX;
        let mut max_r = i64::MIN;
        for st in &graph.states {
            if let Value::Int(v) = st.vars[*vid as usize] {
                min_r = min_r.min(v);
                max_r = max_r.max(v);
            }
        }
        if min_r == i64::MAX {
            min_r = init_val;
            max_r = init_val;
        }

        // Collect distinct increment & decrement transition sources.
        let mut inc_sources: BTreeSet<String> = BTreeSet::new();
        let mut dec_sources: BTreeSet<String> = BTreeSet::new();
        for (sid, edges) in graph.edges.iter().enumerate() {
            let Value::Int(v0) = graph.states[sid].vars[*vid as usize] else {
                continue;
            };
            for (lbl, nxt) in edges {
                if let Value::Int(v1) = graph.states[*nxt].vars[*vid as usize] {
                    if v1 > v0 {
                        inc_sources.insert(transition_source_key(prog, lbl));
                    } else if v1 < v0 {
                        dec_sources.insert(transition_source_key(prog, lbl));
                    }
                }
            }
        }

        let missable_sources: Vec<String> = if !truncated {
            inc_sources
                .iter()
                .filter(|s| is_increment_source_missable(prog, &graph, &roots, *vid, s))
                .cloned()
                .collect()
        } else {
            Vec::new()
        };

        // Audit each threshold on `vid`.
        let mut threshold_audits = Vec::with_capacity(tlist.len());
        let mut min_reachable_pos_thresh: Option<i64> = None;

        for (dir, thresh, sites) in tlist {
            let slack = match dir {
                ThresholdDirection::AtLeast => max_r - *thresh,
                ThresholdDirection::AtMost => *thresh - min_r,
            };
            let reachable = slack >= 0;
            let status = if reachable {
                if slack == 0 {
                    has_warning = true;
                    ThresholdStatus::ZeroSlack
                } else {
                    ThresholdStatus::Healthy
                }
            } else if truncated {
                ThresholdStatus::BoundedUnknown
            } else {
                has_error = true;
                ThresholdStatus::Unreachable
            };

            let mut target_mask = vec![false; n];
            let mut best_sid: Option<(usize, usize)> = None;
            for (sid, st) in graph.states.iter().enumerate() {
                if let Value::Int(v) = st.vars[*vid as usize] {
                    let hit = match dir {
                        ThresholdDirection::AtLeast => v >= *thresh,
                        ThresholdDirection::AtMost => v <= *thresh,
                    };
                    if hit {
                        target_mask[sid] = true;
                        let d = depth_from_root(&graph, sid);
                        if best_sid.is_none_or(|(bd, _)| d < bd) {
                            best_sid = Some((d, sid));
                        }
                    }
                }
            }

            let policy_mass = if let Some((ref mdp, ref dtmc)) = mdp_dtmc {
                if reachable {
                    let v = dtmc.reach_prob_max(&target_mask, cfg.epsilon, cfg.max_iters)?;
                    Some(mdp.aggregate_init_avg(&v))
                } else {
                    Some(ProbInterval::ZERO)
                }
            } else {
                None
            };

            let (witness_trace, trace_replayed) = if let Some((_, sid)) = best_sid {
                reconstruct_verified_trace(prog, &graph, sid)
            } else {
                (Vec::new(), false)
            };

            if *dir == ThresholdDirection::AtLeast && reachable {
                min_reachable_pos_thresh = Some(
                    min_reachable_pos_thresh
                        .map_or(*thresh, |prev| prev.min(*thresh)),
                );
            }

            // Unintended decay / reset detection for positive accrual thresholds (when `!truncated`).
            if !truncated && *dir == ThresholdDirection::AtLeast && *thresh > init_val {
                let can_reach_t = backward_ef(&graph, &target_mask);
                let mut seen_decay_trans: BTreeSet<(String, bool)> = BTreeSet::new();
                // Find shallowest fatal or advisory decay transition affecting this threshold.
                let mut best_decay: Option<(bool, usize, usize, TransitionLabel, i64, i64)> = None;
                for (sid, edges) in graph.edges.iter().enumerate() {
                    let Value::Int(v0) = graph.states[sid].vars[*vid as usize] else {
                        continue;
                    };
                    if v0 <= init_val {
                        continue;
                    }
                    for (lbl, nxt) in edges {
                        let Value::Int(v1) = graph.states[*nxt].vars[*vid as usize] else {
                            continue;
                        };
                        if v1 >= v0 {
                            continue;
                        }
                        let fatal = can_reach_t[sid] && !can_reach_t[*nxt];
                        let drops_below_band = v0 >= *thresh && v1 < *thresh;
                        let key = (transition_source_key(prog, lbl), fatal);
                        if (fatal || drops_below_band || !can_reach_t[sid] || v1 <= init_val)
                            && !seen_decay_trans.contains(&key)
                        {
                            let depth = depth_from_root(&graph, *nxt);
                            let better = match &best_decay {
                                None => true,
                                Some((bf, bd, _, _, _, _)) => (fatal && !*bf) || (fatal == *bf && depth < *bd),
                            };
                            if better {
                                best_decay = Some((fatal, depth, *nxt, lbl.clone(), v0, v1));
                            }
                        }
                    }
                }
                if let Some((fatal, _, nxt_sid, lbl, v0, v1)) = best_decay {
                    let src_lbl = prog.format_label(&lbl);
                    seen_decay_trans.insert((transition_source_key(prog, &lbl), fatal));
                    let (w_trace, w_rep) = reconstruct_verified_trace(prog, &graph, nxt_sid);
                    if fatal {
                        has_error = true;
                    } else {
                        has_warning = true;
                    }
                    let detail = if fatal {
                        format!(
                            "FATAL RESET/DECAY: '{}' drops `{}` from {} to {} — threshold >= {} becomes permanently unreachable!",
                            src_lbl, var.name, v0, v1, thresh
                        )
                    } else {
                        format!(
                            "DECAY/RESET: '{}' drops `{}` from {} to {} (target threshold >= {})",
                            src_lbl, var.name, v0, v1, thresh
                        )
                    };
                    decay_resets.push(DecayResetFinding {
                        var_name: var.name.clone(),
                        transition: src_lbl,
                        value_before: v0,
                        value_after: v1,
                        affected_threshold: *thresh,
                        fatal,
                        witness_trace: w_trace,
                        trace_replayed: w_rep,
                        detail,
                    });
                }
            }

            threshold_audits.push(ThresholdAudit {
                direction: *dir,
                threshold: *thresh,
                slack,
                reachable,
                status,
                consumer_sites: sites.clone(),
                policy_mass,
                witness_trace,
                trace_replayed,
            });
        }

        if let Some(mt) = min_reachable_pos_thresh {
            positive_family.push((*vid, init_val, mt));
        }

        counters.push(CounterBudgetAudit {
            var_name: var.name.clone(),
            domain_lo: lo,
            domain_hi: hi,
            init_value: init_val,
            min_reachable: min_r,
            max_reachable: max_r,
            increment_sources: inc_sources.into_iter().collect(),
            decrement_sources: dec_sources.into_iter().collect(),
            missable_sources,
            thresholds: threshold_audits,
        });
    }

    // Spread-starvation trap detection across multi-counter accrual families (`>= 2` counters).
    let mut spread_starvation = Vec::new();
    if !truncated && positive_family.len() >= 2 {
        let mut any_goal = vec![false; n];
        for (sid, st) in graph.states.iter().enumerate() {
            for &(vid, _, thresh) in &positive_family {
                if let Value::Int(v) = st.vars[vid as usize]
                    && v >= thresh
                {
                    any_goal[sid] = true;
                    break;
                }
            }
        }
        let can_reach_any = backward_ef(&graph, &any_goal);
        let mut best_trap: Option<(usize, usize)> = None;
        for (sid, st) in graph.states.iter().enumerate() {
            if can_reach_any[sid] {
                continue;
            }
            let progressed_count = positive_family
                .iter()
                .filter(|&&(vid, init_v, _)| {
                    matches!(st.vars[vid as usize], Value::Int(v) if v > init_v)
                })
                .count();
            if progressed_count >= 2 {
                let d = depth_from_root(&graph, sid);
                if best_trap.is_none_or(|(bd, _)| d < bd) {
                    best_trap = Some((d, sid));
                }
            }
        }
        if let Some((_, trap_sid)) = best_trap {
            has_warning = true;
            let (trace, replayed) = reconstruct_verified_trace(prog, &graph, trap_sid);
            let names: Vec<String> = positive_family
                .iter()
                .map(|&(vid, _, _)| prog.vars[vid as usize].name.clone())
                .collect();
            let threshs: Vec<i64> = positive_family.iter().map(|&(_, _, t)| t).collect();
            let summary = prog.format_state(&graph.states[trap_sid]);
            let pairs_str = names
                .iter()
                .zip(threshs.iter())
                .map(|(nm, t)| format!("{nm}>={t}"))
                .collect::<Vec<_>>()
                .join(", ");
            spread_starvation.push(SpreadStarvationTrap {
                counters: names,
                thresholds: threshs,
                trap_state_summary: summary.clone(),
                witness_trace: trace,
                trace_replayed: replayed,
                detail: format!(
                    "SPREAD-STARVATION TRAP: spreading progress across [{}] reaches state ({}) from which NONE of the thresholds can ever be met",
                    pairs_str, summary
                ),
            });
        }
    }

    // Multi-axis alignment / reputation planes.
    let mut axis_planes = Vec::new();
    let mdp_ref = mdp_dtmc.as_ref().map(|(m, d)| (m, d));
    if let Some(vids) = explicit_axis_vids {
        let plane = eval_axis_plane(prog, &graph, mdp_ref, cfg, &vids, true, &mined)?;
        if !plane.unreachable_cells.is_empty() {
            has_error = true;
        }
        axis_planes.push(plane);
    } else {
        // Auto-detect bipolar alignment axes (`lo < 0 && hi > 0`, excluding clock vars).
        let mut clock_vars = BTreeSet::new();
        for clk in &prog.clocks {
            clock_vars.insert(clk.day_var_id);
            clock_vars.insert(clk.slot_var_id);
            if let Some(f) = clk.fatigue_var_id {
                clock_vars.insert(f);
            }
        }
        let bipolar_vids: Vec<u16> = prog
            .vars
            .iter()
            .filter(|v| {
                !clock_vars.contains(&v.id)
                    && matches!(v.ty, IrType::IntRange { lo, hi } if lo < 0 && hi > 0)
            })
            .map(|v| v.id)
            .take(2)
            .collect();
        if bipolar_vids.len() >= 2 {
            let plane = eval_axis_plane(prog, &graph, mdp_ref, cfg, &bipolar_vids, false, &mined)?;
            if !plane.unreachable_cells.is_empty() {
                has_warning = true;
            }
            axis_planes.push(plane);
        }
    }

    Ok(BudgetReport {
        states_explored: n,
        truncated,
        policy: cfg.policy,
        counters,
        spread_starvation,
        decay_resets,
        axis_planes,
        overall_pass: !has_error,
        strict_pass: !has_error && !has_warning,
    })
}
