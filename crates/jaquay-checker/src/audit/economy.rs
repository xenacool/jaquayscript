//! Economy & consumable safety linter (`jaquay economy`, Issue #33).
//!
//! Pure post-IR analysis over `CompiledProgram` and its explicit `StateGraph`:
//! 1. **Spend-softlock & post-PONR supply audit:** Detects reachable transitions where spending
//!    a fungible bounded integer resource—or crossing an irreversible boundary with insufficient
//!    resource—permanently drops the player out of `EF(target)` for a main goal (`no_softlock`)
//!    or declared target (`reachable` / `tag` / `--targets`).
//! 2. **Irrecoverable key-item disposal audit:** Detects transitions that lose a key item
//!    (`variant in set<Enum>` or `bool` flag) permanently (`v ∉ EF(owned)`) while locking out a
//!    downstream guarded navmap edge, action, dialogue, or target (excluding self-consumption
//!    where the key is spent at its own lock).
//! 3. **Infinite-arbitrage / positive-delta cycle detector:** Detects reachable paths `s1 ->+ s2`
//!    that return all non-resource state components to their exact starting values while keeping
//!    every tracked resource non-decreasing and strictly increasing at least one resource.
//! 4. **Prepared-loadout & key-action coverage:** Audits swappable `set<Enum>` loadouts (spells,
//!    tools, equipment swapped on rest) and reports which world gates require a prepared ability
//!    versus having fallback paths.
//!
//! Enforces Hard-Core Invariants **I-Econ1..I-Econ6**: every reported witness trace is
//! independently verified via `jaquay_ir::replay_trace_from`, and exploration truncation fails
//! closed (`overall_pass = false`).

use crate::clocks::{depth_from_root, eval_bool_cached};
use crate::shared::extract_no_softlock_goal;
use crate::{CheckOptions, NavCache, StateGraph, TraceStep};
use jaquay_ir::{
    BinaryOp, BitSet256, CheckLockState, CompiledProgram, DialogueCursor, DialogueInstr, EvalCtx,
    IrExpr, IrProperty, IrType, TransitionLabel, Value, WorldState, eval_bool, eval_bool_with_nav,
    expr_uses_nav, open_nav_adjacency, replay_trace_from, step_all_enabled,
};
use jaquay_lang::UnaryOp;
use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet, VecDeque};

const MAX_ARBITRAGE_STEPS: usize = 16;
const MAX_ARBITRAGE_VISITED_PER_START: usize = 8_192;
const MAX_ARBITRAGE_SEARCHES: usize = 4_096;
const MAX_COUNTERFACTUAL_STATES: usize = 512;

#[derive(Debug, Clone, Copy)]
pub struct EconomyConfig {
    pub max_states: usize,
    pub strict: bool,
}

impl Default for EconomyConfig {
    fn default() -> Self {
        Self {
            max_states: 100_000,
            strict: false,
        }
    }
}

#[derive(Debug, Clone, Default)]
pub struct EconomyOverrides {
    /// Explicit fungible integer resource variable names (`--resources`).
    pub resources: Option<Vec<String>>,
    /// Explicit audited goal/target `(name, expr)` predicates (`--targets`).
    pub targets: Option<Vec<(String, IrExpr)>>,
    /// Explicit key-item specs (`var`, `var::Variant`, or `var.Variant`) (`--key-items`).
    pub key_items: Option<Vec<String>>,
    /// Explicit prepared-loadout `set<Enum>` variable names (`--loadouts`).
    pub loadouts: Option<Vec<String>>,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum SpendSoftlockKind {
    /// Spending/consuming the resource directly drops the state out of `EF(target)`.
    DirectSpendSoftlock,
    /// Crossing an irreversible boundary with insufficient resource drops out of `EF(target)`,
    /// whereas crossing the same boundary with higher resource stays in `EF(target)`.
    PostPonrSupplyTrap,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct SpendSoftlockFinding {
    pub kind: SpendSoftlockKind,
    pub resource: String,
    pub target: String,
    pub is_main_goal: bool,
    pub transition: String,
    pub resource_before: i64,
    pub resource_after: i64,
    /// For `PostPonrSupplyTrap`, the minimum surviving resource value observed at the same boundary.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub min_surviving_resource: Option<i64>,
    pub witness_trace: Vec<TraceStep>,
    pub trace_replayed: bool,
    pub detail: String,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct DisposableKeyItemFinding {
    pub item: String,
    pub transition: String,
    pub lost_consumers: Vec<String>,
    pub witness_trace: Vec<TraceStep>,
    pub trace_replayed: bool,
    pub detail: String,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct ResourceDelta {
    pub resource: String,
    pub before: i64,
    pub after: i64,
    pub delta: i64,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct ArbitrageCycleFinding {
    pub cycle_actions: Vec<String>,
    pub resource_deltas: Vec<ResourceDelta>,
    /// Index into `witness_trace` where the repeating cycle begins (`witness_trace[cycle_start_index]`
    /// is the state `s1`, and the final state is `s2`).
    pub cycle_start_index: usize,
    pub witness_trace: Vec<TraceStep>,
    pub trace_replayed: bool,
    pub detail: String,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct LoadoutGateCoverage {
    pub ability: String,
    pub gate: String,
    pub gate_kind: String,
    pub has_fallback: bool,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub blocked_targets: Vec<String>,
    pub blocks_main_goal: bool,
    pub detail: String,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct LoadoutAudit {
    pub var_name: String,
    pub enum_name: String,
    pub min_cardinality: usize,
    pub max_cardinality: usize,
    pub abilities_used: Vec<String>,
    pub add_transitions: Vec<String>,
    pub remove_transitions: Vec<String>,
    pub gates: Vec<LoadoutGateCoverage>,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct EconomyReport {
    pub states_explored: usize,
    pub truncated: bool,
    pub tracked_resources: Vec<String>,
    pub audited_targets: Vec<String>,
    pub spend_softlocks: Vec<SpendSoftlockFinding>,
    pub disposable_key_items: Vec<DisposableKeyItemFinding>,
    pub arbitrage_cycles: Vec<ArbitrageCycleFinding>,
    pub loadouts: Vec<LoadoutAudit>,
    pub strict: bool,
    pub overall_pass: bool,
}

#[derive(Debug, Clone)]
struct AuditedTarget {
    name: String,
    expr: IrExpr,
    unless: Option<IrExpr>,
    is_main_goal: bool,
}

#[derive(Debug, Clone)]
enum KeyItemSpec {
    SetMember {
        var_id: u16,
        var_name: String,
        variant_id: u16,
        variant_name: String,
    },
    BoolFlag {
        var_id: u16,
        var_name: String,
    },
}

impl KeyItemSpec {
    fn label(&self) -> String {
        match self {
            KeyItemSpec::SetMember {
                var_name,
                variant_name,
                ..
            } => format!("{var_name}::{variant_name}"),
            KeyItemSpec::BoolFlag { var_name, .. } => var_name.clone(),
        }
    }

    fn is_owned(&self, st: &WorldState) -> bool {
        match self {
            KeyItemSpec::SetMember {
                var_id,
                variant_id,
                ..
            } => matches!(st.vars[*var_id as usize], Value::Set(bs) if bs.contains(*variant_id as u32)),
            KeyItemSpec::BoolFlag { var_id, .. } => {
                matches!(st.vars[*var_id as usize], Value::Bool(true))
            }
        }
    }
}

#[derive(Debug, Clone)]
enum ConsumerKind {
    NavEdge { from: u16, to: u16 },
    Action { action_id: u16 },
    DialogueEnter { node_id: u16 },
    DialogueChoice { node_id: u16, label: String },
    Target,
}

#[derive(Debug, Clone)]
struct ConsumerSite {
    label: String,
    kind: ConsumerKind,
    hit: Vec<bool>,
    can_reach: Vec<bool>,
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
struct NonResourceKey {
    vars: Vec<Value>,
    visited_nodes: BitSet256,
    once_choices: BitSet256,
    dialogue: Option<DialogueCursor>,
    visit_counts: Vec<u8>,
    check_locks: Vec<CheckLockState>,
}

fn non_resource_key(st: &WorldState, excluded_mask: &[bool]) -> NonResourceKey {
    let mut vars = Vec::with_capacity(st.vars.len());
    for (idx, &v) in st.vars.iter().enumerate() {
        if !excluded_mask[idx] {
            vars.push(v);
        }
    }
    NonResourceKey {
        vars,
        visited_nodes: st.visited_nodes,
        once_choices: st.once_choices,
        dialogue: st.dialogue.clone(),
        visit_counts: st.visit_counts.clone(),
        check_locks: st.check_locks.clone(),
    }
}

pub(crate) fn system_var_ids(prog: &CompiledProgram) -> BTreeSet<u16> {
    let mut sys = BTreeSet::new();
    if let Some(loc) = prog.loc_var_id {
        sys.insert(loc);
    }
    if let Some(party) = prog.party_var_id {
        sys.insert(party);
    }
    for clk in &prog.clocks {
        sys.insert(clk.day_var_id);
        sys.insert(clk.slot_var_id);
        if let Some(fat) = clk.fatigue_var_id {
            sys.insert(fat);
        }
    }
    for ph in &prog.phases {
        sys.insert(ph.var_id);
    }
    for act in &prog.actors {
        sys.insert(act.status_var_id);
        if let Some(l) = act.loc_var_id {
            sys.insert(l);
        }
        if let Some(d) = act.disposition_var_id {
            sys.insert(d);
        }
    }
    sys
}

pub(crate) fn backward_ef(graph: &StateGraph, targets: &[bool]) -> Vec<bool> {
    let n = graph.states.len();
    let mut can_reach = vec![false; n];
    let mut q = VecDeque::new();
    for (sid, &hit) in targets.iter().enumerate() {
        if hit {
            can_reach[sid] = true;
            q.push_back(sid);
        }
    }
    while let Some(cur) = q.pop_front() {
        for &pred in &graph.preds[cur] {
            if !can_reach[pred] {
                can_reach[pred] = true;
                q.push_back(pred);
            }
        }
    }
    can_reach
}

pub(crate) fn reconstruct_transition_trace(
    prog: &CompiledProgram,
    graph: &StateGraph,
    u: usize,
    v: usize,
    edge_lbl: &TransitionLabel,
) -> (Vec<TraceStep>, bool) {
    let mut rev: Vec<(usize, TransitionLabel)> = Vec::new();
    let mut cur = u;
    while let Some((pid, lbl)) = &graph.parent[cur] {
        rev.push((cur, lbl.clone()));
        cur = *pid;
    }
    rev.reverse();
    rev.push((v, edge_lbl.clone()));
    let root_state = &graph.states[cur];
    let labels: Vec<TransitionLabel> = rev.iter().map(|(_, l)| l.clone()).collect();
    let replayed = replay_trace_from(prog, root_state, &labels)
        .is_ok_and(|(final_st, viol)| viol.is_none() && final_st == graph.states[v]);
    let mut steps = vec![TraceStep {
        action: "<init>".into(),
        state_summary: prog.format_state(root_state),
    }];
    for (sid, lbl) in rev {
        steps.push(TraceStep {
            action: prog.format_label(&lbl),
            state_summary: prog.format_state(&graph.states[sid]),
        });
    }
    (steps, replayed)
}

fn reconstruct_prefix_and_cycle_trace(
    prog: &CompiledProgram,
    graph: &StateGraph,
    s1: usize,
    cycle_edges: &[(TransitionLabel, usize)],
) -> (usize, Vec<TraceStep>, bool) {
    let mut prefix_rev: Vec<(usize, TransitionLabel)> = Vec::new();
    let mut cur = s1;
    while let Some((pid, lbl)) = &graph.parent[cur] {
        prefix_rev.push((cur, lbl.clone()));
        cur = *pid;
    }
    prefix_rev.reverse();
    let root_state = &graph.states[cur];
    let cycle_start_index = prefix_rev.len();

    let mut all_steps: Vec<(usize, TransitionLabel)> = prefix_rev;
    for (lbl, dst) in cycle_edges {
        all_steps.push((*dst, lbl.clone()));
    }
    let final_sid = all_steps.last().map(|(s, _)| *s).unwrap_or(s1);
    let labels: Vec<TransitionLabel> = all_steps.iter().map(|(_, l)| l.clone()).collect();
    let replayed = replay_trace_from(prog, root_state, &labels)
        .is_ok_and(|(final_st, viol)| viol.is_none() && final_st == graph.states[final_sid]);

    let mut steps = vec![TraceStep {
        action: "<init>".into(),
        state_summary: prog.format_state(root_state),
    }];
    for (sid, lbl) in all_steps {
        steps.push(TraceStep {
            action: prog.format_label(&lbl),
            state_summary: prog.format_state(&graph.states[sid]),
        });
    }
    (cycle_start_index, steps, replayed)
}

pub(crate) fn expr_mentions_bool_positively(expr: &IrExpr, var_id: u16, positive: bool) -> bool {
    match expr {
        IrExpr::Var(id) => positive && *id == var_id,
        IrExpr::Unary(UnaryOp::Not, inner) => expr_mentions_bool_positively(inner, var_id, !positive),
        IrExpr::Binary(BinaryOp::Eq, a, b) => {
            if positive {
                matches!(
                    (a.as_ref(), b.as_ref()),
                    (IrExpr::Var(id), IrExpr::Const(Value::Bool(true)))
                        | (IrExpr::Const(Value::Bool(true)), IrExpr::Var(id))
                        if *id == var_id
                )
            } else {
                matches!(
                    (a.as_ref(), b.as_ref()),
                    (IrExpr::Var(id), IrExpr::Const(Value::Bool(false)))
                        | (IrExpr::Const(Value::Bool(false)), IrExpr::Var(id))
                        if *id == var_id
                )
            }
        }
        IrExpr::Binary(BinaryOp::Ne, a, b) => {
            if positive {
                matches!(
                    (a.as_ref(), b.as_ref()),
                    (IrExpr::Var(id), IrExpr::Const(Value::Bool(false)))
                        | (IrExpr::Const(Value::Bool(false)), IrExpr::Var(id))
                        if *id == var_id
                )
            } else {
                matches!(
                    (a.as_ref(), b.as_ref()),
                    (IrExpr::Var(id), IrExpr::Const(Value::Bool(true)))
                        | (IrExpr::Const(Value::Bool(true)), IrExpr::Var(id))
                        if *id == var_id
                )
            }
        }
        IrExpr::Binary(BinaryOp::And | BinaryOp::Or, a, b) => {
            expr_mentions_bool_positively(a, var_id, positive)
                || expr_mentions_bool_positively(b, var_id, positive)
        }
        IrExpr::Binary(BinaryOp::Implies, a, b) => {
            expr_mentions_bool_positively(a, var_id, !positive)
                || expr_mentions_bool_positively(b, var_id, positive)
        }
        IrExpr::If {
            cond,
            then_br,
            else_br,
        } => {
            expr_mentions_bool_positively(cond, var_id, positive)
                || expr_mentions_bool_positively(then_br, var_id, positive)
                || expr_mentions_bool_positively(else_br, var_id, positive)
        }
        _ => false,
    }
}

pub(crate) fn expr_mentions_set_member_positively(
    expr: &IrExpr,
    var_id: u16,
    variant_id: u16,
    positive: bool,
) -> bool {
    match expr {
        IrExpr::Unary(UnaryOp::Not, inner) => {
            expr_mentions_set_member_positively(inner, var_id, variant_id, !positive)
        }
        IrExpr::Binary(BinaryOp::In, lhs, rhs) => {
            positive
                && matches!(
                    (lhs.as_ref(), rhs.as_ref()),
                    (IrExpr::Const(Value::Enum(v)), IrExpr::Var(id))
                        if *v == variant_id && *id == var_id
                )
        }
        IrExpr::Binary(BinaryOp::NotIn, lhs, rhs) => {
            !positive
                && matches!(
                    (lhs.as_ref(), rhs.as_ref()),
                    (IrExpr::Const(Value::Enum(v)), IrExpr::Var(id))
                        if *v == variant_id && *id == var_id
                )
        }
        IrExpr::Binary(BinaryOp::Subset, lhs, rhs) => {
            if !positive {
                return false;
            }
            if !matches!(rhs.as_ref(), IrExpr::Var(id) if *id == var_id) {
                return false;
            }
            match lhs.as_ref() {
                IrExpr::Const(Value::Set(bs)) => bs.contains(variant_id as u32),
                IrExpr::SetOf(elems) => elems
                    .iter()
                    .any(|e| matches!(e, IrExpr::Const(Value::Enum(v)) if *v == variant_id)),
                _ => false,
            }
        }
        IrExpr::Binary(BinaryOp::And | BinaryOp::Or, a, b) => {
            expr_mentions_set_member_positively(a, var_id, variant_id, positive)
                || expr_mentions_set_member_positively(b, var_id, variant_id, positive)
        }
        IrExpr::Binary(BinaryOp::Implies, a, b) => {
            expr_mentions_set_member_positively(a, var_id, variant_id, !positive)
                || expr_mentions_set_member_positively(b, var_id, variant_id, positive)
        }
        IrExpr::If {
            cond,
            then_br,
            else_br,
        } => {
            expr_mentions_set_member_positively(cond, var_id, variant_id, positive)
                || expr_mentions_set_member_positively(then_br, var_id, variant_id, positive)
                || expr_mentions_set_member_positively(else_br, var_id, variant_id, positive)
        }
        _ => false,
    }
}

fn expr_mentions_item_positively(expr: &IrExpr, item: &KeyItemSpec) -> bool {
    match item {
        KeyItemSpec::SetMember {
            var_id, variant_id, ..
        } => expr_mentions_set_member_positively(expr, *var_id, *variant_id, true),
        KeyItemSpec::BoolFlag { var_id, .. } => expr_mentions_bool_positively(expr, *var_id, true),
    }
}

fn resolve_resources(
    prog: &CompiledProgram,
    graph: &StateGraph,
    sys_vars: &BTreeSet<u16>,
    explicit: Option<&[String]>,
) -> Result<Vec<u16>, String> {
    if let Some(names) = explicit {
        let mut out = Vec::new();
        let mut seen = BTreeSet::new();
        for name in names {
            let Some(v) = prog.vars.iter().find(|v| v.name == *name) else {
                return Err(format!("unknown resource variable '{name}'"));
            };
            if !matches!(v.ty, IrType::IntRange { .. }) {
                return Err(format!(
                    "resource variable '{name}' must be a bounded integer (`int[lo..hi]`)"
                ));
            }
            if seen.insert(v.id) {
                out.push(v.id);
            }
        }
        return Ok(out);
    }

    // Auto-detect non-system bounded integer variables that actually change along reachable edges.
    let mut changed = vec![false; prog.vars.len()];
    for (u, edges) in graph.edges.iter().enumerate() {
        let su = &graph.states[u];
        for (_, v) in edges {
            let sv = &graph.states[*v];
            for var in &prog.vars {
                if !sys_vars.contains(&var.id)
                    && matches!(var.ty, IrType::IntRange { .. })
                    && su.vars[var.id as usize] != sv.vars[var.id as usize]
                {
                    changed[var.id as usize] = true;
                }
            }
        }
    }
    Ok(prog
        .vars
        .iter()
        .filter(|v| changed[v.id as usize])
        .map(|v| v.id)
        .collect())
}

fn collect_targets(
    prog: &CompiledProgram,
    explicit: Option<&[(String, IrExpr)]>,
) -> Vec<AuditedTarget> {
    if let Some(list) = explicit {
        return list
            .iter()
            .map(|(name, expr)| AuditedTarget {
                name: name.clone(),
                expr: expr.clone(),
                unless: None,
                is_main_goal: true,
            })
            .collect();
    }
    let mut targets = Vec::new();
    for prop in &prog.properties {
        match prop {
            IrProperty::NoSoftlock { name, formula } => {
                if let Some((goal, unless)) = extract_no_softlock_goal(formula) {
                    targets.push(AuditedTarget {
                        name: format!("no_softlock:{name}"),
                        expr: goal,
                        unless,
                        is_main_goal: true,
                    });
                }
            }
            IrProperty::Reachable { name, expr } => {
                targets.push(AuditedTarget {
                    name: format!("reachable:{name}"),
                    expr: expr.clone(),
                    unless: None,
                    is_main_goal: false,
                });
            }
            _ => {}
        }
    }
    if targets.is_empty() {
        for tag in &prog.tags {
            targets.push(AuditedTarget {
                name: tag.name.clone(),
                expr: tag.expr.clone(),
                unless: None,
                is_main_goal: false,
            });
        }
    }
    targets
}

fn resolve_key_items(
    prog: &CompiledProgram,
    sys_vars: &BTreeSet<u16>,
    explicit: Option<&[String]>,
) -> Result<Vec<KeyItemSpec>, String> {
    if let Some(specs) = explicit {
        let mut out = Vec::new();
        for raw in specs {
            if let Some((var_name, variant_name)) =
                raw.split_once("::").or_else(|| raw.split_once('.'))
            {
                let Some(v) = prog.vars.iter().find(|v| v.name == var_name) else {
                    return Err(format!("unknown key-item variable '{var_name}' in '{raw}'"));
                };
                let IrType::Set(enum_id) = v.ty else {
                    return Err(format!(
                        "variable '{var_name}' in '{raw}' is not a `set<Enum>`"
                    ));
                };
                let en = &prog.enums[enum_id as usize];
                let Some(variant_id) = en.variants.iter().position(|x| x == variant_name) else {
                    return Err(format!(
                        "unknown variant '{variant_name}' in enum '{}' for '{raw}'",
                        en.name
                    ));
                };
                out.push(KeyItemSpec::SetMember {
                    var_id: v.id,
                    var_name: v.name.clone(),
                    variant_id: variant_id as u16,
                    variant_name: variant_name.to_string(),
                });
            } else {
                let Some(v) = prog.vars.iter().find(|v| v.name == *raw) else {
                    return Err(format!("unknown key-item variable '{raw}'"));
                };
                match v.ty {
                    IrType::Bool => out.push(KeyItemSpec::BoolFlag {
                        var_id: v.id,
                        var_name: v.name.clone(),
                    }),
                    IrType::Set(enum_id) => {
                        let en = &prog.enums[enum_id as usize];
                        for (idx, variant_name) in en.variants.iter().enumerate() {
                            out.push(KeyItemSpec::SetMember {
                                var_id: v.id,
                                var_name: v.name.clone(),
                                variant_id: idx as u16,
                                variant_name: variant_name.clone(),
                            });
                        }
                    }
                    _ => {
                        return Err(format!(
                            "key-item variable '{raw}' must be `bool` or `set<Enum>`"
                        ));
                    }
                }
            }
        }
        return Ok(out);
    }

    let mut out = Vec::new();
    for v in &prog.vars {
        if sys_vars.contains(&v.id) {
            continue;
        }
        match v.ty {
            IrType::Bool => out.push(KeyItemSpec::BoolFlag {
                var_id: v.id,
                var_name: v.name.clone(),
            }),
            IrType::Set(enum_id) => {
                let en = &prog.enums[enum_id as usize];
                for (idx, variant_name) in en.variants.iter().enumerate() {
                    out.push(KeyItemSpec::SetMember {
                        var_id: v.id,
                        var_name: v.name.clone(),
                        variant_id: idx as u16,
                        variant_name: variant_name.clone(),
                    });
                }
            }
            _ => {}
        }
    }
    Ok(out)
}

fn resolve_loadouts(
    prog: &CompiledProgram,
    graph: &StateGraph,
    sys_vars: &BTreeSet<u16>,
    explicit: Option<&[String]>,
) -> Result<Vec<(u16, u16)>, String> {
    if let Some(names) = explicit {
        let mut out = Vec::new();
        let mut seen = BTreeSet::new();
        for name in names {
            let Some(v) = prog.vars.iter().find(|v| v.name == *name) else {
                return Err(format!("unknown loadout variable '{name}'"));
            };
            let IrType::Set(enum_id) = v.ty else {
                return Err(format!(
                    "loadout variable '{name}' must have type `set<Enum>`"
                ));
            };
            if seen.insert(v.id) {
                out.push((v.id, enum_id));
            }
        }
        return Ok(out);
    }

    // Auto-detect non-system `set<Enum>` vars whose elements are BOTH added and removed across
    // reachable transitions (swappable/recharged loadouts like prepared spells/tools).
    let mut out = Vec::new();
    for v in &prog.vars {
        if sys_vars.contains(&v.id) {
            continue;
        }
        let IrType::Set(enum_id) = v.ty else {
            continue;
        };
        let mut saw_add = false;
        let mut saw_remove = false;
        'scan: for (u, edges) in graph.edges.iter().enumerate() {
            let Value::Set(bs_u) = graph.states[u].vars[v.id as usize] else {
                continue;
            };
            for (_, dst) in edges {
                let Value::Set(bs_v) = graph.states[*dst].vars[v.id as usize] else {
                    continue;
                };
                if bs_u != bs_v {
                    let en_len = prog.enums[enum_id as usize].variants.len();
                    for bit in 0..en_len {
                        let before = bs_u.contains(bit as u32);
                        let after = bs_v.contains(bit as u32);
                        if !before && after {
                            saw_add = true;
                        } else if before && !after {
                            saw_remove = true;
                        }
                    }
                    if saw_add && saw_remove {
                        break 'scan;
                    }
                }
            }
        }
        if saw_add && saw_remove {
            out.push((v.id, enum_id));
        }
    }
    Ok(out)
}

fn canonical_cycle_signature(actions: &[String]) -> Vec<String> {
    let n = actions.len();
    if n <= 1 {
        return actions.to_vec();
    }
    let mut best = actions.to_vec();
    for shift in 1..n {
        let mut rotated = Vec::with_capacity(n);
        rotated.extend_from_slice(&actions[shift..]);
        rotated.extend_from_slice(&actions[..shift]);
        if rotated < best {
            best = rotated;
        }
    }
    best
}

fn is_same_consumer(lbl: &TransitionLabel, kind: &ConsumerKind) -> bool {
    match (lbl, kind) {
        (TransitionLabel::Move { from, to }, ConsumerKind::NavEdge { from: f, to: t }) => {
            from == f && to == t
        }
        (TransitionLabel::Action { action_id, .. }, ConsumerKind::Action { action_id: a }) => {
            action_id == a
        }
        (
            TransitionLabel::EnterDialogue { node_id, .. },
            ConsumerKind::DialogueEnter { node_id: n },
        ) => node_id == n,
        (
            TransitionLabel::ChooseDialogue { node_id, label, .. },
            ConsumerKind::DialogueChoice {
                node_id: n,
                label: l,
            },
        ) => node_id == n && label == l,
        _ => false,
    }
}

fn int_val(st: &WorldState, var_id: u16) -> i64 {
    match st.vars[var_id as usize] {
        Value::Int(n) => n,
        _ => 0,
    }
}

/// Runs the complete `jaquay economy` audit over `prog`.
pub fn audit_economy(
    prog: &CompiledProgram,
    cfg: EconomyConfig,
    overrides: &EconomyOverrides,
) -> Result<EconomyReport, String> {
    let opts = CheckOptions {
        max_states: cfg.max_states,
        ..CheckOptions::default()
    };
    let (graph, _) = StateGraph::explore_with_options_inner(prog, prog.initial_states(), opts);
    let n = graph.states.len();
    let sys_vars = system_var_ids(prog);

    let resource_ids = resolve_resources(prog, &graph, &sys_vars, overrides.resources.as_deref())?;
    let targets = collect_targets(prog, overrides.targets.as_deref());
    let key_items = resolve_key_items(prog, &sys_vars, overrides.key_items.as_deref())?;
    let loadout_vars = resolve_loadouts(prog, &graph, &sys_vars, overrides.loadouts.as_deref())?;

    let tracked_resources: Vec<String> = resource_ids
        .iter()
        .map(|&id| prog.vars[id as usize].name.clone())
        .collect();
    let audited_targets: Vec<String> = targets.iter().map(|t| t.name.clone()).collect();

    if graph.truncated {
        return Ok(EconomyReport {
            states_explored: n,
            truncated: true,
            tracked_resources,
            audited_targets,
            spend_softlocks: Vec::new(),
            disposable_key_items: Vec::new(),
            arbitrage_cycles: Vec::new(),
            loadouts: Vec::new(),
            strict: cfg.strict,
            overall_pass: false,
        });
    }

    let mut nav_cache = NavCache::new(n, prog.regions.len());

    // Evaluate all audited targets once across the graph.
    let mut target_hits: Vec<Vec<bool>> = Vec::with_capacity(targets.len());
    let mut target_unless_hits: Vec<Vec<bool>> = Vec::with_capacity(targets.len());
    let mut target_can_reach: Vec<Vec<bool>> = Vec::with_capacity(targets.len());
    let mut target_root_reachable: Vec<bool> = Vec::with_capacity(targets.len());

    for t in &targets {
        let uses_nav_t = expr_uses_nav(&t.expr);
        let mut hit = vec![false; n];
        for (sid, slot) in hit.iter_mut().enumerate() {
            *slot = eval_bool_cached(prog, &graph, sid, &t.expr, uses_nav_t, &mut nav_cache);
        }
        let unless_hit = if let Some(u_expr) = &t.unless {
            let uses_nav_u = expr_uses_nav(u_expr);
            let mut uh = vec![false; n];
            for (sid, slot) in uh.iter_mut().enumerate() {
                *slot = eval_bool_cached(prog, &graph, sid, u_expr, uses_nav_u, &mut nav_cache);
            }
            uh
        } else {
            vec![false; n]
        };
        let ef = backward_ef(&graph, &hit);
        let root_ok = (0..graph.num_roots).any(|r| ef[r]);
        target_hits.push(hit);
        target_unless_hits.push(unless_hit);
        target_can_reach.push(ef);
        target_root_reachable.push(root_ok);
    }

    // Precompute non-resource equivalence classes (shared by Pillar 1 Post-PONR and Pillar 3 Arbitrage).
    let mut excluded_mask = vec![false; prog.vars.len()];
    for &rid in &resource_ids {
        excluded_mask[rid as usize] = true;
    }
    let mut state_keys: Vec<NonResourceKey> = Vec::with_capacity(n);
    let mut key_groups: HashMap<NonResourceKey, Vec<usize>> = HashMap::new();
    for sid in 0..n {
        let key = non_resource_key(&graph.states[sid], &excluded_mask);
        key_groups.entry(key.clone()).or_default().push(sid);
        state_keys.push(key);
    }

    // ── Pillar 1: Spend-softlock & post-PONR supply audit ─────────────────────────
    let spend_softlocks = audit_spend_softlocks(
        prog,
        &graph,
        &resource_ids,
        &targets,
        &target_hits,
        &target_unless_hits,
        &target_can_reach,
        &target_root_reachable,
    );

    // ── Pillar 2: Irrecoverable key-item disposal audit ───────────────────────────
    let disposable_key_items = audit_disposable_key_items(
        prog,
        &graph,
        &key_items,
        &targets,
        &target_hits,
        &target_can_reach,
    );

    // ── Pillar 3: Infinite-arbitrage / positive-delta cycle detector ──────────────
    let arbitrage_cycles =
        audit_arbitrage_cycles(prog, &graph, &resource_ids, &state_keys, &key_groups);

    // ── Pillar 4: Prepared-loadout & key-action coverage ──────────────────────────
    let loadouts = audit_loadouts(
        prog,
        &graph,
        &loadout_vars,
        &targets,
        &target_hits,
        &target_root_reachable,
    );

    let strict_loadout_violation = cfg.strict
        && loadouts
            .iter()
            .any(|l| l.gates.iter().any(|g| !g.has_fallback && g.blocks_main_goal));

    let overall_pass = spend_softlocks.is_empty()
        && disposable_key_items.is_empty()
        && arbitrage_cycles.is_empty()
        && !strict_loadout_violation;

    Ok(EconomyReport {
        states_explored: n,
        truncated: false,
        tracked_resources,
        audited_targets,
        spend_softlocks,
        disposable_key_items,
        arbitrage_cycles,
        loadouts,
        strict: cfg.strict,
        overall_pass,
    })
}

fn counterfactual_can_reach(
    prog: &CompiledProgram,
    start: &WorldState,
    goal_expr: &IrExpr,
    uses_nav: bool,
) -> bool {
    let eval_goal = |st: &WorldState| -> bool {
        let ctx = EvalCtx::new(prog, st);
        if uses_nav {
            let Ok(adj) = open_nav_adjacency(prog, st) else {
                return false;
            };
            eval_bool_with_nav(goal_expr, ctx, Some(&adj)).unwrap_or(false)
        } else {
            eval_bool(goal_expr, ctx).unwrap_or(false)
        }
    };
    if eval_goal(start) {
        return true;
    }
    let mut visited: HashSet<WorldState> = HashSet::new();
    let mut q: VecDeque<WorldState> = VecDeque::new();
    visited.insert(start.clone());
    q.push_back(start.clone());
    while let Some(cur) = q.pop_front() {
        for step in step_all_enabled(prog, &cur) {
            if step.violation.is_some() {
                continue;
            }
            if eval_goal(&step.next_state) {
                return true;
            }
            if visited.len() < MAX_COUNTERFACTUAL_STATES && visited.insert(step.next_state.clone())
            {
                q.push_back(step.next_state);
            }
        }
    }
    false
}

#[allow(clippy::too_many_arguments)]
fn audit_spend_softlocks(
    prog: &CompiledProgram,
    graph: &StateGraph,
    resource_ids: &[u16],
    targets: &[AuditedTarget],
    target_hits: &[Vec<bool>],
    target_unless_hits: &[Vec<bool>],
    target_can_reach: &[Vec<bool>],
    target_root_reachable: &[bool],
) -> Vec<SpendSoftlockFinding> {
    if resource_ids.is_empty() || targets.is_empty() {
        return Vec::new();
    }

    // Deduplicate by (kind_ord, resource_name, target_name, transition_label), keeping shortest BFS depth.
    type DedupKey = (u8, String, String, String);
    type BestCandidate = (usize, usize, usize, TransitionLabel, u16, usize, Option<i64>);
    let mut best: BTreeMap<DedupKey, BestCandidate> = BTreeMap::new();

    for (t_idx, target) in targets.iter().enumerate() {
        if !target_root_reachable[t_idx] {
            continue;
        }
        let hit_t = &target_hits[t_idx];
        let hit_u = &target_unless_hits[t_idx];
        let can_t = &target_can_reach[t_idx];
        let uses_nav_t = expr_uses_nav(&target.expr);

        // Precompute surviving resource values per `(TransitionLabel, rid)` where taking `lbl` stays in `EF(target)`.
        let mut surviving_vals: HashMap<(TransitionLabel, u16), BTreeSet<i64>> = HashMap::new();
        for (u, edges) in graph.edges.iter().enumerate() {
            let su = &graph.states[u];
            for (lbl, v_ref) in edges {
                if can_t[*v_ref] {
                    for &rid in resource_ids {
                        surviving_vals
                            .entry((lbl.clone(), rid))
                            .or_default()
                            .insert(int_val(su, rid));
                    }
                }
            }
        }
        let mut cf_cache: HashMap<WorldState, bool> = HashMap::new();

        for (u, edges) in graph.edges.iter().enumerate() {
            if hit_t[u] || hit_u[u] || !can_t[u] {
                continue;
            }
            let su = &graph.states[u];
            let depth_u = depth_from_root(graph, u);

            for (lbl, v_ref) in edges {
                let v = *v_ref;
                if hit_t[v] || hit_u[v] || can_t[v] {
                    continue;
                }
                let sv = &graph.states[v];
                let lbl_str = prog.format_label(lbl);

                // Case A: Direct spend-softlock (resource strictly decreased on u -> v).
                let mut any_decreased = false;
                for &rid in resource_ids {
                    let before = int_val(su, rid);
                    let after = int_val(sv, rid);
                    if after < before {
                        any_decreased = true;
                        let rname = prog.vars[rid as usize].name.clone();
                        let dk = (0u8, rname, target.name.clone(), lbl_str.clone());
                        let replace = best.get(&dk).is_none_or(|prev| {
                            (depth_u, u, v) < (prev.0, prev.1, prev.2)
                        });
                        if replace {
                            best.insert(dk, (depth_u, u, v, lbl.clone(), rid, t_idx, None));
                        }
                    }
                }

                // Case B: Post-PONR supply trap (counterfactual resource causality):
                // No resource decreased on `u -> v`, yet raising ONLY `v[rid]` to an achievable
                // surviving level `c > u[rid]` observed at the same transition `lbl` rescues `EF(target)`.
                if !any_decreased {
                    for &rid in resource_ids {
                        let u_val = int_val(su, rid);
                        let Some(cands) = surviving_vals.get(&(lbl.clone(), rid)) else {
                            continue;
                        };
                        let mut min_surviving: Option<i64> = None;
                        for &c in cands.range((u_val + 1)..) {
                            let mut v_cf = sv.clone();
                            v_cf.vars.set(rid as usize, Value::Int(c));
                            let rescues = if let Some(&sid) = graph.state_ids.get(&v_cf) {
                                can_t[sid]
                            } else if let Some(&cached) = cf_cache.get(&v_cf) {
                                cached
                            } else {
                                let ok = counterfactual_can_reach(prog, &v_cf, &target.expr, uses_nav_t);
                                cf_cache.insert(v_cf, ok);
                                ok
                            };
                            if rescues {
                                min_surviving = Some(c);
                                break;
                            }
                        }
                        if let Some(min_req) = min_surviving {
                            let rname = prog.vars[rid as usize].name.clone();
                            let dk = (1u8, rname, target.name.clone(), lbl_str.clone());
                            let replace = best.get(&dk).is_none_or(|prev| {
                                (depth_u, u, v) < (prev.0, prev.1, prev.2)
                            });
                            if replace {
                                best.insert(
                                    dk,
                                    (depth_u, u, v, lbl.clone(), rid, t_idx, Some(min_req)),
                                );
                            }
                        }
                    }
                }
            }
        }
    }

    let mut findings = Vec::with_capacity(best.len());
    for ((kind_ord, rname, tname, lbl_str), (_, u, v, lbl, rid, t_idx, min_surv)) in best {
        let kind = if kind_ord == 0 {
            SpendSoftlockKind::DirectSpendSoftlock
        } else {
            SpendSoftlockKind::PostPonrSupplyTrap
        };
        let before = int_val(&graph.states[u], rid);
        let after = int_val(&graph.states[v], rid);
        let (witness_trace, trace_replayed) = reconstruct_transition_trace(prog, graph, u, v, &lbl);
        let detail = match kind {
            SpendSoftlockKind::DirectSpendSoftlock => format!(
                "spending '{rname}' ({before} -> {after}) via `{lbl_str}` permanently locks out target '{tname}'"
            ),
            SpendSoftlockKind::PostPonrSupplyTrap => format!(
                "crossing `{lbl_str}` with '{rname} = {before}' permanently locks out target '{tname}' (survives with '{rname} >= {}')",
                min_surv.unwrap_or(before + 1)
            ),
        };
        findings.push(SpendSoftlockFinding {
            kind,
            resource: rname,
            target: tname,
            is_main_goal: targets[t_idx].is_main_goal,
            transition: lbl_str,
            resource_before: before,
            resource_after: after,
            min_surviving_resource: min_surv,
            witness_trace,
            trace_replayed,
            detail,
        });
    }
    findings
}

fn build_consumer_sites_for_item(
    prog: &CompiledProgram,
    graph: &StateGraph,
    item: &KeyItemSpec,
    targets: &[AuditedTarget],
    target_hits: &[Vec<bool>],
    target_can_reach: &[Vec<bool>],
) -> Vec<ConsumerSite> {
    let n = graph.states.len();
    let mut sites = Vec::new();

    // 1. Navmap edges whose guard positively references `item`.
    for edge in &prog.nav_edges {
        if expr_mentions_item_positively(&edge.guard, item) {
            let mut hit = vec![false; n];
            for (sid, edges) in graph.edges.iter().enumerate() {
                if edges.iter().any(|(lbl, _)| {
                    matches!(lbl, TransitionLabel::Move { from, to } if *from == edge.from && *to == edge.to)
                }) {
                    hit[sid] = true;
                }
            }
            let can_reach = backward_ef(graph, &hit);
            let from_name = &prog.regions[edge.from as usize];
            let to_name = &prog.regions[edge.to as usize];
            sites.push(ConsumerSite {
                label: format!("nav:{from_name}->{to_name}"),
                kind: ConsumerKind::NavEdge {
                    from: edge.from,
                    to: edge.to,
                },
                hit,
                can_reach,
            });
        }
    }

    // 2. Actions whose requires positively references `item`.
    for act in &prog.actions {
        if act
            .requires
            .iter()
            .any(|c| expr_mentions_item_positively(&c.expr, item))
        {
            let mut hit = vec![false; n];
            for (sid, edges) in graph.edges.iter().enumerate() {
                if edges
                    .iter()
                    .any(|(lbl, _)| matches!(lbl, TransitionLabel::Action { action_id, .. } if *action_id == act.id))
                {
                    hit[sid] = true;
                }
            }
            let can_reach = backward_ef(graph, &hit);
            sites.push(ConsumerSite {
                label: format!("action:{}", act.name),
                kind: ConsumerKind::Action { action_id: act.id },
                hit,
                can_reach,
            });
        }
    }

    // 3. Dialogue node requires & choice options positively referencing `item`.
    for node in &prog.nodes {
        if node
            .requires
            .iter()
            .any(|c| expr_mentions_item_positively(&c.expr, item))
        {
            let mut hit = vec![false; n];
            for (sid, edges) in graph.edges.iter().enumerate() {
                if edges.iter().any(|(lbl, _)| {
                    matches!(lbl, TransitionLabel::EnterDialogue { node_id, .. } if *node_id == node.id)
                }) {
                    hit[sid] = true;
                }
            }
            let can_reach = backward_ef(graph, &hit);
            sites.push(ConsumerSite {
                label: format!("dialogue:{}", node.title),
                kind: ConsumerKind::DialogueEnter { node_id: node.id },
                hit,
                can_reach,
            });
        }
        let mut seen_choice_labels = BTreeSet::new();
        for instr in &node.instrs {
            if let DialogueInstr::Choice { options } = instr {
                for opt in options {
                    if opt
                        .cond
                        .as_ref()
                        .is_some_and(|c| expr_mentions_item_positively(c, item))
                        && seen_choice_labels.insert(opt.label.clone())
                    {
                        let mut hit = vec![false; n];
                        for (sid, edges) in graph.edges.iter().enumerate() {
                            if edges.iter().any(|(lbl, _)| {
                                matches!(
                                    lbl,
                                    TransitionLabel::ChooseDialogue { node_id, label, .. }
                                        if *node_id == node.id && label == &opt.label
                                )
                            }) {
                                hit[sid] = true;
                            }
                        }
                        let can_reach = backward_ef(graph, &hit);
                        sites.push(ConsumerSite {
                            label: format!("choice:{}:{}", node.title, opt.label),
                            kind: ConsumerKind::DialogueChoice {
                                node_id: node.id,
                                label: opt.label.clone(),
                            },
                            hit,
                            can_reach,
                        });
                    }
                }
            }
        }
    }

    // 4. Audited targets whose expression positively references `item`.
    for (t_idx, target) in targets.iter().enumerate() {
        if expr_mentions_item_positively(&target.expr, item) {
            sites.push(ConsumerSite {
                label: format!("target:{}", target.name),
                kind: ConsumerKind::Target,
                hit: target_hits[t_idx].clone(),
                can_reach: target_can_reach[t_idx].clone(),
            });
        }
    }

    sites
}

fn audit_disposable_key_items(
    prog: &CompiledProgram,
    graph: &StateGraph,
    key_items: &[KeyItemSpec],
    targets: &[AuditedTarget],
    target_hits: &[Vec<bool>],
    target_can_reach: &[Vec<bool>],
) -> Vec<DisposableKeyItemFinding> {
    let n = graph.states.len();
    type DedupKey = (String, String);
    type BestDisposal = (usize, usize, usize, TransitionLabel, Vec<String>);
    let mut best: BTreeMap<DedupKey, BestDisposal> = BTreeMap::new();

    for item in key_items {
        let mut owned = vec![false; n];
        let mut any_owned = false;
        for (sid, slot) in owned.iter_mut().enumerate() {
            let own = item.is_owned(&graph.states[sid]);
            *slot = own;
            any_owned |= own;
        }
        if !any_owned {
            continue;
        }

        // Fast check: does any transition lose `item`?
        let mut has_loss = false;
        'loss_scan: for (u, edges) in graph.edges.iter().enumerate() {
            if !owned[u] {
                continue;
            }
            for (_, v) in edges {
                if !owned[*v] {
                    has_loss = true;
                    break 'loss_scan;
                }
            }
        }
        if !has_loss {
            continue;
        }

        let consumers =
            build_consumer_sites_for_item(prog, graph, item, targets, target_hits, target_can_reach);
        if consumers.is_empty() {
            continue;
        }

        let can_recover = backward_ef(graph, &owned);
        let item_label = item.label();

        for (u, edges) in graph.edges.iter().enumerate() {
            if !owned[u] {
                continue;
            }
            let depth_u = depth_from_root(graph, u);
            for (lbl, v_ref) in edges {
                let v = *v_ref;
                if owned[v] || can_recover[v] {
                    continue;
                }
                let mut lost_consumers = Vec::new();
                for c in &consumers {
                    if is_same_consumer(lbl, &c.kind) {
                        continue;
                    }
                    if matches!(c.kind, ConsumerKind::Target) && (c.hit[u] || c.hit[v]) {
                        continue;
                    }
                    if c.can_reach[u] && !c.can_reach[v] {
                        lost_consumers.push(c.label.clone());
                    }
                }
                if lost_consumers.is_empty() {
                    continue;
                }
                lost_consumers.sort();
                lost_consumers.dedup();
                let lbl_str = prog.format_label(lbl);
                let dk = (item_label.clone(), lbl_str);
                let replace = best.get(&dk).is_none_or(|prev| {
                    (depth_u, u, v) < (prev.0, prev.1, prev.2)
                });
                if replace {
                    best.insert(dk, (depth_u, u, v, lbl.clone(), lost_consumers));
                }
            }
        }
    }

    let mut findings = Vec::with_capacity(best.len());
    for ((item_label, lbl_str), (_, u, v, lbl, lost_consumers)) in best {
        let (witness_trace, trace_replayed) = reconstruct_transition_trace(prog, graph, u, v, &lbl);
        let detail = format!(
            "transition `{lbl_str}` irrecoverably removes key item '{item_label}', permanently locking out: {}",
            lost_consumers.join(", ")
        );
        findings.push(DisposableKeyItemFinding {
            item: item_label,
            transition: lbl_str,
            lost_consumers,
            witness_trace,
            trace_replayed,
            detail,
        });
    }
    findings
}

fn dominates_resources(s1: &WorldState, s2: &WorldState, resource_ids: &[u16]) -> bool {
    let mut any_strict = false;
    for &rid in resource_ids {
        let a = int_val(s1, rid);
        let b = int_val(s2, rid);
        if b < a {
            return false;
        }
        if b > a {
            any_strict = true;
        }
    }
    any_strict
}

fn audit_arbitrage_cycles(
    prog: &CompiledProgram,
    graph: &StateGraph,
    resource_ids: &[u16],
    state_keys: &[NonResourceKey],
    key_groups: &HashMap<NonResourceKey, Vec<usize>>,
) -> Vec<ArbitrageCycleFinding> {
    if resource_ids.is_empty() {
        return Vec::new();
    }

    // Collect candidate starting states that belong to a multi-state non-resource equivalence class
    // containing at least one state strictly dominating them on `resource_ids`.
    let mut candidates: Vec<(usize, usize)> = Vec::new();
    for (sid, key) in state_keys.iter().enumerate() {
        let Some(peers) = key_groups.get(key) else {
            continue;
        };
        if peers.len() < 2 {
            continue;
        }
        let s1 = &graph.states[sid];
        let has_dom = peers
            .iter()
            .any(|&p| p != sid && dominates_resources(s1, &graph.states[p], resource_ids));
        if has_dom {
            candidates.push((depth_from_root(graph, sid), sid));
        }
    }
    candidates.sort_unstable();

    // Deduplicate by canonical cyclic rotation of cycle action labels.
    let mut seen_cycles: BTreeSet<Vec<String>> = BTreeSet::new();
    let mut findings: Vec<ArbitrageCycleFinding> = Vec::new();

    for (_, s1) in candidates.into_iter().take(MAX_ARBITRAGE_SEARCHES) {
        let key1 = &state_keys[s1];
        let st1 = &graph.states[s1];

        // Bounded forward BFS from s1 to find the shortest positive-delta projection cycle s1 ->+ s2.
        let mut parent: HashMap<usize, (usize, TransitionLabel)> = HashMap::new();
        let mut q: VecDeque<(usize, usize)> = VecDeque::new();
        let mut found_s2: Option<usize> = None;

        'bfs: for (lbl, dst) in &graph.edges[s1] {
            let dst = *dst;
            if dst != s1 && &state_keys[dst] == key1 && dominates_resources(st1, &graph.states[dst], resource_ids) {
                parent.insert(dst, (s1, lbl.clone()));
                found_s2 = Some(dst);
                break 'bfs;
            }
            if dst != s1 && !parent.contains_key(&dst) {
                parent.insert(dst, (s1, lbl.clone()));
                q.push_back((dst, 1));
            }
        }

        while found_s2.is_none() {
            let Some((cur, dist)) = q.pop_front() else {
                break;
            };
            if dist >= MAX_ARBITRAGE_STEPS || parent.len() >= MAX_ARBITRAGE_VISITED_PER_START {
                continue;
            }
            for (lbl, dst) in &graph.edges[cur] {
                let dst = *dst;
                if dst == s1 {
                    continue;
                }
                if &state_keys[dst] == key1
                    && dominates_resources(st1, &graph.states[dst], resource_ids)
                {
                    parent.insert(dst, (cur, lbl.clone()));
                    found_s2 = Some(dst);
                    break;
                }
                if let std::collections::hash_map::Entry::Vacant(e) = parent.entry(dst) {
                    e.insert((cur, lbl.clone()));
                    q.push_back((dst, dist + 1));
                }
            }
        }

        let Some(s2) = found_s2 else {
            continue;
        };

        // Reconstruct cycle path s1 ->+ s2.
        let mut cycle_edges: Vec<(TransitionLabel, usize)> = Vec::new();
        let mut cur = s2;
        while cur != s1 {
            let Some((prev, lbl)) = parent.get(&cur) else {
                break;
            };
            cycle_edges.push((lbl.clone(), cur));
            cur = *prev;
        }
        if cur != s1 || cycle_edges.is_empty() {
            continue;
        }
        cycle_edges.reverse();

        let cycle_actions: Vec<String> = cycle_edges
            .iter()
            .map(|(lbl, _)| prog.format_label(lbl))
            .collect();
        let sig = canonical_cycle_signature(&cycle_actions);
        if !seen_cycles.insert(sig) {
            continue;
        }

        let st2 = &graph.states[s2];
        let mut resource_deltas = Vec::new();
        for &rid in resource_ids {
            let before = int_val(st1, rid);
            let after = int_val(st2, rid);
            if after != before {
                resource_deltas.push(ResourceDelta {
                    resource: prog.vars[rid as usize].name.clone(),
                    before,
                    after,
                    delta: after - before,
                });
            }
        }

        let (cycle_start_index, witness_trace, trace_replayed) =
            reconstruct_prefix_and_cycle_trace(prog, graph, s1, &cycle_edges);
        let delta_summary: Vec<String> = resource_deltas
            .iter()
            .map(|d| format!("{} {:+} ({} -> {})", d.resource, d.delta, d.before, d.after))
            .collect();
        let detail = format!(
            "{}-step positive-delta arbitrage cycle [{}] yields {} with zero net non-resource cost",
            cycle_actions.len(),
            cycle_actions.join(" -> "),
            delta_summary.join(", ")
        );
        findings.push(ArbitrageCycleFinding {
            cycle_actions,
            resource_deltas,
            cycle_start_index,
            witness_trace,
            trace_replayed,
            detail,
        });
    }

    findings.sort_by(|a, b| a.cycle_actions.cmp(&b.cycle_actions));
    findings
}

fn audit_loadouts(
    prog: &CompiledProgram,
    graph: &StateGraph,
    loadout_vars: &[(u16, u16)],
    targets: &[AuditedTarget],
    target_hits: &[Vec<bool>],
    target_root_reachable: &[bool],
) -> Vec<LoadoutAudit> {
    let n = graph.states.len();
    let mut audits = Vec::with_capacity(loadout_vars.len());

    for &(var_id, enum_id) in loadout_vars {
        let var = &prog.vars[var_id as usize];
        let en = &prog.enums[enum_id as usize];

        let mut min_card = usize::MAX;
        let mut max_card = 0usize;
        let mut used_bits = BTreeSet::new();
        for st in &graph.states {
            if let Value::Set(bs) = st.vars[var_id as usize] {
                let mut card = 0usize;
                for bit in 0..en.variants.len() {
                    if bs.contains(bit as u32) {
                        card += 1;
                        used_bits.insert(bit);
                    }
                }
                min_card = min_card.min(card);
                max_card = max_card.max(card);
            }
        }
        if min_card == usize::MAX {
            min_card = 0;
        }

        let mut add_set = BTreeSet::new();
        let mut rem_set = BTreeSet::new();
        for (u, edges) in graph.edges.iter().enumerate() {
            let Value::Set(bs_u) = graph.states[u].vars[var_id as usize] else {
                continue;
            };
            for (lbl, v) in edges {
                let Value::Set(bs_v) = graph.states[*v].vars[var_id as usize] else {
                    continue;
                };
                if bs_u == bs_v {
                    continue;
                }
                let mut added = false;
                let mut removed = false;
                for bit in 0..en.variants.len() {
                    if !bs_u.contains(bit as u32) && bs_v.contains(bit as u32) {
                        added = true;
                    }
                    if bs_u.contains(bit as u32) && !bs_v.contains(bit as u32) {
                        removed = true;
                    }
                }
                let lbl_str = prog.format_label(lbl);
                if added {
                    add_set.insert(lbl_str.clone());
                }
                if removed {
                    rem_set.insert(lbl_str);
                }
            }
        }

        let mut gates = Vec::new();

        for (v_idx, variant_name) in en.variants.iter().enumerate() {
            let variant_id = v_idx as u16;
            // Identify all transitions guarded by `variant_id in var_id`.
            let mut gated_nav: Vec<(u16, u16)> = Vec::new();
            let mut gated_actions: Vec<u16> = Vec::new();
            let mut gated_nodes: Vec<u16> = Vec::new();
            let mut gated_choices: Vec<(u16, String)> = Vec::new();

            for edge in &prog.nav_edges {
                if expr_mentions_set_member_positively(&edge.guard, var_id, variant_id, true) {
                    gated_nav.push((edge.from, edge.to));
                }
            }
            for act in &prog.actions {
                if act
                    .requires
                    .iter()
                    .any(|c| expr_mentions_set_member_positively(&c.expr, var_id, variant_id, true))
                {
                    gated_actions.push(act.id);
                }
            }
            for node in &prog.nodes {
                if node
                    .requires
                    .iter()
                    .any(|c| expr_mentions_set_member_positively(&c.expr, var_id, variant_id, true))
                {
                    gated_nodes.push(node.id);
                }
                let mut seen_c = BTreeSet::new();
                for instr in &node.instrs {
                    if let DialogueInstr::Choice { options } = instr {
                        for opt in options {
                            if opt.cond.as_ref().is_some_and(|c| {
                                expr_mentions_set_member_positively(c, var_id, variant_id, true)
                            }) && seen_c.insert(opt.label.clone())
                            {
                                gated_choices.push((node.id, opt.label.clone()));
                            }
                        }
                    }
                }
            }

            if gated_nav.is_empty()
                && gated_actions.is_empty()
                && gated_nodes.is_empty()
                && gated_choices.is_empty()
            {
                continue;
            }

            // Compute reachable states without traversing ANY gate that requires `variant_id in var_id`.
            let mut reach_without = vec![false; n];
            let mut q = VecDeque::new();
            for (r, slot) in reach_without.iter_mut().enumerate().take(graph.num_roots) {
                if !*slot {
                    *slot = true;
                    q.push_back(r);
                }
            }
            while let Some(u) = q.pop_front() {
                for (lbl, dst) in &graph.edges[u] {
                    let dst = *dst;
                    let blocked = match lbl {
                        TransitionLabel::Move { from, to } => gated_nav.contains(&(*from, *to)),
                        TransitionLabel::Action { action_id, .. } => {
                            gated_actions.contains(action_id)
                        }
                        TransitionLabel::EnterDialogue { node_id, .. } => {
                            gated_nodes.contains(node_id)
                        }
                        TransitionLabel::ChooseDialogue { node_id, label, .. } => {
                            gated_choices.iter().any(|(nid, l)| nid == node_id && l == label)
                        }
                    };
                    if !blocked && !reach_without[dst] {
                        reach_without[dst] = true;
                        q.push_back(dst);
                    }
                }
            }

            let mut blocked_targets = Vec::new();
            let mut blocks_main_goal = false;
            for (t_idx, target) in targets.iter().enumerate() {
                if !target_root_reachable[t_idx] {
                    continue;
                }
                let still_hit = (0..n).any(|sid| reach_without[sid] && target_hits[t_idx][sid]);
                if !still_hit {
                    blocked_targets.push(target.name.clone());
                    if target.is_main_goal {
                        blocks_main_goal = true;
                    }
                }
            }

            for &(from, to) in &gated_nav {
                let from_name = &prog.regions[from as usize];
                let to_name = &prog.regions[to as usize];
                let to_reachable_without = prog.loc_var_id.is_some_and(|loc_id| {
                    (0..n).any(|sid| {
                        reach_without[sid]
                            && graph.states[sid].vars[loc_id as usize] == Value::Region(to)
                    })
                });
                let has_fallback = to_reachable_without && blocked_targets.is_empty();
                let detail = if has_fallback {
                    format!(
                        "navmap gate `{from_name} -> {to_name}` uses `{variant_name}`, but region `{to_name}` and all audited targets have fallback paths without it"
                    )
                } else if !to_reachable_without {
                    format!(
                        "navmap gate `{from_name} -> {to_name}` strictly requires `{variant_name}` (region `{to_name}` has no fallback path)"
                    )
                } else {
                    format!(
                        "navmap gate `{from_name} -> {to_name}` requires `{variant_name}` for target(s): {}",
                        blocked_targets.join(", ")
                    )
                };
                gates.push(LoadoutGateCoverage {
                    ability: variant_name.clone(),
                    gate: format!("nav:{from_name}->{to_name}"),
                    gate_kind: "nav_edge".into(),
                    has_fallback,
                    blocked_targets: blocked_targets.clone(),
                    blocks_main_goal,
                    detail,
                });
            }

            for &aid in &gated_actions {
                let aname = &prog.actions[aid as usize].name;
                let has_fallback = blocked_targets.is_empty();
                let detail = if has_fallback {
                    format!(
                        "action `{aname}` uses `{variant_name}`, with fallback paths keeping all audited targets reachable"
                    )
                } else {
                    format!(
                        "action `{aname}` strictly requires `{variant_name}` for target(s): {}",
                        blocked_targets.join(", ")
                    )
                };
                gates.push(LoadoutGateCoverage {
                    ability: variant_name.clone(),
                    gate: format!("action:{aname}"),
                    gate_kind: "action".into(),
                    has_fallback,
                    blocked_targets: blocked_targets.clone(),
                    blocks_main_goal,
                    detail,
                });
            }

            for &nid in &gated_nodes {
                let title = &prog.nodes[nid as usize].title;
                let has_fallback = blocked_targets.is_empty();
                let detail = if has_fallback {
                    format!(
                        "dialogue `{title}` uses `{variant_name}`, with fallback paths keeping all audited targets reachable"
                    )
                } else {
                    format!(
                        "dialogue `{title}` strictly requires `{variant_name}` for target(s): {}",
                        blocked_targets.join(", ")
                    )
                };
                gates.push(LoadoutGateCoverage {
                    ability: variant_name.clone(),
                    gate: format!("dialogue:{title}"),
                    gate_kind: "dialogue".into(),
                    has_fallback,
                    blocked_targets: blocked_targets.clone(),
                    blocks_main_goal,
                    detail,
                });
            }

            for (nid, choice_lbl) in &gated_choices {
                let title = &prog.nodes[*nid as usize].title;
                let has_fallback = blocked_targets.is_empty();
                let detail = if has_fallback {
                    format!(
                        "choice `{title}::{choice_lbl}` uses `{variant_name}`, with fallback paths keeping all audited targets reachable"
                    )
                } else {
                    format!(
                        "choice `{title}::{choice_lbl}` strictly requires `{variant_name}` for target(s): {}",
                        blocked_targets.join(", ")
                    )
                };
                gates.push(LoadoutGateCoverage {
                    ability: variant_name.clone(),
                    gate: format!("choice:{title}:{choice_lbl}"),
                    gate_kind: "dialogue_choice".into(),
                    has_fallback,
                    blocked_targets: blocked_targets.clone(),
                    blocks_main_goal,
                    detail,
                });
            }
        }

        audits.push(LoadoutAudit {
            var_name: var.name.clone(),
            enum_name: en.name.clone(),
            min_cardinality: min_card,
            max_cardinality: max_card,
            abilities_used: used_bits
                .into_iter()
                .map(|b| en.variants[b].clone())
                .collect(),
            add_transitions: add_set.into_iter().collect(),
            remove_transitions: rem_set.into_iter().collect(),
            gates,
        });
    }

    audits
}
