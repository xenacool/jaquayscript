//! Compact quotient-cube and reaction-quotient NDJSON intermediate state-space export
//! (`jaquay export --format cubes|ndjson`, Issue #17).
//!
//! Provides two lossless, deterministic, zero-dependency representations:
//! 1. **Disjoint Prime-Implicant Cubes (`--format cubes`):** Projects the reachable state set
//!    (explicit `StateGraph` or symbolic ROBBD) onto selected variables (or active dialogue/guard
//!    variables by default) and collapses full-domain don't-cares (`*`), contiguous integer ranges
//!    (`lo..=hi`), and value sets (`{a, b}`) via a canonical reduced multi-valued decision diagram.
//!    Guaranteed pairwise disjoint and set-equivalent to the exact reachable projection.
//! 2. **Reaction-Quotient NDJSON (`--format ndjson`):** Partitions reachable states into exact
//!    dialogue/match-guard equivalence classes (bisimulation quotient under current dialogue entry
//!    guards, `<<if>>`/choice guards, and reaction `<<match>>` arms), streaming one uniform JSON
//!    record per class with disjoint cubes, exact state count, SIVI `policy_mass` & `mdp_max_mass`
//!    (plus optional anytime-valid SMC confidence sequences on truncation), matching nodes,
//!    wildcard-hit flag, unused active variables, and a replayed witness trace.

mod symbolic;
use symbolic::{export_cubes_symbolic_inner, export_quotient_symbolic_inner};
use crate::shared::{
    ArmOutcome, ambient_node_matches_state, classify_tuple_outcome, collect_node_reads,
    eval_table_tuple, verify_witness,
};
use crate::smc::ConfidenceSequence;
use crate::stats::{MdpModel, PolicyKind, ProbInterval, edge_player_key_and_weight};
use crate::{
    CheckOptions, NavCache, StateGraph, SymbolicConfig, SymbolicError, TraceStep,
    eval_expr_on_cached,
};
use jaquay_ir::{
    BitSet256, CompiledProgram, DialogueInstr, EvalCtx, IrDialogueNode, IrExpr, IrReactionTable,
    IrType, Value, WorldState, current_region, eval_bool, eval_bool_with_nav, expr_uses_nav,
    open_nav_adjacency, step_all_enabled,
};
use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, HashMap, HashSet};
use std::fmt::Write as _;

/// One coordinate constraint inside a disjoint prime-implicant cube.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Serialize, Deserialize)]
#[serde(tag = "kind", rename_all = "snake_case")]
pub enum CubeConstraint {
    /// Covers EVERY value in the variable's static finite domain (`*`).
    Wildcard,
    /// Single concrete value (`v = value`).
    Exact { value: String },
    /// Contiguous proper sub-range of an `int[lo..hi]` variable (`lo..=hi`).
    IntRange { lo: i64, hi: i64 },
    /// Proper multi-value subset of the domain (`{v1, v2, ...}`).
    OneOf { values: Vec<String> },
}

impl CubeConstraint {
    pub fn format_value(&self) -> String {
        match self {
            CubeConstraint::Wildcard => "*".into(),
            CubeConstraint::Exact { value } => value.clone(),
            CubeConstraint::IntRange { lo, hi } => format!("{lo}..={hi}"),
            CubeConstraint::OneOf { values } => format!("{{{}}}", values.join(", ")),
        }
    }

    pub fn tuple_cardinality(&self, domain_size: Option<u128>) -> u128 {
        match self {
            CubeConstraint::Wildcard => domain_size.unwrap_or(1),
            CubeConstraint::Exact { .. } => 1,
            CubeConstraint::IntRange { lo, hi } => (*hi as i128 - *lo as i128 + 1).max(0) as u128,
            CubeConstraint::OneOf { values } => values.len() as u128,
        }
    }
}

/// Formats a cube as `(v1=Guild, v2=*, v3=0..=2)`.
pub fn format_cube_label(var_names: &[String], constraints: &[CubeConstraint]) -> String {
    if var_names.is_empty() {
        return "()".into();
    }
    let parts: Vec<String> = var_names
        .iter()
        .zip(constraints.iter())
        .map(|(name, c)| format!("{name}={}", c.format_value()))
        .collect();
    format!("({})", parts.join(", "))
}

/// One pairwise-disjoint prime-implicant cube over the projected variables.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct DisjointCube {
    /// Human-readable form, e.g. `(patron=Guild, oath=*, witness=Dead)`.
    pub label: String,
    /// Structured per-variable constraints aligned with `CubeExportReport::vars`.
    pub constraints: Vec<CubeConstraint>,
    /// Map of `var_name -> formatted constraint` for ergonomic `jq`/DuckDB queries.
    pub assignments: BTreeMap<String, String>,
    /// Exact number of distinct projected tuples covered by this cube.
    pub tuple_count: u128,
    /// Exact number of full reachable states in scope covered by this cube.
    pub state_count: u128,
    /// Exact SIVI hitting probability under the selected policy (`None` in symbolic mode).
    #[serde(skip_serializing_if = "Option::is_none")]
    pub policy_mass: Option<ProbInterval>,
    /// Shortest replayed witness trace reaching a state inside this cube.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub witness_trace: Vec<TraceStep>,
    pub trace_replayed: bool,
}

/// Configuration for `jaquay export --format cubes`.
#[derive(Debug, Clone, Copy)]
pub struct CubeExportConfig {
    pub max_states: usize,
    pub max_cubes: usize,
    pub policy: PolicyKind,
    pub epsilon: f64,
    pub max_iters: usize,
    pub include_policy_mass: bool,
    pub include_witnesses: bool,
}

impl Default for CubeExportConfig {
    fn default() -> Self {
        Self {
            max_states: 100_000,
            max_cubes: 4096,
            policy: PolicyKind::Uniform,
            epsilon: 1e-9,
            max_iters: 100_000,
            include_policy_mass: true,
            include_witnesses: true,
        }
    }
}

/// Full deterministic disjoint-cube projection report (`jaquay export --format cubes`).
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct CubeExportReport {
    pub backend: String,
    pub vars: Vec<String>,
    pub scope_node: Option<String>,
    pub scope_when: Option<String>,
    pub truncated: bool,
    pub total_scoped_states: u128,
    pub total_projected_tuples: u128,
    pub cartesian_total: Option<u128>,
    pub cube_count: usize,
    pub compression_ratio: f64,
    pub cubes: Vec<DisjointCube>,
}

/// Anytime-valid sequential SMC estimate attached to a quotient class when truncated.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct SmcClassMass {
    pub lo: f64,
    pub hi: f64,
    pub hits: usize,
    pub samples: usize,
    pub alpha: f64,
}

/// One uniform NDJSON record representing a dialogue/match-guard reaction equivalence class.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct ReactionQuotientClass {
    pub class_id: usize,
    pub backend: String,
    pub truncated: bool,
    pub region: Option<String>,
    /// Human-readable union of the class's disjoint projected cubes.
    pub cube: String,
    /// Structured disjoint cube assignment maps covering this class's projected variables.
    pub cubes: Vec<BTreeMap<String, String>>,
    pub state_count: u128,
    /// Exact SIVI policy hitting probability (`None` in symbolic mode).
    pub policy_mass: Option<ProbInterval>,
    /// Exact SIVI maximum achievable MDP hitting probability (`None` in symbolic mode).
    pub mdp_max_mass: Option<ProbInterval>,
    /// Optional anytime-valid SMC confidence sequence when truncated with `--smc-on-bounded`.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub smc_policy_mass: Option<SmcClassMass>,
    pub matching_nodes: Vec<String>,
    pub wildcard_hit: bool,
    pub unused_active_vars: Vec<String>,
    pub witness_trace: Vec<TraceStep>,
    pub trace_replayed: bool,
}

/// Configuration for `jaquay export --format ndjson`.
#[derive(Debug, Clone, Copy)]
pub struct QuotientExportConfig {
    pub max_states: usize,
    pub max_classes: usize,
    pub max_cubes_per_class: usize,
    pub policy: PolicyKind,
    pub epsilon: f64,
    pub max_iters: usize,
    /// When explicit exploration is truncated, run seeded anytime-valid SMC rollouts to attach
    /// `smc_policy_mass` confidence sequences to every equivalence class.
    pub smc_on_bounded: bool,
    pub smc_samples: usize,
    pub smc_max_steps: usize,
    pub smc_alpha: f64,
    pub smc_seed: u64,
    /// When true, attach a `#27` Jaquaying topology report to `QuotientExportReport.topology`.
    pub include_topology: bool,
}

impl Default for QuotientExportConfig {
    fn default() -> Self {
        Self {
            max_states: 100_000,
            max_classes: 1024,
            max_cubes_per_class: 64,
            policy: PolicyKind::Uniform,
            epsilon: 1e-9,
            max_iters: 100_000,
            smc_on_bounded: false,
            smc_samples: 500,
            smc_max_steps: 256,
            smc_alpha: 0.05,
            smc_seed: 0x9E37_79B9_7F4A_7C15,
            include_topology: false,
        }
    }
}

/// Full deterministic reaction-quotient report (`jaquay export --format ndjson`).
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct QuotientExportReport {
    pub backend: String,
    pub vars: Vec<String>,
    pub truncated: bool,
    pub states_explored: u128,
    pub class_count: usize,
    pub classes: Vec<ReactionQuotientClass>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub topology: Option<crate::topology::TopologyLintReport>,
}

// ---------------------------------------------------------------------------
// Shared Variable, Domain, Guard & Constraint Helpers (Used by Explicit & ROBBD)
// ---------------------------------------------------------------------------

/// Returns the static enumerable finite domain of `vid` if it is a scalar type with `<= 256`
/// values. Returning `None` forbids emitting `*` for that variable (preserving E1 zero-FP).
pub(crate) fn var_static_domain(prog: &CompiledProgram, vid: u16) -> Option<Vec<Value>> {
    match &prog.vars[vid as usize].ty {
        IrType::Bool => Some(vec![Value::Bool(false), Value::Bool(true)]),
        IrType::Enum(eid) => Some(
            (0..prog.enums[*eid as usize].variants.len())
                .map(|i| Value::Enum(i as u16))
                .collect(),
        ),
        IrType::Region => Some(
            (0..prog.regions.len())
                .map(|i| Value::Region(i as u16))
                .collect(),
        ),
        IrType::IntRange { lo, hi } => {
            let span = *hi as i128 - *lo as i128 + 1;
            if span > 0 && span <= 256 {
                Some((*lo..=*hi).map(Value::Int).collect())
            } else {
                None
            }
        }
        IrType::Set(_) | IrType::RegionSet | IrType::Map { .. } | IrType::List { .. } => None,
    }
}

/// Builds a canonical `CubeConstraint` from a non-empty deduplicated list of values `vals`
/// (in domain order for enumerable domains). Emits `Wildcard` **iff** `static_dom` is `Some(dom)`
/// and `vals.len() == dom.len()`.
pub(crate) fn build_cube_constraint(
    prog: &CompiledProgram,
    ty: &IrType,
    static_dom: Option<&[Value]>,
    vals: &[Value],
) -> CubeConstraint {
    if let Some(dom) = static_dom
        && !dom.is_empty()
        && vals.len() == dom.len()
    {
        return CubeConstraint::Wildcard;
    }
    if vals.len() == 1 {
        return CubeConstraint::Exact {
            value: prog.format_value(ty, vals[0]),
        };
    }
    if matches!(ty, IrType::IntRange { .. }) {
        let mut ints: Vec<i64> = vals
            .iter()
            .filter_map(|v| match *v {
                Value::Int(n) => Some(n),
                _ => None,
            })
            .collect();
        if ints.len() == vals.len() && ints.len() >= 2 {
            ints.sort_unstable();
            ints.dedup();
            let contiguous = ints.windows(2).all(|w| w[1] == w[0] + 1);
            if contiguous {
                return CubeConstraint::IntRange {
                    lo: ints[0],
                    hi: *ints.last().unwrap(),
                };
            }
        }
    }
    let formatted: Vec<String> = vals.iter().map(|&v| prog.format_value(ty, v)).collect();
    CubeConstraint::OneOf { values: formatted }
}

pub(crate) fn resolve_optional_var_ids(
    prog: &CompiledProgram,
    var_names: Option<&[String]>,
) -> Result<Option<Vec<u16>>, String> {
    let Some(names) = var_names else {
        return Ok(None);
    };
    if names.is_empty() {
        return Ok(None);
    }
    let mut ids = Vec::with_capacity(names.len());
    let mut seen = HashSet::new();
    for name in names {
        let var = prog
            .vars
            .iter()
            .find(|v| v.name == *name)
            .ok_or_else(|| format!("unknown state variable '{name}'"))?;
        if seen.insert(var.id) {
            ids.push(var.id);
        }
    }
    Ok(Some(ids))
}

pub(crate) fn resolve_node_id(
    prog: &CompiledProgram,
    at_node: Option<&str>,
) -> Result<Option<u16>, String> {
    match at_node {
        None => Ok(None),
        Some(title) => prog
            .nodes
            .iter()
            .find(|n| n.title == title)
            .map(|n| Some(n.id))
            .ok_or_else(|| format!("unknown dialogue node '{title}'")),
    }
}

pub(crate) fn cartesian_size(prog: &CompiledProgram, var_ids: &[u16]) -> Option<u128> {
    let mut total: u128 = 1;
    for &vid in var_ids {
        let dom = prog.domain_size(&prog.vars[vid as usize].ty)?;
        total = total.checked_mul(dom)?;
    }
    Some(total)
}

/// Collects the static mask of variables referenced in dialogue guards/reads, reaction tables,
/// NavMap edge guards, and named `tag` predicates.
pub(crate) fn collect_dialogue_and_guard_var_mask(prog: &CompiledProgram) -> BitSet256 {
    let mut mask = BitSet256::EMPTY;
    for node in &prog.nodes {
        mask = mask.union(collect_node_reads(prog, node.id));
    }
    for table in &prog.reaction_tables {
        for expr in &table.scrutinees {
            mask = mask.union(expr.read_var_mask());
        }
    }
    for edge in &prog.nav_edges {
        mask = mask.union(edge.guard.read_var_mask());
    }
    for tag in &prog.tags {
        mask = mask.union(tag.read_vars);
    }
    mask
}

/// Chooses default projection variables when `--vars` is omitted:
/// 1. Variables in `dialogue_and_guard_mask` that actually vary (`>= 2` values),
/// 2. Else all varying state variables,
/// 3. Else all declared state variables.
pub(crate) fn default_projection_vars(prog: &CompiledProgram, varying_mask: BitSet256) -> Vec<u16> {
    let guard_mask = collect_dialogue_and_guard_var_mask(prog);
    let preferred: Vec<u16> = (0..prog.vars.len())
        .filter(|&vid| guard_mask.contains(vid as u32) && varying_mask.contains(vid as u32))
        .map(|vid| vid as u16)
        .collect();
    if !preferred.is_empty() {
        return preferred;
    }
    let varying: Vec<u16> = (0..prog.vars.len())
        .filter(|&vid| varying_mask.contains(vid as u32))
        .map(|vid| vid as u16)
        .collect();
    if !varying.is_empty() {
        return varying;
    }
    (0..prog.vars.len() as u16).collect()
}

pub(crate) fn expr_uses_local(expr: &IrExpr) -> bool {
    let mut found = false;
    expr.visit_preorder(|node| {
        if matches!(node, IrExpr::Local(_)) {
            found = true;
        }
    });
    found
}

/// Collects all deterministic state-pure boolean guard expressions inside `node` (`<<if>>` and
/// choice `when` guards), deduplicated while preserving declaration order.
pub(crate) fn collect_node_guard_exprs(node: &IrDialogueNode) -> Vec<IrExpr> {
    let mut out = Vec::new();
    for instr in &node.instrs {
        match instr {
            DialogueInstr::JumpIfFalse { cond, .. } => {
                if !expr_uses_local(cond) && !out.contains(cond) {
                    out.push(cond.clone());
                }
            }
            DialogueInstr::Choice { options } => {
                for opt in options {
                    if let Some(c) = &opt.cond
                        && !expr_uses_local(c)
                        && !out.contains(c)
                    {
                        out.push(c.clone());
                    }
                }
            }
            _ => {}
        }
    }
    out
}

pub(crate) fn table_is_state_pure(table: &IrReactionTable) -> bool {
    table.scrutinees.iter().all(|e| !expr_uses_local(e))
        && table.arms.iter().all(|a| !expr_uses_local(&a.cond))
}

/// Canonical reaction-equivalence signature shared between explicit and symbolic backends.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub(crate) struct ReactionSignature {
    pub region: Option<u16>,
    /// Sorted IDs of dialogue nodes (regular + `ambient`) currently enterable or active.
    pub matching_nodes: Vec<u16>,
    /// `(node_id, guard_idx, value)` for every guard in every matching node.
    pub dialogue_guards: Vec<(u16, u16, bool)>,
    /// `(table_id, outcome_tag)` for every relevant state-pure reaction table:
    /// `0..arms.len()` = arm index, `u16::MAX - 1` = default, `u16::MAX` = uncovered.
    pub table_outcomes: Vec<(u16, u16)>,
    pub wildcard_hit: bool,
}

fn arm_outcome_tag(outcome: ArmOutcome) -> (u16, bool) {
    match outcome {
        ArmOutcome::Specialized(idx) => (idx as u16, false),
        ArmOutcome::PartialWildcard(idx) | ArmOutcome::FullWildcard(idx) => (idx as u16, true),
        ArmOutcome::Default => (u16::MAX - 1, true),
        ArmOutcome::Uncovered => (u16::MAX, false),
    }
}

pub(crate) fn state_matches_node(
    prog: &CompiledProgram,
    st: &WorldState,
    nid: u16,
    adj: Option<&[jaquay_ir::BitSet256]>,
) -> bool {
    let node = &prog.nodes[nid as usize];
    if let Some(d) = &st.dialogue {
        return d.node_id == nid;
    }
    if node.ambient {
        return ambient_node_matches_state(prog, nid, st);
    }
    let Some(loc_r) = node.location else {
        return false;
    };
    if current_region(prog, st) != Some(loc_r) {
        return false;
    }
    match node.requires_expr() {
        None => true,
        Some(req) => {
            if expr_uses_nav(&req) {
                eval_bool_with_nav(&req, EvalCtx::new(prog, st), adj).unwrap_or(false)
            } else {
                eval_bool(&req, EvalCtx::new(prog, st)).unwrap_or(false)
            }
        }
    }
}

/// Evaluates the exact `ReactionSignature` of a single concrete state `st`.
fn compute_state_reaction_signature(
    prog: &CompiledProgram,
    st: &WorldState,
    node_guards: &[Vec<IrExpr>],
    pure_tables: &[bool],
    adj: Option<&[jaquay_ir::BitSet256]>,
) -> ReactionSignature {
    let region = current_region(prog, st);
    let mut matching_nodes = Vec::new();
    for node in &prog.nodes {
        if state_matches_node(prog, st, node.id, adj) {
            matching_nodes.push(node.id);
        }
    }

    let mut dialogue_guards = Vec::new();
    for &nid in &matching_nodes {
        for (gidx, gexpr) in node_guards[nid as usize].iter().enumerate() {
            let val = if expr_uses_nav(gexpr) {
                eval_bool_with_nav(gexpr, EvalCtx::new(prog, st), adj).unwrap_or(false)
            } else {
                eval_bool(gexpr, EvalCtx::new(prog, st)).unwrap_or(false)
            };
            dialogue_guards.push((nid, gidx as u16, val));
        }
    }

    let mut table_outcomes = Vec::new();
    let mut wildcard_hit = false;
    for (tid, table) in prog.reaction_tables.iter().enumerate() {
        if !pure_tables[tid] {
            continue;
        }
        let relevant = match table.node_id {
            Some(nid) => matching_nodes.binary_search(&nid).is_ok(),
            None => true,
        };
        if !relevant {
            continue;
        }
        if let Some((raw_vals, _)) = eval_table_tuple(prog, st, table) {
            let outcome = classify_tuple_outcome(table, &raw_vals);
            let (tag, is_wc) = arm_outcome_tag(outcome);
            if is_wc {
                wildcard_hit = true;
            }
            table_outcomes.push((table.id, tag));
        }
    }

    ReactionSignature {
        region,
        matching_nodes,
        dialogue_guards,
        table_outcomes,
        wildcard_hit,
    }
}

/// Computes the sound static observed-variable mask for a reaction class given its matching nodes
/// and global reaction tables.
pub(crate) fn class_observed_var_mask(prog: &CompiledProgram, matching_nodes: &[u16]) -> BitSet256 {
    let mut obs = BitSet256::EMPTY;
    if let Some(loc) = prog.loc_var_id {
        obs.set(loc as u32);
    }
    for &nid in matching_nodes {
        obs = obs.union(collect_node_reads(prog, nid));
    }
    for table in &prog.reaction_tables {
        if table.node_id.is_none() {
            for e in &table.scrutinees {
                obs = obs.union(e.read_var_mask());
            }
        }
    }
    obs
}

// ---------------------------------------------------------------------------
// Canonical Reduced MDD Disjoint Cube Extractor (Explicit Backend)
// ---------------------------------------------------------------------------

/// Internal value ordering key ensuring explicit MDD and symbolic ROBBD iterate domains in the
/// exact same canonical order.
fn value_sort_key(prog: &CompiledProgram, ty: &IrType, val: Value) -> (u8, i64, String) {
    match val {
        Value::Bool(b) => (0, if b { 1 } else { 0 }, String::new()),
        Value::Int(n) => (1, n, String::new()),
        Value::Enum(e) => (2, e as i64, String::new()),
        Value::Region(r) => (3, r as i64, String::new()),
        _ => (4, 0, prog.format_value(ty, val)),
    }
}

#[derive(Clone)]
struct MddNode {
    /// Sorted `(value, child_id)` edges.
    edges: Vec<(Value, usize)>,
}

struct MddBuilder<'a> {
    prog: &'a CompiledProgram,
    var_ids: &'a [u16],
    nodes: Vec<MddNode>,
    unique: HashMap<(usize, Vec<(Value, usize)>), usize>,
}

struct MddExtractState<'a> {
    static_doms: &'a [Option<Vec<Value>>],
    cur_constraints: Vec<CubeConstraint>,
    max_cubes: usize,
    truncated: bool,
    out: Vec<ExplicitCubeLeaf>,
}

impl<'a> MddBuilder<'a> {
    fn new(prog: &'a CompiledProgram, var_ids: &'a [u16]) -> Self {
        // Node 0 = FALSE (unused), Node 1 = TRUE leaf.
        Self {
            prog,
            var_ids,
            nodes: vec![
                MddNode { edges: Vec::new() },
                MddNode { edges: Vec::new() },
            ],
            unique: HashMap::new(),
        }
    }

    fn build(&mut self, level: usize, tuples: &[&[Value]]) -> usize {
        if tuples.is_empty() {
            return 0;
        }
        if level == self.var_ids.len() {
            return 1;
        }
        let vid = self.var_ids[level];
        let ty = &self.prog.vars[vid as usize].ty;
        type TupleBucket<'a> = BTreeMap<(u8, i64, String), (Value, Vec<&'a [Value]>)>;
        let mut by_val: TupleBucket<'_> = BTreeMap::new();
        for &t in tuples {
            let v = t[level];
            let k = value_sort_key(self.prog, ty, v);
            by_val.entry(k).or_insert_with(|| (v, Vec::new())).1.push(t);
        }
        let mut edges = Vec::with_capacity(by_val.len());
        for (_, (v, sub)) in by_val {
            let cid = self.build(level + 1, &sub);
            edges.push((v, cid));
        }
        let key = (level, edges.clone());
        if let Some(&existing) = self.unique.get(&key) {
            return existing;
        }
        let id = self.nodes.len();
        self.nodes.push(MddNode { edges });
        self.unique.insert(key, id);
        id
    }

    fn extract_cubes(
        &self,
        root: usize,
        static_doms: &[Option<Vec<Value>>],
        subset: &[(&[Value], &[usize], usize)],
        max_cubes: usize,
    ) -> (Vec<ExplicitCubeLeaf>, bool) {
        let mut st = MddExtractState {
            static_doms,
            cur_constraints: Vec::with_capacity(self.var_ids.len()),
            max_cubes,
            truncated: false,
            out: Vec::new(),
        };
        self.extract_cubes_rec(root, 0, subset, &mut st);
        (st.out, st.truncated)
    }

    fn extract_cubes_rec(
        &self,
        node_id: usize,
        level: usize,
        subset: &[(&[Value], &[usize], usize)],
        st: &mut MddExtractState<'_>,
    ) {
        if node_id == 0 || subset.is_empty() {
            return;
        }
        if level == self.var_ids.len() {
            if st.out.len() >= st.max_cubes {
                st.truncated = true;
                return;
            }
            let mut tuple_count = 1u128;
            for (i, c) in st.cur_constraints.iter().enumerate() {
                let vid = self.var_ids[i];
                let dom_sz = st.static_doms[i].as_ref().map(|d| d.len() as u128).or_else(|| {
                    self.prog.domain_size(&self.prog.vars[vid as usize].ty)
                });
                tuple_count = tuple_count.saturating_mul(c.tuple_cardinality(dom_sz));
            }
            let mut state_ids = Vec::new();
            let mut first_bfs_sid = usize::MAX;
            for &(_, sids, first_sid) in subset {
                state_ids.extend_from_slice(sids);
                if first_sid < first_bfs_sid {
                    first_bfs_sid = first_sid;
                }
            }
            st.out.push(ExplicitCubeLeaf {
                constraints: st.cur_constraints.clone(),
                tuple_count,
                state_ids,
                first_bfs_sid,
            });
            return;
        }

        let vid = self.var_ids[level];
        let ty = &self.prog.vars[vid as usize].ty;
        let edges = &self.nodes[node_id].edges;

        // Group values sharing the exact same child MDD node ID, preserving canonical order of
        // first appearance (matching symbolic ROBBD cofactor grouping).
        let mut group_order: Vec<usize> = Vec::new();
        let mut group_vals: HashMap<usize, Vec<Value>> = HashMap::new();
        let mut val_to_child: HashMap<Value, usize> = HashMap::new();
        for &(v, cid) in edges {
            val_to_child.insert(v, cid);
            if !group_vals.contains_key(&cid) {
                group_order.push(cid);
            }
            group_vals.entry(cid).or_default().push(v);
        }

        type SubsetGroup<'b> = Vec<(&'b [Value], &'b [usize], usize)>;
        let mut group_subsets: HashMap<usize, SubsetGroup<'_>> = HashMap::new();
        for &item in subset {
            if let Some(&cid) = val_to_child.get(&item.0[level]) {
                group_subsets.entry(cid).or_default().push(item);
            }
        }

        for cid in group_order {
            if st.out.len() >= st.max_cubes {
                st.truncated = true;
                return;
            }
            let vals = &group_vals[&cid];
            let constraint =
                build_cube_constraint(self.prog, ty, st.static_doms[level].as_deref(), vals);
            st.cur_constraints.push(constraint);
            let sub = group_subsets.get(&cid).map(|v| v.as_slice()).unwrap_or(&[]);
            self.extract_cubes_rec(cid, level + 1, sub, st);
            st.cur_constraints.pop();
        }
    }
}

struct ExplicitCubeLeaf {
    constraints: Vec<CubeConstraint>,
    tuple_count: u128,
    state_ids: Vec<usize>,
    first_bfs_sid: usize,
}

/// Compresses a map of `(projected_tuple -> (state_ids, first_bfs_sid))` into canonical pairwise-
/// disjoint prime-implicant cubes.
fn compress_explicit_tuples_to_cubes(
    prog: &CompiledProgram,
    var_ids: &[u16],
    tuple_map: &BTreeMap<Vec<Value>, (Vec<usize>, usize)>,
    max_cubes: usize,
) -> (Vec<ExplicitCubeLeaf>, bool) {
    if tuple_map.is_empty() {
        return (Vec::new(), false);
    }
    let static_doms: Vec<Option<Vec<Value>>> = var_ids
        .iter()
        .map(|&vid| var_static_domain(prog, vid))
        .collect();
    let tuple_slices: Vec<&[Value]> = tuple_map.keys().map(|v| v.as_slice()).collect();
    let mut mdd = MddBuilder::new(prog, var_ids);
    let root = mdd.build(0, &tuple_slices);

    let subset: Vec<(&[Value], &[usize], usize)> = tuple_map
        .iter()
        .map(|(k, (sids, first))| (k.as_slice(), sids.as_slice(), *first))
        .collect();
    mdd.extract_cubes(root, &static_doms, &subset, max_cubes)
}

// ---------------------------------------------------------------------------
// 1. Public Cube Export APIs (Explicit + Symbolic ROBBD)
// ---------------------------------------------------------------------------

/// Exports pairwise-disjoint prime-implicant cubes via explicit `StateGraph` exploration.
pub fn export_cubes_explicit(
    prog: &CompiledProgram,
    var_names: Option<&[String]>,
    at_node: Option<&str>,
    when_expr: Option<&IrExpr>,
    when_display: Option<String>,
    cfg: CubeExportConfig,
) -> Result<CubeExportReport, String> {
    let explicit_var_ids = resolve_optional_var_ids(prog, var_names)?;
    let node_id = resolve_node_id(prog, at_node)?;

    // Disable symmetry reduction so concrete per-variable projections remain exact.
    let opts = CheckOptions {
        max_states: cfg.max_states,
        use_symmetry: false,
        use_por: false,
    };
    let (graph, _) = StateGraph::explore_with_options_inner(prog, prog.initial_states(), opts);
    let when_uses_nav = when_expr.is_some_and(expr_uses_nav);
    let node_uses_nav = node_id
        .and_then(|nid| prog.nodes[nid as usize].requires_expr())
        .is_some_and(|e| expr_uses_nav(&e));
    let mut nav_cache = NavCache::new(graph.states.len(), prog.regions.len());

    let mut scoped_sids: Vec<usize> = Vec::new();
    for (sid, st) in graph.states.iter().enumerate() {
        let adj = if when_uses_nav || node_uses_nav {
            open_nav_adjacency(prog, st).ok()
        } else {
            None
        };
        if let Some(nid) = node_id
            && !state_matches_node(prog, st, nid, adj.as_deref())
        {
            continue;
        }
        if let Some(we) = when_expr
            && !eval_expr_on_cached(prog, st, sid, we, when_uses_nav, &mut nav_cache) {
                continue;
            }
        scoped_sids.push(sid);
    }

    let var_ids = match explicit_var_ids {
        Some(ids) => ids,
        None => {
            let mut varying = BitSet256::EMPTY;
            for vid in 0..prog.vars.len() {
                let mut first: Option<Value> = None;
                for &sid in &scoped_sids {
                    let v = graph.states[sid].vars[vid];
                    if let Some(f) = first {
                        if v != f {
                            varying.set(vid as u32);
                            break;
                        }
                    } else {
                        first = Some(v);
                    }
                }
            }
            default_projection_vars(prog, varying)
        }
    };
    let resolved_var_names: Vec<String> = var_ids
        .iter()
        .map(|&vid| prog.vars[vid as usize].name.clone())
        .collect();
    let cartesian_total = cartesian_size(prog, &var_ids);

    let mut tuple_map: BTreeMap<Vec<Value>, (Vec<usize>, usize)> = BTreeMap::new();
    for &sid in &scoped_sids {
        let st = &graph.states[sid];
        let tuple: Vec<Value> = var_ids.iter().map(|&vid| st.vars[vid as usize]).collect();
        let entry = tuple_map.entry(tuple).or_insert_with(|| (Vec::new(), sid));
        entry.0.push(sid);
    }

    let total_scoped_states = scoped_sids.len() as u128;
    let total_projected_tuples = tuple_map.len() as u128;

    let (leaves, cubes_truncated) =
        compress_explicit_tuples_to_cubes(prog, &var_ids, &tuple_map, cfg.max_cubes);

    let dtmc = if cfg.include_policy_mass && !leaves.is_empty() && !graph.states.is_empty() {
        let mdp = MdpModel::from_graph(prog, &graph);
        Some(mdp.induce_dtmc(cfg.policy))
    } else {
        None
    };

    let mut cubes = Vec::with_capacity(leaves.len());
    for leaf in leaves {
        let label = format_cube_label(&resolved_var_names, &leaf.constraints);
        let assignments: BTreeMap<String, String> = resolved_var_names
            .iter()
            .zip(leaf.constraints.iter())
            .map(|(n, c)| (n.clone(), c.format_value()))
            .collect();
        let policy_mass = match dtmc.as_ref() {
            Some(d) => {
                let mut targets = vec![false; graph.states.len()];
                for &sid in &leaf.state_ids {
                    targets[sid] = true;
                }
                let vals = d.reach_prob_max(&targets, cfg.epsilon, cfg.max_iters)?;
                Some(d.aggregate_init_avg(&vals))
            }
            None => None,
        };
        let (witness_trace, trace_replayed) = if cfg.include_witnesses {
            verify_witness(prog, &graph, leaf.first_bfs_sid)
        } else {
            (Vec::new(), true)
        };
        cubes.push(DisjointCube {
            label,
            constraints: leaf.constraints,
            assignments,
            tuple_count: leaf.tuple_count,
            state_count: leaf.state_ids.len() as u128,
            policy_mass,
            witness_trace,
            trace_replayed,
        });
    }

    let cube_count = cubes.len();
    let compression_ratio = if cube_count > 0 {
        total_projected_tuples as f64 / cube_count as f64
    } else {
        1.0
    };

    Ok(CubeExportReport {
        backend: "explicit".into(),
        vars: resolved_var_names,
        scope_node: at_node.map(str::to_string),
        scope_when: when_display,
        truncated: graph.truncated || cubes_truncated,
        total_scoped_states,
        total_projected_tuples,
        cartesian_total,
        cube_count,
        compression_ratio,
        cubes,
    })
}

/// Exports pairwise-disjoint prime-implicant cubes via symbolic ROBBD existential projection
/// and multi-valued cofactor partitioning.
#[allow(clippy::too_many_arguments)]
pub fn export_cubes_symbolic(
    prog: &CompiledProgram,
    var_names: Option<&[String]>,
    at_node: Option<&str>,
    when_expr: Option<&IrExpr>,
    when_display: Option<String>,
    sym_cfg: SymbolicConfig,
    max_cubes: usize,
    include_witnesses: bool,
) -> Result<CubeExportReport, String> {
    let explicit_var_ids = resolve_optional_var_ids(prog, var_names)?;
    let node_id = resolve_node_id(prog, at_node)?;
    export_cubes_symbolic_inner(
        prog,
        explicit_var_ids.as_deref(),
        node_id,
        at_node,
        when_expr,
        when_display,
        sym_cfg,
        max_cubes,
        include_witnesses,
    )
    .map_err(|e: SymbolicError| e.to_string())
}

/// Formats a `CubeExportReport` into a deterministic human-readable text listing.
pub fn format_cubes_text(report: &CubeExportReport) -> String {
    let mut out = String::new();
    let _ = writeln!(
        out,
        "# JaquayScript Disjoint Cube Export (backend={}, vars=[{}])",
        report.backend,
        report.vars.join(", ")
    );
    if let Some(n) = &report.scope_node {
        let _ = writeln!(out, "# scope_node={n}");
    }
    if let Some(w) = &report.scope_when {
        let _ = writeln!(out, "# scope_when={w}");
    }
    let _ = writeln!(
        out,
        "# scoped_states={}, projected_tuples={}, cubes={}, compression={:.2}x, truncated={}",
        report.total_scoped_states,
        report.total_projected_tuples,
        report.cube_count,
        report.compression_ratio,
        report.truncated
    );
    for cube in &report.cubes {
        if let Some(pm) = cube.policy_mass {
            let _ = writeln!(
                out,
                "{}  [tuples={}, states={}, policy={:.2}%]",
                cube.label,
                cube.tuple_count,
                cube.state_count,
                pm.mid() * 100.0
            );
        } else {
            let _ = writeln!(
                out,
                "{}  [tuples={}, states={}]",
                cube.label, cube.tuple_count, cube.state_count
            );
        }
    }
    out
}

// ---------------------------------------------------------------------------
// 2. Public Reaction-Quotient NDJSON Export APIs (Explicit + Symbolic + SMC)
// ---------------------------------------------------------------------------

struct SplitMix64(u64);

impl SplitMix64 {
    fn next_u64(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9E37_79B9_7F4A_7C15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
        z ^ (z >> 31)
    }

    fn next_f64(&mut self) -> f64 {
        ((self.next_u64() >> 11) as f64) * (1.0 / ((1u64 << 53) as f64))
    }
}

fn run_smc_class_estimates(
    prog: &CompiledProgram,
    sig_to_class: &HashMap<ReactionSignature, usize>,
    num_classes: usize,
    node_guards: &[Vec<IrExpr>],
    pure_tables: &[bool],
    cfg: QuotientExportConfig,
) -> Result<Vec<SmcClassMass>, String> {
    let mut seqs: Vec<ConfidenceSequence> = (0..num_classes)
        .map(|_| ConfidenceSequence::new(cfg.smc_alpha))
        .collect::<Result<Vec<_>, _>>()?;
    let mut hits = vec![0usize; num_classes];
    let mut rng = SplitMix64(cfg.smc_seed);
    let init_states = prog.initial_states();
    if init_states.is_empty() {
        return Ok(vec![
            SmcClassMass {
                lo: 0.0,
                hi: 0.0,
                hits: 0,
                samples: 0,
                alpha: cfg.smc_alpha,
            };
            num_classes
        ]);
    }

    let need_nav = node_guards
        .iter()
        .any(|gs| gs.iter().any(expr_uses_nav))
        || prog
            .nodes
            .iter()
            .filter_map(|n| n.requires_expr())
            .any(|e| expr_uses_nav(&e));

    for _ in 0..cfg.smc_samples {
        let root_idx = ((rng.next_u64() as usize) % init_states.len()).min(init_states.len() - 1);
        let mut cur = init_states[root_idx].clone();
        let mut prev_region: Option<u16> = None;
        let mut visited_classes = vec![false; num_classes];
        let mut terminated = false;

        for _step in 0..=cfg.smc_max_steps {
            let adj = if need_nav {
                open_nav_adjacency(prog, &cur).ok()
            } else {
                None
            };
            let sig =
                compute_state_reaction_signature(prog, &cur, node_guards, pure_tables, adj.as_deref());
            if let Some(&cid) = sig_to_class.get(&sig) {
                visited_classes[cid] = true;
            }

            let enabled = step_all_enabled(prog, &cur);
            let valid_steps: Vec<_> = enabled
                .into_iter()
                .filter(|s| s.violation.is_none())
                .collect();
            if valid_steps.is_empty() {
                terminated = true;
                break;
            }

            // Group enabled steps by PlayerActionKey (exact DTMC policy parity with stats.rs).
            let mut groups: BTreeMap<crate::PlayerActionKey, Vec<(WorldState, f64)>> =
                BTreeMap::new();
            for s in valid_steps {
                let (key, w) = edge_player_key_and_weight(prog, &s.label);
                groups.entry(key).or_default().push((s.next_state, w));
            }
            let keys: Vec<crate::PlayerActionKey> = groups.keys().cloned().collect();
            let filtered_keys: Vec<&crate::PlayerActionKey> = match cfg.policy {
                PolicyKind::Uniform => keys.iter().collect(),
                PolicyKind::UniformNoBacktrack => {
                    let non_back: Vec<&crate::PlayerActionKey> = keys
                        .iter()
                        .filter(|k| {
                            !matches!(k, crate::PlayerActionKey::Move { to } if Some(*to) == prev_region)
                        })
                        .collect();
                    if non_back.is_empty() {
                        keys.iter().collect()
                    } else {
                        non_back
                    }
                }
            };
            let act_idx = ((rng.next_u64() as usize) % filtered_keys.len())
                .min(filtered_keys.len() - 1);
            let chosen_key = filtered_keys[act_idx];
            let outcomes = &groups[chosen_key];
            let total_w: f64 = outcomes.iter().map(|(_, w)| *w).sum();
            let mut r = rng.next_f64() * total_w.max(1e-15);
            let mut next_st = outcomes.last().unwrap().0.clone();
            for (st, w) in outcomes {
                r -= *w;
                if r <= 0.0 {
                    next_st = st.clone();
                    break;
                }
            }
            prev_region = current_region(prog, &cur);
            cur = next_st;
        }

        let horizon_trunc = !terminated;
        for cid in 0..num_classes {
            if visited_classes[cid] {
                hits[cid] += 1;
                seqs[cid].update_bounds_obs(1.0, 1.0, false);
            } else if horizon_trunc {
                // Conservative horizon truncation: could still hit class later -> [0, 1].
                seqs[cid].update_bounds_obs(0.0, 1.0, true);
            } else {
                seqs[cid].update_bounds_obs(0.0, 0.0, false);
            }
        }
    }

    let mut out = Vec::with_capacity(num_classes);
    for cid in 0..num_classes {
        let iv = seqs[cid].interval();
        out.push(SmcClassMass {
            lo: iv.lo,
            hi: iv.hi,
            hits: hits[cid],
            samples: cfg.smc_samples,
            alpha: cfg.smc_alpha,
        });
    }
    Ok(out)
}

/// Exports dialogue/match-guard reaction equivalence classes via explicit `StateGraph` exploration.
pub fn export_quotient_explicit(
    prog: &CompiledProgram,
    var_names: Option<&[String]>,
    cfg: QuotientExportConfig,
) -> Result<QuotientExportReport, String> {
    let explicit_var_ids = resolve_optional_var_ids(prog, var_names)?;

    let opts = CheckOptions {
        max_states: cfg.max_states,
        use_symmetry: false,
        use_por: false,
    };
    let (graph, _) = StateGraph::explore_with_options_inner(prog, prog.initial_states(), opts);

    let node_guards: Vec<Vec<IrExpr>> = prog
        .nodes
        .iter()
        .map(collect_node_guard_exprs)
        .collect();
    let pure_tables: Vec<bool> = prog
        .reaction_tables
        .iter()
        .map(table_is_state_pure)
        .collect();
    let need_nav = node_guards
        .iter()
        .any(|gs| gs.iter().any(expr_uses_nav))
        || prog
            .nodes
            .iter()
            .filter_map(|n| n.requires_expr())
            .any(|e| expr_uses_nav(&e));

    let var_ids = match explicit_var_ids {
        Some(ids) => ids,
        None => {
            let mut varying = BitSet256::EMPTY;
            for vid in 0..prog.vars.len() {
                if Some(vid as u16) == prog.loc_var_id {
                    continue;
                }
                let mut first: Option<Value> = None;
                for st in &graph.states {
                    let v = st.vars[vid];
                    if let Some(f) = first {
                        if v != f {
                            varying.set(vid as u32);
                            break;
                        }
                    } else {
                        first = Some(v);
                    }
                }
            }
            let mut chosen = default_projection_vars(prog, varying);
            // Exclude loc var from per-class cube since `region` is already a top-level column
            // (unless `loc` is the only state variable).
            if chosen.len() > 1
                && let Some(loc) = prog.loc_var_id
            {
                chosen.retain(|&v| v != loc);
            }
            chosen
        }
    };
    let resolved_var_names: Vec<String> = var_ids
        .iter()
        .map(|&vid| prog.vars[vid as usize].name.clone())
        .collect();

    // Partition all explored states by exact ReactionSignature.
    let mut class_map: BTreeMap<ReactionSignature, Vec<usize>> = BTreeMap::new();
    for (sid, st) in graph.states.iter().enumerate() {
        let adj = if need_nav {
            open_nav_adjacency(prog, st).ok()
        } else {
            None
        };
        let sig =
            compute_state_reaction_signature(prog, st, &node_guards, &pure_tables, adj.as_deref());
        class_map.entry(sig).or_default().push(sid);
    }

    let classes_truncated = class_map.len() > cfg.max_classes;
    let truncated = graph.truncated || classes_truncated;
    let entries: Vec<(ReactionSignature, Vec<usize>)> =
        class_map.into_iter().take(cfg.max_classes).collect();

    let mdp = if !graph.states.is_empty() {
        Some(MdpModel::from_graph(prog, &graph))
    } else {
        None
    };
    let dtmc = mdp.as_ref().map(|m| m.induce_dtmc(cfg.policy));

    let smc_estimates = if graph.truncated && cfg.smc_on_bounded && !entries.is_empty() {
        let sig_to_idx: HashMap<ReactionSignature, usize> = entries
            .iter()
            .enumerate()
            .map(|(i, (sig, _))| (sig.clone(), i))
            .collect();
        Some(run_smc_class_estimates(
            prog,
            &sig_to_idx,
            entries.len(),
            &node_guards,
            &pure_tables,
            cfg,
        )?)
    } else {
        None
    };

    let mut classes = Vec::with_capacity(entries.len());
    for (class_id, (sig, sids)) in entries.into_iter().enumerate() {
        let mut tuple_map: BTreeMap<Vec<Value>, (Vec<usize>, usize)> = BTreeMap::new();
        for &sid in &sids {
            let st = &graph.states[sid];
            let tuple: Vec<Value> = var_ids.iter().map(|&vid| st.vars[vid as usize]).collect();
            let e = tuple_map.entry(tuple).or_insert_with(|| (Vec::new(), sid));
            e.0.push(sid);
        }
        let (leaves, _) = compress_explicit_tuples_to_cubes(
            prog,
            &var_ids,
            &tuple_map,
            cfg.max_cubes_per_class,
        );
        let cube_labels: Vec<String> = leaves
            .iter()
            .map(|l| format_cube_label(&resolved_var_names, &l.constraints))
            .collect();
        let cube_summary = if cube_labels.is_empty() {
            "()".into()
        } else {
            cube_labels.join(" | ")
        };
        let cube_maps: Vec<BTreeMap<String, String>> = leaves
            .iter()
            .map(|l| {
                resolved_var_names
                    .iter()
                    .zip(l.constraints.iter())
                    .map(|(n, c)| (n.clone(), c.format_value()))
                    .collect()
            })
            .collect();

        // Unused active vars: state vars varying (>= 2 distinct values) inside this class while
        // absent from the sound static observed-var mask.
        let obs_mask = class_observed_var_mask(prog, &sig.matching_nodes);
        let mut unused_active_vars = Vec::new();
        for vid in 0..prog.vars.len() {
            if obs_mask.contains(vid as u32) {
                continue;
            }
            let mut first: Option<Value> = None;
            let mut varies = false;
            for &sid in &sids {
                let v = graph.states[sid].vars[vid];
                if let Some(f) = first {
                    if v != f {
                        varies = true;
                        break;
                    }
                } else {
                    first = Some(v);
                }
            }
            if varies {
                unused_active_vars.push(prog.vars[vid].name.clone());
            }
        }

        let (policy_mass, mdp_max_mass) = match (dtmc.as_ref(), mdp.as_ref()) {
            (Some(d), Some(m)) => {
                let mut targets = vec![false; graph.states.len()];
                for &sid in &sids {
                    targets[sid] = true;
                }
                let p_vals = d.reach_prob_max(&targets, cfg.epsilon, cfg.max_iters)?;
                let m_vals = m.reach_prob_max(&targets, cfg.epsilon, cfg.max_iters)?;
                (
                    Some(d.aggregate_init_avg(&p_vals)),
                    Some(m.aggregate_init_max(&m_vals)),
                )
            }
            _ => (None, None),
        };

        let first_sid = sids[0];
        let (witness_trace, trace_replayed) = verify_witness(prog, &graph, first_sid);

        let matching_nodes: Vec<String> = sig
            .matching_nodes
            .iter()
            .map(|&nid| prog.nodes[nid as usize].title.clone())
            .collect();

        classes.push(ReactionQuotientClass {
            class_id,
            backend: "explicit".into(),
            truncated,
            region: sig.region.map(|r| prog.regions[r as usize].clone()),
            cube: cube_summary,
            cubes: cube_maps,
            state_count: sids.len() as u128,
            policy_mass,
            mdp_max_mass,
            smc_policy_mass: smc_estimates.as_ref().map(|v| v[class_id].clone()),
            matching_nodes,
            wildcard_hit: sig.wildcard_hit,
            unused_active_vars,
            witness_trace,
            trace_replayed,
        });
    }

    let topology = if cfg.include_topology {
        crate::topology::lint_navmap_topology_on_graph(prog, &graph, None).ok()
    } else {
        None
    };

    let class_count = classes.len();
    Ok(QuotientExportReport {
        backend: "explicit".into(),
        vars: resolved_var_names,
        truncated,
        states_explored: graph.states.len() as u128,
        class_count,
        classes,
        topology,
    })
}

/// Exports dialogue/match-guard reaction equivalence classes via symbolic ROBBD partitioning.
pub fn export_quotient_symbolic(
    prog: &CompiledProgram,
    var_names: Option<&[String]>,
    sym_cfg: SymbolicConfig,
    max_classes: usize,
    max_cubes_per_class: usize,
) -> Result<QuotientExportReport, String> {
    let explicit_var_ids = resolve_optional_var_ids(prog, var_names)?;
    export_quotient_symbolic_inner(
        prog,
        explicit_var_ids.as_deref(),
        sym_cfg,
        max_classes,
        max_cubes_per_class,
    )
    .map_err(|e: SymbolicError| e.to_string())
}

/// Formats a `QuotientExportReport` as strictly uniform NDJSON (one JSON object per line, zero
/// non-JSON headers) compatible with DuckDB `read_ndjson_auto`, `jq`, and Python.
pub fn format_quotient_ndjson(report: &QuotientExportReport) -> Result<String, String> {
    let mut out = String::new();
    for cls in &report.classes {
        let line = serde_json::to_string(cls)
            .map_err(|e| format!("failed to serialize NDJSON class {}: {e}", cls.class_id))?;
        out.push_str(&line);
        out.push('\n');
    }
    Ok(out)
}
