//! IR action statements, dialogue bytecode instructions, preconditions, and inline checks.

use crate::ir_values::*;
use crate::bitset::BitSet256;
use jaquay_lang::{AssignOp, BinaryOp};
use serde::{Deserialize, Serialize};

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub enum IrActionStmt {
    Assign {
        var_id: u16,
        op: AssignOp,
        expr: IrExpr,
    },
    AssignIndex {
        var_id: u16,
        key: IrExpr,
        op: AssignOp,
        expr: IrExpr,
    },
    If {
        cond: IrExpr,
        then_body: Vec<IrActionStmt>,
        else_body: Vec<IrActionStmt>,
    },
    /// Binds a new local (index = current locals length) to every witness of `cond`.
    Choose {
        var: String,
        enum_id: u16,
        #[serde(default, skip_serializing_if = "is_false")]
        is_region: bool,
        cond: Option<IrExpr>,
        body: Vec<IrActionStmt>,
        else_body: Option<Vec<IrActionStmt>>,
    },
    /// Sampling without replacement from `pool_var_id` (`set<E>`): enumerates every element `v`
    /// currently in `pool_var_id` satisfying `cond`, atomically removes `v` via `bitset_remove`
    /// before executing `body`, and executes `else_body` (or raises `ChooseNoWitness`) if none match.
    Sample {
        var: String,
        pool_var_id: u16,
        enum_id: u16,
        cond: Option<IrExpr>,
        body: Vec<IrActionStmt>,
        else_body: Option<Vec<IrActionStmt>>,
    },
    Nondet {
        branches: Vec<(String, Vec<IrActionStmt>)>,
    },
    MatchOutcome {
        arms: Vec<(String, Vec<IrActionStmt>)>,
    },
    Emit {
        name: String,
        #[serde(default, skip_serializing_if = "Vec::is_empty")]
        args: Vec<IrEmitArg>,
    },
    Assert(IrExpr),
    Assume(IrExpr),
    /// Side-channel coverage marker recorded when arm `arm_idx` of `reaction_tables[table_id]` fires.
    RecordMatchArm { table_id: u16, arm_idx: u16 },
    /// Fail-closed fallthrough reached when a reaction `match` without default encounters an uncovered tuple.
    UncoveredMatch { table_id: u16 },
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct IrRequiresClause {
    pub expr: IrExpr,
    #[serde(default)]
    pub line: usize,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub hint: Option<String>,
}

/// Conjoins a slice of `requires` clauses into a single `IrExpr` (`None` if empty).
pub fn requires_conjunction(clauses: &[IrRequiresClause]) -> Option<IrExpr> {
    let mut iter = clauses.iter().map(|c| c.expr.clone());
    let first = iter.next()?;
    Some(iter.fold(first, |acc, next| {
        IrExpr::Binary(BinaryOp::And, Box::new(acc), Box::new(next))
    }))
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct FailedClause {
    /// 0-based index into `action.requires` or `node.requires`.
    pub clause_index: usize,
    /// 1-based source line of the `requires` clause (`0` if synthetic).
    pub line: usize,
    /// Human-readable rendered expression.
    pub expr: String,
    /// Optional author-written diegetic hint from `else "..."`.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub hint: Option<String>,
}

impl std::fmt::Display for FailedClause {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match &self.hint {
            Some(hint) => write!(f, "{} — {}", self.expr, hint),
            None => write!(f, "{}", self.expr),
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub enum BlockReason {
    /// Action ID is out of bounds for `prog.actions`.
    UnknownAction { action_id: u16 },
    /// Dialogue node ID is out of bounds for `prog.nodes`.
    UnknownDialogue { node_id: u16 },
    /// Player is currently inside a dialogue; world actions and new dialogues are blocked.
    InDialogue {
        active_node_id: u16,
        active_node_title: String,
    },
    /// Dialogue node has no bound `location:` header (callable only via `<<jump>>`/`<<detour>>`).
    NotLocationBound { node_title: String },
    /// Dialogue node requires being at `required_region`.
    WrongLocation {
        required_region: u16,
        required_region_name: String,
        current_region: Option<u16>,
    },
    /// Action received the wrong number of arguments.
    WrongArity { expected: usize, got: usize },
    /// Action parameter argument is outside its declared finite domain.
    InvalidArg {
        param_index: usize,
        param_name: String,
    },
    /// One or more `requires` clauses evaluated to `false` (all failing clauses reported).
    FailedRequires { clauses: Vec<FailedClause> },
    /// Evaluating a `requires` clause triggered a runtime violation (e.g. out-of-bounds index).
    EvalError {
        clause_index: usize,
        line: usize,
        detail: String,
    },
}

impl std::fmt::Display for BlockReason {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            BlockReason::UnknownAction { action_id } => write!(f, "unknown action id {action_id}"),
            BlockReason::UnknownDialogue { node_id } => {
                write!(f, "unknown dialogue node id {node_id}")
            }
            BlockReason::InDialogue {
                active_node_title, ..
            } => write!(f, "player is in dialogue '{active_node_title}'"),
            BlockReason::NotLocationBound { node_title } => write!(
                f,
                "{node_title} has no location (reachable only via <<jump>>/<<detour>>)"
            ),
            BlockReason::WrongLocation {
                required_region_name,
                ..
            } => write!(f, "requires being in {required_region_name}"),
            BlockReason::WrongArity { expected, got } => {
                write!(f, "expected {expected} argument(s), got {got}")
            }
            BlockReason::InvalidArg { param_name, .. } => {
                write!(f, "argument for parameter '{param_name}' is outside its domain")
            }
            BlockReason::FailedRequires { clauses } => {
                write!(f, "requires: ")?;
                for (idx, c) in clauses.iter().enumerate() {
                    if idx > 0 {
                        write!(f, "; ")?;
                    }
                    write!(f, "{c}")?;
                }
                Ok(())
            }
            BlockReason::EvalError { line, detail, .. } => {
                if *line > 0 {
                    write!(f, "precondition error at line {line}: {detail}")
                } else {
                    write!(f, "precondition error: {detail}")
                }
            }
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct IrAction {
    pub id: u16,
    pub name: String,
    pub is_host: bool,
    #[serde(default)]
    pub params: Vec<IrParam>,
    pub outcome_enum: Option<u16>,
    #[serde(default)]
    pub requires: Vec<IrRequiresClause>,
    pub ensures: Option<IrExpr>,
    pub modifies_mask: BitSet256,
    /// Optional positive chance weights for `nondet` / `match outcome` branches (`(branch, weight)`).
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub branch_weights: Vec<(String, u64)>,
    pub body: Vec<IrActionStmt>,
}

impl IrAction {
    /// Returns the conjunction of all `requires` clauses (`None` if unconstrained).
    pub fn requires_expr(&self) -> Option<IrExpr> {
        requires_conjunction(&self.requires)
    }

    /// Returns the declared positive chance weight for `branch` (default `1`).
    pub fn branch_weight(&self, branch: &str) -> u64 {
        self.branch_weights
            .iter()
            .rev()
            .find(|(b, _)| b == branch)
            .map(|(_, w)| *w)
            .unwrap_or(1)
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct IrCheckModifier {
    pub delta_num: i64,
    pub delta_den: u64,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub label: Option<String>,
    pub cond: IrExpr,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct IrCheckProbRule {
    pub cond: IrExpr,
    pub num: u64,
    pub den: u64,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub enum IrReopenTrigger {
    /// Boolean trigger: reopens if it was `false` at fail-time and is now `true`.
    Bool(IrExpr),
    /// Bounded integer trigger: reopens if current value strictly exceeds the fail-time snapshot.
    Int(IrExpr),
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub enum IrInlineCheckKind {
    /// Passive interjection check (never locks; explores Pass and Fail freely).
    Passive,
    /// One-shot Red Check (permanently locked after first attempt).
    Red,
    /// Retryable White Check (locks on Fail at `eval(watermark)` + optional `reopen_triggers`;
    /// automatically reopens when `eval(watermark)` strictly exceeds the locked watermark or any
    /// trigger activates; locks on Pass).
    White {
        watermark: IrExpr,
        #[serde(default, skip_serializing_if = "Vec::is_empty")]
        reopen_triggers: Vec<IrReopenTrigger>,
    },
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct IrInlineCheck {
    pub id: u16,
    pub name: String,
    pub node_id: u16,
    pub kind: IrInlineCheckKind,
    /// Optional rational pass probability `(num, den)` (`0 <= num <= den`, `den > 0`); default `1/2`.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub pass_prob: Option<(u64, u64)>,
    /// Optional ordered conditional base probability overrides (`<<prob_when cond => p/q>>`).
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub prob_rules: Vec<IrCheckProbRule>,
    /// Optional additive signed rational probability modifiers (`<<mod +p/q ["label"] when cond>>`).
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub modifiers: Vec<IrCheckModifier>,
}

impl IrInlineCheck {
    /// Returns the static base pass probability as `f64` (default exact `0.5`).
    pub fn pass_probability(&self) -> f64 {
        match self.pass_prob {
            Some((num, den)) if den > 0 => (num as f64) / (den as f64),
            _ => 0.5,
        }
    }

    /// True iff this check uses state-dependent `prob_when` rules or `mod` adjustments.
    pub fn has_dynamic_prob(&self) -> bool {
        !self.prob_rules.is_empty() || !self.modifiers.is_empty()
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash, PartialOrd, Ord, Serialize, Deserialize)]
pub enum CheckLockState {
    /// Never attempted yet (or passive check).
    Open,
    /// Already passed.
    Passed,
    /// One-shot Red Check failed (permanently locked).
    LockedPermanent,
    /// White Check (no extra `reopen_on` triggers) failed at watermark `wm`; reopens when `eval(watermark) > wm`.
    LockedAtWatermark(i64),
    /// White Check with extra `reopen_on` triggers failed at `(watermark, bool_mask, int_snaps)`.
    LockedWithTriggers {
        watermark: i64,
        bool_mask: u64,
        #[serde(default, skip_serializing_if = "Vec::is_empty")]
        int_snaps: Vec<i64>,
    },
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct IrChoiceOption {
    pub label: String,
    pub cond: Option<IrExpr>,
    pub once_bit: Option<u32>,
    /// Optional inline White/Red check guarding this choice's enabledness.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub check_id: Option<u16>,
    pub target_pc: u16,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub enum DialogueInstr {
    Line {
        speaker: Option<String>,
        text: String,
        interpolations: Vec<IrExpr>,
        tags: Vec<String>,
        line_id: Option<String>,
    },
    Set {
        var_id: u16,
        op: AssignOp,
        expr: IrExpr,
    },
    SetIndex {
        var_id: u16,
        key: IrExpr,
        op: AssignOp,
        expr: IrExpr,
    },
    JumpIfFalse {
        cond: IrExpr,
        target_pc: u16,
    },
    Goto(u16),
    JumpNode(u16),
    DetourNode {
        target_node: u16,
        return_pc: u16,
    },
    Return,
    Stop,
    DoAction(u16),
    DoActionWith {
        action_id: u16,
        args: Vec<IrExpr>,
    },
    Emit {
        name: String,
        #[serde(default, skip_serializing_if = "Vec::is_empty")]
        args: Vec<IrEmitArg>,
    },
    Assert(IrExpr),
    Assume(IrExpr),
    Choice {
        options: Vec<IrChoiceOption>,
    },
    /// Internal/over-approximation atomic nondeterministic jump inside a dialogue step.
    /// Each entry is `(tag, target_pc)`; evaluated atomically without introducing a pause point.
    NondetBranch {
        targets: Vec<(String, u16)>,
    },
    /// Inline host skill check (`<<check Name [passive | red | white on expr]>>`) that forks
    /// atomically into `Pass` (`pass_pc`) and `Fail` (`fail_pc`), updating `check_locks[check_id]`.
    InlineCheck {
        check_id: u16,
        pass_pc: u16,
        fail_pc: u16,
    },
    /// Side-channel coverage marker recorded when arm `arm_idx` of `reaction_tables[table_id]` fires.
    RecordMatchArm { table_id: u16, arm_idx: u16 },
    /// Fail-closed fallthrough reached when a Yarn `<<match>>` without `<<default>>` encounters an uncovered tuple.
    UncoveredMatch { table_id: u16 },
    /// Side-channel coverage marker recorded when companion interjection `interjection_id` fires
    /// (zero state bits; never modifies `WorldState`).
    RecordInterjection { interjection_id: u16 },
    /// Bounded-once guard (`<<interject ... once>>`): if `once_choices[once_bit]` is already set,
    /// jump to `skip_pc`; otherwise set `once_choices[once_bit]` and fall through.
    GuardOnce { once_bit: u32, skip_pc: u16 },
    /// Side-channel coverage marker recorded when zero-state-cost `<<passive>>` or `<<antipassive>>`
    /// `passive_id` fires (0 state bits; never modifies `WorldState`).
    RecordPassiveCheck { passive_id: u16 },
}

pub(crate) fn default_true() -> bool {
    true
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct IrDialogueNode {
    pub id: u16,
    pub title: String,
    /// Read-only ambient dialogue node: zero state-space cost in BFS/ROBBD (`tracks_visited == false`,
    /// `counts_visits == false`, no state mutations/once/White/Red checks), still verified for syntax,
    /// types, runtime violations, `jaquay strings`, and dead `<<match>>` arms against reachable states.
    #[serde(default)]
    pub ambient: bool,
    pub location: Option<u16>,
    #[serde(default)]
    pub requires: Vec<IrRequiresClause>,
    pub ensures: Option<IrExpr>,
    pub modifies_mask: BitSet256,
    pub instrs: Vec<DialogueInstr>,
    /// Termination measure checked on every `<<jump>>`/`<<detour>>` loop edge into this node.
    #[serde(default)]
    pub decreases: Option<IrExpr>,
    /// True iff some expression observes `visit_count(this node)`; only such nodes are counted
    /// (unobserved counters are kept at 0 to avoid needless state-space blowup).
    #[serde(default)]
    pub counts_visits: bool,
    /// True iff some expression or property observes `visited(this node)`; unobserved nodes keep
    /// their bit 0 in `WorldState.visited_nodes` (exact Cone-of-Influence bisimulation pruning).
    #[serde(default = "default_true")]
    pub tracks_visited: bool,
    /// Id of the cyclic SCC of the static `<<jump>>`/`<<detour>>` graph containing this node
    /// (`None` if the node is on no dialogue loop). Loop edges stay within one group.
    #[serde(default)]
    pub loop_group: Option<u16>,
    /// Sorted deduplicated IDs of `tag` predicates directly (or transitively via another tag)
    /// referenced in this dialogue node's `requires`, `ensures`, `decreases`, or body.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub direct_tag_refs: Vec<u16>,
}

impl IrDialogueNode {
    /// Returns the conjunction of all `requires` clauses (`None` if unconstrained).
    pub fn requires_expr(&self) -> Option<IrExpr> {
        requires_conjunction(&self.requires)
    }
}

