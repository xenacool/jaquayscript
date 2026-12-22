//! IR temporal properties, world metadata, compiled program container, and runtime state.

use crate::ir_stmts::default_true;
use crate::ir_values::*;
use crate::ir_stmts::*;
use crate::bitset::BitSet256;
use jaquay_lang::{FailsafeKillBudget, FailsafeStrikeMode, FairnessClause, ProbBoundOp};
use serde::{Deserialize, Serialize};
use std::ops::{Deref, Index, IndexMut};
use std::sync::Arc;

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub enum IrCtlFormula {
    Atom(IrExpr),
    Not(Box<IrCtlFormula>),
    And(Box<IrCtlFormula>, Box<IrCtlFormula>),
    Or(Box<IrCtlFormula>, Box<IrCtlFormula>),
    Implies(Box<IrCtlFormula>, Box<IrCtlFormula>),
    EX(Box<IrCtlFormula>),
    AX(Box<IrCtlFormula>),
    EF(Box<IrCtlFormula>),
    AF(Box<IrCtlFormula>),
    EG(Box<IrCtlFormula>),
    AG(Box<IrCtlFormula>),
    EU(Box<IrCtlFormula>, Box<IrCtlFormula>),
    AU(Box<IrCtlFormula>, Box<IrCtlFormula>),
    EW(Box<IrCtlFormula>, Box<IrCtlFormula>),
    AW(Box<IrCtlFormula>, Box<IrCtlFormula>),
    ER(Box<IrCtlFormula>, Box<IrCtlFormula>),
    AR(Box<IrCtlFormula>, Box<IrCtlFormula>),
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub enum IrLtlFormula {
    Atom(IrExpr),
    Not(Box<IrLtlFormula>),
    And(Box<IrLtlFormula>, Box<IrLtlFormula>),
    Or(Box<IrLtlFormula>, Box<IrLtlFormula>),
    Implies(Box<IrLtlFormula>, Box<IrLtlFormula>),
    Iff(Box<IrLtlFormula>, Box<IrLtlFormula>),
    Next(Box<IrLtlFormula>),
    Always(Box<IrLtlFormula>),
    Eventually(Box<IrLtlFormula>),
    Until(Box<IrLtlFormula>, Box<IrLtlFormula>),
    WeakUntil(Box<IrLtlFormula>, Box<IrLtlFormula>),
    Release(Box<IrLtlFormula>, Box<IrLtlFormula>),
    LeadsTo(Box<IrLtlFormula>, Box<IrLtlFormula>),
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub enum IrLtlProp {
    Always(IrExpr),
    Eventually(IrExpr),
    LeadsTo(IrExpr, IrExpr),
    Until(IrExpr, IrExpr),
    WeakUntil(IrExpr, IrExpr),
    Formula(IrLtlFormula),
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub enum IrProperty {
    Invariant {
        name: String,
        expr: IrExpr,
    },
    TransitionInvariant {
        name: String,
        expr: IrExpr,
    },
    DeadlockFree {
        name: String,
        unless: Option<IrExpr>,
    },
    Reachable {
        name: String,
        expr: IrExpr,
    },
    NoSoftlock {
        name: String,
        formula: IrCtlFormula,
    },
    Ctl {
        name: String,
        formula: IrCtlFormula,
    },
    Temporal {
        name: String,
        fairness: Vec<FairnessClause>,
        prop: IrLtlProp,
    },
    MeaningfulChoice {
        name: String,
        branch_a: IrExpr,
        branch_b: IrExpr,
        convergence: IrExpr,
        observables: Vec<(IrExpr, IrType)>,
        strict: bool,
    },
    ReactionCoverage {
        name: String,
        convergence: IrExpr,
        observables: Vec<(IrExpr, IrType)>,
        min_distinct: usize,
    },
    ProbMin {
        name: String,
        target: IrExpr,
        op: ProbBoundOp,
        num: u64,
        den: u64,
    },
    ProbMax {
        name: String,
        target: IrExpr,
        op: ProbBoundOp,
        num: u64,
        den: u64,
    },
    ChoiceImpact {
        name: String,
        branch_a: IrExpr,
        branch_b: IrExpr,
        convergence: IrExpr,
        observables: Vec<(IrExpr, IrType)>,
        min_tv_num: u64,
        min_tv_den: u64,
    },
    FailsafeCompletable {
        name: String,
        goal: IrExpr,
        #[serde(default, skip_serializing_if = "Option::is_none")]
        unless: Option<IrExpr>,
        /// Target actor IDs subject to adversarial incapacitation.
        actors: Vec<u16>,
        /// Target `ActorStatus` variant IDs (`Dead`, `Hostile`, `Captured`).
        adversary_statuses: Vec<u16>,
        #[serde(default)]
        strike: FailsafeStrikeMode,
        #[serde(default)]
        max_kills: FailsafeKillBudget,
    },
    MissableAfter {
        name: String,
        after: IrExpr,
        #[serde(default, skip_serializing_if = "Option::is_none")]
        target_node: Option<u16>,
        /// Target reachability predicate `T` (e.g., node enterability or state predicate).
        target: IrExpr,
        /// Satisfaction predicate indicating `T` has already been achieved/visited (avoids false
        /// lockout alarms after completing a one-shot side quest).
        already_satisfied: IrExpr,
        #[serde(default, skip_serializing_if = "Option::is_none")]
        unless: Option<IrExpr>,
        #[serde(default)]
        strict_closure: bool,
    },
    /// Rest/exhaustion anti-starvation safety property:
    /// `AG ((!unless && !deadline_passed && !exhausted) => E[ (!exhausted && !deadline_passed) U (recover || unless) ])`
    RestSafe {
        name: String,
        clock_id: u16,
        #[serde(default, skip_serializing_if = "Option::is_none")]
        unless: Option<IrExpr>,
        recover: IrExpr,
        formula: IrCtlFormula,
    },
    /// Hard-deadline feasibility property (`EF (target && !deadline_passed(Clock))`).
    DeadlineFeasible {
        name: String,
        clock_id: u16,
        target: IrExpr,
        before_deadline_target: IrExpr,
    },
    /// Single-run co-reachability property (`EF(A && EF(B)) || EF(B && EF(A))`).
    CoReachable {
        name: String,
        expr_a: IrExpr,
        expr_b: IrExpr,
        formula: IrCtlFormula,
    },
    /// Single-run mutual-exclusivity property (`!(EF(A && EF(B)) || EF(B && EF(A)))`).
    MutuallyExclusive {
        name: String,
        expr_a: IrExpr,
        expr_b: IrExpr,
        formula: IrCtlFormula,
    },
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct IrZoneContract {
    pub name: String,
    #[serde(default)]
    pub imports: Vec<u16>,
    #[serde(default)]
    pub exports: Vec<u16>,
    #[serde(default)]
    pub assumes_on_entry: Option<IrExpr>,
    #[serde(default)]
    pub exit_when: Option<IrExpr>,
    #[serde(default)]
    pub guarantees_on_exit: Option<IrExpr>,
    #[serde(default)]
    pub transitions_to: Vec<String>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct IrSlice {
    pub name: String,
    /// Ordered list of abstracted state variable IDs (including scalarized record fields).
    pub abstract_vars: Vec<u16>,
    /// Bitmask of abstracted state variable IDs.
    pub abstract_mask: BitSet256,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct IrReactionArm {
    /// Human-readable pattern string, e.g. `(Rebels, true, _)`.
    pub pattern_label: String,
    /// Per-scrutinee literal match value (`None` = `_` wildcard).
    pub values: Vec<Option<Value>>,
    /// Compiled boolean guard testing whether this arm matches the scrutinees.
    pub cond: IrExpr,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct IrReactionTable {
    pub id: u16,
    /// Owning location label, e.g. `action 'ResolveCouncil'` or `dialogue node 'CouncilHall'`.
    pub name: String,
    pub node_id: Option<u16>,
    pub scrutinee_types: Vec<IrType>,
    pub scrutinees: Vec<IrExpr>,
    pub arms: Vec<IrReactionArm>,
    pub has_default: bool,
    pub exhaustive_reachable: bool,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct IrTag {
    pub id: u16,
    pub name: String,
    pub expr: IrExpr,
    /// State variables read by `expr`.
    pub read_vars: BitSet256,
    /// True iff `expr` can be evaluated from `StateSnapshot` alone (no `visited`/`visit_count`/`at_node`/`enabled`).
    #[serde(default = "default_true")]
    pub snapshot_compatible: bool,
    /// 1-based source declaration line (`0` if synthetic).
    #[serde(default)]
    pub line: usize,
    /// Optional source file path (populated across `include`d files).
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub source_file: Option<String>,
}

/// Built-in `ActorStatus` variant indices (fixed order for failsafe & presence semantics).
pub const ACTOR_STATUS_ALIVE: u16 = 0;
pub const ACTOR_STATUS_DEAD: u16 = 1;
pub const ACTOR_STATUS_HOSTILE: u16 = 2;
pub const ACTOR_STATUS_CAPTURED: u16 = 3;

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct IrActor {
    pub id: u16,
    pub name: String,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub home: Option<u16>,
    pub status_var_id: u16,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub loc_var_id: Option<u16>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub disposition_var_id: Option<u16>,
    #[serde(default, skip_serializing_if = "is_false")]
    pub companion: bool,
    #[serde(default = "default_true")]
    pub killable: bool,
    #[serde(default, skip_serializing_if = "is_false")]
    pub stationary: bool,
    #[serde(default)]
    pub line: usize,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub source_file: Option<String>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct IrInterjection {
    pub id: u16,
    /// Owning dialogue node ID where this interjection executes.
    pub node_id: u16,
    /// Declared actor ID (`prog.actors[actor_id]`).
    pub actor_id: u16,
    /// Optional named slot (`Some("SlotName")` for `<<interject_slot>>`, `None` for inline).
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub slot: Option<String>,
    /// Full guard expression (`present(Actor)` conjoined with any `when` predicate).
    pub guard: IrExpr,
    /// Optional `once_choices` bit index when declared `once` (`None` => strictly zero state bits!).
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub once_bit: Option<u32>,
    /// Transitive `tag` IDs directly referenced in this interjection's guard or body.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub direct_tag_refs: Vec<u16>,
    /// 1-based declaration line (`0` if synthetic).
    #[serde(default)]
    pub line: usize,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub source_file: Option<String>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct IrPhaseBand {
    pub label: String,
    pub lo: i64,
    pub hi: i64,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct IrPhase {
    pub id: u16,
    pub var_id: u16,
    pub var_name: String,
    #[serde(default = "default_true")]
    pub monotonic: bool,
    pub bands: Vec<IrPhaseBand>,
    #[serde(default)]
    pub line: usize,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub source_file: Option<String>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct IrClock {
    pub id: u16,
    pub name: String,
    pub min_day: i64,
    pub max_day: i64,
    pub slots_per_day: i64,
    pub init_day: i64,
    pub init_slot: i64,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub fatigue_limit: Option<i64>,
    pub day_var_id: u16,
    pub slot_var_id: u16,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub fatigue_var_id: Option<u16>,
    #[serde(default)]
    pub line: usize,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub source_file: Option<String>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct IrPassiveCheck {
    pub id: u16,
    pub name: String,
    pub kind: jaquay_lang::PassiveCheckKind,
    pub node_id: u16,
    pub guard: IrExpr,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub direct_tag_refs: Vec<u16>,
    #[serde(default)]
    pub line: usize,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub source_file: Option<String>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct IrBuildProfile {
    pub id: u16,
    pub name: String,
    /// Variable overrides `(var_id, Value)` applied on top of default initial values.
    pub overrides: Vec<(u16, Value)>,
    #[serde(default)]
    pub line: usize,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub source_file: Option<String>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub enum IrChainStage {
    /// Matches states where any listed zero-state-cost `<<passive>>`/`<<antipassive>>` fires.
    PassiveCheck {
        passive_ids: Vec<u16>,
        label: String,
    },
    /// Matches reachable states satisfying boolean state predicate `expr`.
    StatePred {
        expr: IrExpr,
        label: String,
    },
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct IrSkillChain {
    pub id: u16,
    pub name: String,
    pub stages: Vec<IrChainStage>,
    #[serde(default)]
    pub line: usize,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub source_file: Option<String>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct CompiledProgram {
    pub enums: Vec<IrEnum>,
    pub regions: Vec<String>,
    pub vars: Vec<IrVar>,
    pub loc_var_id: Option<u16>,
    pub nav_edges: Vec<IrNavEdge>,
    pub actions: Vec<IrAction>,
    pub nodes: Vec<IrDialogueNode>,
    pub properties: Vec<IrProperty>,
    pub events: Vec<String>,
    /// Explicitly tracked `assume` locations for Hard-Core Invariant I6 (honest receipts).
    pub assumptions: Vec<String>,
    pub once_choice_count: u32,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub zone_contract: Option<IrZoneContract>,
    /// Correlated multi-variable initial choice groups (for `one_of` on scalarized `record` state vars).
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub init_groups: Vec<Vec<Vec<(u16, Value)>>>,
    /// Declared compositional slices (`slice Name { abstract v1, v2; }`).
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub slices: Vec<IrSlice>,
    /// Declared inline Yarn host checks (`<<check>>`, `<<white_check>>`, `<<red_check>>`).
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub inline_checks: Vec<IrInlineCheck>,
    /// Declared multi-variable (or `exhaustive_reachable`) reaction `match` tables in actions and Yarn nodes.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub reaction_tables: Vec<IrReactionTable>,
    /// Declared zero-state-cost named boolean state predicates (`tag Name = <bool_expr>;`).
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub tags: Vec<IrTag>,
    /// Declared mortal actor entities (`actor Name { ... }`), lowered to scalarized `IrVar`s.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub actors: Vec<IrActor>,
    /// Auto-synthesized `Actor` enum ID when `actors` is non-empty.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub actor_enum_id: Option<u16>,
    /// Auto-synthesized `ActorStatus` enum ID when `actors` is non-empty.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub actor_status_enum_id: Option<u16>,
    /// Optional `party: set<Actor>` state variable ID when any companion actor is declared.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub party_var_id: Option<u16>,
    /// Declared companion/party interjection hooks (`<<interject>>` / `<<interject_slot>>`).
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub interjections: Vec<IrInterjection>,
    /// Declared world-phase / threshold-cascade variables (`phase ...`).
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub phases: Vec<IrPhase>,
    /// Declared cyclic time-of-day clocks (`clock ...`).
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub clocks: Vec<IrClock>,
    /// Declared zero-state-cost read-only `<<passive>>` / `<<antipassive>>` voice checks.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub passive_checks: Vec<IrPassiveCheck>,
    /// Declared starting archetype / build profiles (`build Name { ... };`).
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub builds: Vec<IrBuildProfile>,
    /// Declared ordered skill/check chains (`chain Name: s1 -> s2 ...;`).
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub chains: Vec<IrSkillChain>,
}

/// Copy-on-write state variable storage backed by a single `Arc<[Value]>` allocation.
///
/// Cloning is an O(1) refcount increment; writes mutate in-place when uniquely owned and copy
/// lazily only on the first modification to a shared snapshot.
#[derive(Debug, Clone, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct StateVars(Arc<[Value]>);

impl StateVars {
    #[inline]
    pub fn empty() -> Self {
        Self(Arc::from([] as [Value; 0]))
    }

    #[inline]
    pub fn from_vec(v: Vec<Value>) -> Self {
        Self(Arc::from(v))
    }

    #[inline]
    pub fn as_slice(&self) -> &[Value] {
        &self.0
    }

    /// Returns a mutable slice, performing copy-on-write only if the underlying buffer is shared.
    #[inline]
    pub fn as_mut_slice(&mut self) -> &mut [Value] {
        if Arc::get_mut(&mut self.0).is_none() {
            let owned: Vec<Value> = self.0.to_vec();
            self.0 = Arc::from(owned);
        }
        Arc::get_mut(&mut self.0).expect("uniquely owned after COW")
    }

    /// Writes `val` at `idx`, skipping copy-on-write entirely when the existing value is identical.
    #[inline]
    pub fn set(&mut self, idx: usize, val: Value) {
        if self.0[idx] == val {
            return;
        }
        self.as_mut_slice()[idx] = val;
    }

    /// Returns `true` iff `self` and `other` currently share the exact same backing allocation.
    #[inline]
    pub fn ptr_eq(&self, other: &Self) -> bool {
        Arc::ptr_eq(&self.0, &other.0)
    }
}

impl Default for StateVars {
    #[inline]
    fn default() -> Self {
        Self::empty()
    }
}

impl Deref for StateVars {
    type Target = [Value];
    #[inline]
    fn deref(&self) -> &[Value] {
        &self.0
    }
}

impl AsRef<[Value]> for StateVars {
    #[inline]
    fn as_ref(&self) -> &[Value] {
        &self.0
    }
}

impl Index<usize> for StateVars {
    type Output = Value;
    #[inline]
    fn index(&self, index: usize) -> &Value {
        &self.0[index]
    }
}

impl IndexMut<usize> for StateVars {
    #[inline]
    fn index_mut(&mut self, index: usize) -> &mut Value {
        &mut self.as_mut_slice()[index]
    }
}

impl From<Vec<Value>> for StateVars {
    #[inline]
    fn from(v: Vec<Value>) -> Self {
        Self::from_vec(v)
    }
}

impl From<&[Value]> for StateVars {
    #[inline]
    fn from(s: &[Value]) -> Self {
        Self(Arc::from(s))
    }
}

impl FromIterator<Value> for StateVars {
    #[inline]
    fn from_iter<T: IntoIterator<Item = Value>>(iter: T) -> Self {
        Self(iter.into_iter().collect::<Vec<_>>().into())
    }
}

impl Serialize for StateVars {
    fn serialize<S: serde::Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        self.0.as_ref().serialize(serializer)
    }
}

impl<'de> Deserialize<'de> for StateVars {
    fn deserialize<D: serde::Deserializer<'de>>(deserializer: D) -> Result<Self, D::Error> {
        Vec::<Value>::deserialize(deserializer).map(Self::from_vec)
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash, PartialOrd, Ord, Serialize, Deserialize)]
pub struct DialogueCursor {
    pub node_id: u16,
    pub pc: u16,
    pub detour_stack: u64,
    pub entry_node: u16,
    pub entry_vars: StateVars,
    /// Value of the current node's `decreases` measure when it was entered (if any).
    #[serde(default)]
    pub entry_measure: Option<i64>,
    /// Saved `entry_measure`s of detour callers (len == detour depth).
    #[serde(default)]
    pub saved_measures: Vec<Option<i64>>,
}

#[derive(Debug, Clone, PartialEq, Eq, Hash, PartialOrd, Ord, Serialize, Deserialize)]
pub struct WorldState {
    pub vars: StateVars,
    pub visited_nodes: BitSet256,
    pub once_choices: BitSet256,
    pub dialogue: Option<DialogueCursor>,
    /// Saturating `visit_count` per dialogue node (len == nodes.len()).
    #[serde(default)]
    pub visit_counts: Vec<u8>,
    /// Lock/reopen state for inline Yarn checks (len == inline_checks.len(); empty if none).
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub check_locks: Vec<CheckLockState>,
}

#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub enum TransitionLabel {
    Move {
        from: u16,
        to: u16,
    },
    Action {
        action_id: u16,
        branch: Option<String>,
        /// Concrete action parameter values (`PullLever(A)`).
        #[serde(default, skip_serializing_if = "Vec::is_empty")]
        args: Vec<Value>,
        /// Witnesses picked by `choose` statements, in execution order, as `(enum_id, variant_id)`.
        #[serde(default, skip_serializing_if = "Vec::is_empty")]
        picks: Vec<(u16, u16)>,
    },
    EnterDialogue {
        node_id: u16,
        /// Inline check / nondeterministic dialogue branch outcomes recorded during this step.
        #[serde(default, skip_serializing_if = "Vec::is_empty")]
        outcomes: Vec<String>,
        /// Exact rational probability factors `(num, den)` for dynamic-modifier inline checks in
        /// this step (empty when all checks in the step have static probabilities).
        #[serde(default, skip_serializing_if = "Vec::is_empty")]
        outcome_weights: Vec<(u64, u64)>,
    },
    ChooseDialogue {
        node_id: u16,
        choice_idx: u16,
        label: String,
        /// Inline check / nondeterministic dialogue branch outcomes recorded during this step.
        #[serde(default, skip_serializing_if = "Vec::is_empty")]
        outcomes: Vec<String>,
        /// Exact rational probability factors `(num, den)` for dynamic-modifier inline checks in
        /// this step (empty when all checks in the step have static probabilities).
        #[serde(default, skip_serializing_if = "Vec::is_empty")]
        outcome_weights: Vec<(u64, u64)>,
    },
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct EmittedLine {
    pub speaker: Option<String>,
    pub text: String,
    pub tags: Vec<String>,
    pub line_id: Option<String>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub enum RuntimeViolation {
    BoundsOverflow { var: String, detail: String },
    DivByZero { detail: String },
    AssertionFailed { context: String },
    EnsuresFailed { context: String },
    FrameViolation { context: String },
    DetourStackOverflow { node: String },
    DialogueStepLimitExceeded { node: String },
    /// A `<<jump>>`/`<<detour>>` loop edge did not strictly decrease the target's `decreases`
    /// measure (or the measure went negative).
    DecreasesFailed { node: String, detail: String },
    /// A `choose` without `else` found no witness.
    ChooseNoWitness { context: String },
    /// A reaction `match` without default encountered an uncovered reachable tuple.
    UncoveredMatch { table: String, tuple: String },
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct StepOutput {
    pub next_state: WorldState,
    pub label: TransitionLabel,
    pub emitted_events: Vec<String>,
    /// Structured emitted host effects (with evaluated typed/string payloads; output-only).
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub emitted_effects: Vec<EmittedEffect>,
    pub dialogue_lines: Vec<EmittedLine>,
    pub violation: Option<RuntimeViolation>,
}
