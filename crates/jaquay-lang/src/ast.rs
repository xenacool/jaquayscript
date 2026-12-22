use serde::{Deserialize, Serialize};

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct ZoneContractDecl {
    pub name: String,
    #[serde(default)]
    pub imports: Vec<String>,
    #[serde(default)]
    pub exports: Vec<String>,
    #[serde(default)]
    pub assumes_on_entry: Option<Expr>,
    #[serde(default)]
    pub exit_when: Option<Expr>,
    #[serde(default)]
    pub guarantees_on_exit: Option<Expr>,
    #[serde(default)]
    pub transitions_to: Vec<String>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct ConstDecl {
    pub name: String,
    pub expr: Expr,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct TagDecl {
    pub name: String,
    pub expr: Expr,
    #[serde(default)]
    pub line: usize,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub source_file: Option<String>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct PureDefDecl {
    pub name: String,
    pub params: Vec<ParamDecl>,
    pub ret_ty: TypeExpr,
    pub body: Expr,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct RecordFieldDecl {
    pub name: String,
    pub ty: TypeExpr,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct RecordDecl {
    pub name: String,
    pub fields: Vec<RecordFieldDecl>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct SliceDecl {
    pub name: String,
    #[serde(default)]
    pub abstract_vars: Vec<String>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct IncludeDecl {
    pub path: String,
    #[serde(default)]
    pub line: usize,
}

fn default_true() -> bool {
    true
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct ActorDecl {
    pub name: String,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub home: Option<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub status: Option<Expr>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub disposition_ty: Option<TypeExpr>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub disposition_init: Option<Expr>,
    #[serde(default)]
    pub companion: bool,
    #[serde(default)]
    pub in_party: bool,
    #[serde(default = "default_true")]
    pub killable: bool,
    #[serde(default)]
    pub stationary: bool,
    #[serde(default)]
    pub line: usize,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub source_file: Option<String>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct InterjectDecl {
    pub actor: String,
    pub slot: String,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub cond: Option<Expr>,
    #[serde(default)]
    pub once: bool,
    pub body: Vec<DialogueStmt>,
    #[serde(default)]
    pub line: usize,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub source_file: Option<String>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct PhaseDecl {
    pub var_name: String,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub variants: Vec<String>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub thresholds: Vec<Expr>,
    #[serde(default = "default_true")]
    pub monotonic: bool,
    #[serde(default)]
    pub line: usize,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub source_file: Option<String>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub enum BuildAssignTarget {
    Var(String),
    Index { var: String, key: Expr },
    Field { var: String, field: String },
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct BuildAssignDecl {
    pub target: BuildAssignTarget,
    pub value: Expr,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct BuildDecl {
    pub name: String,
    pub assignments: Vec<BuildAssignDecl>,
    #[serde(default)]
    pub line: usize,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub source_file: Option<String>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct ChainDecl {
    pub name: String,
    pub stages: Vec<Expr>,
    #[serde(default)]
    pub line: usize,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub source_file: Option<String>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct ClockDecl {
    pub name: String,
    pub min_day: Expr,
    pub max_day: Expr,
    pub slots_per_day: Expr,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub init_day: Option<Expr>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub init_slot: Option<Expr>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub fatigue_limit: Option<Expr>,
    #[serde(default)]
    pub line: usize,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub source_file: Option<String>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct Program {
    #[serde(default)]
    pub includes: Vec<IncludeDecl>,
    #[serde(default)]
    pub consts: Vec<ConstDecl>,
    #[serde(default)]
    pub tags: Vec<TagDecl>,
    #[serde(default)]
    pub pure_defs: Vec<PureDefDecl>,
    pub enums: Vec<EnumDecl>,
    #[serde(default)]
    pub records: Vec<RecordDecl>,
    #[serde(default)]
    pub actors: Vec<ActorDecl>,
    #[serde(default)]
    pub phases: Vec<PhaseDecl>,
    #[serde(default)]
    pub clocks: Vec<ClockDecl>,
    #[serde(default)]
    pub builds: Vec<BuildDecl>,
    #[serde(default)]
    pub chains: Vec<ChainDecl>,
    #[serde(default)]
    pub interjections: Vec<InterjectDecl>,
    pub regions: Vec<String>,
    pub states: Vec<StateVarDecl>,
    pub nav_edges: Vec<NavEdgeDecl>,
    pub actions: Vec<ActionDecl>,
    pub nodes: Vec<DialogueNode>,
    pub properties: Vec<PropertyDecl>,
    #[serde(default)]
    pub zone_contract: Option<ZoneContractDecl>,
    #[serde(default)]
    pub slices: Vec<SliceDecl>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct EnumDecl {
    pub name: String,
    pub variants: Vec<String>,
    /// When true, all variants are interchangeable under `S_n` permutations (exact symmetry reduction).
    #[serde(default)]
    pub symmetric: bool,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub enum TypeExpr {
    Bool,
    /// Unbounded integer expression type (allowed in `pure def` signatures, rejected for state vars).
    Int,
    IntRange { lo: i64, hi: i64 },
    /// Integer range with constant expressions as bounds (e.g. `int[0..MAX_HP]`).
    IntRangeExpr { lo: Box<Expr>, hi: Box<Expr> },
    Region,
    Set(String),
    Enum(String),
    /// Total finite map `map<KeyEnum, V>` (every key always has a value).
    Map { key: String, value: Box<TypeExpr> },
    /// Bounded sequence `list<T, N>` with `1 <= N <= 16` scalar elements.
    List { elem: Box<TypeExpr>, max_len: Box<Expr> },
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct ParamDecl {
    pub name: String,
    pub ty: TypeExpr,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct StateVarDecl {
    pub name: String,
    pub ty: TypeExpr,
    pub init: Expr,
    /// Non-empty when initialized with `one_of { e1, e2, ... }` (nondeterministic initial state set).
    #[serde(default)]
    pub init_choices: Vec<Expr>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct NavEdgeDecl {
    pub from: String,
    pub to: String,
    pub bidirectional: bool,
    pub guard: Expr,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct RequiresClause {
    pub expr: Expr,
    #[serde(default)]
    pub line: usize,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub hint: Option<String>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct ActionDecl {
    pub name: String,
    pub is_host: bool,
    /// Parameters (`action PullLever(l: Lever)`), each ranging over a finite domain.
    #[serde(default)]
    pub params: Vec<ParamDecl>,
    pub outcome_enum: Option<String>,
    #[serde(default)]
    pub requires: Vec<RequiresClause>,
    pub ensures: Option<Expr>,
    pub modifies: Vec<String>,
    /// Optional positive chance weights for `nondet` / `match outcome` branches (`(branch_name, weight)`).
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub branch_weights: Vec<(String, u64)>,
    pub body: Vec<ActionStmt>,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
pub enum AssignOp {
    Assign,
    AddAssign,
    SubAssign,
    SatAddAssign,
    SatSubAssign,
}

/// Argument to a parameterized `emit EventName(arg1, ...)` / `<<emit EventName(arg1, ...)>>` host effect.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub enum EmitArg {
    Str(String),
    Expr(Expr),
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub enum ActionStmt {
    Assign {
        var: String,
        op: AssignOp,
        expr: Expr,
    },
    /// `m[k] op= expr;` — in-place update of one entry of a total map.
    AssignIndex {
        var: String,
        key: Expr,
        op: AssignOp,
        expr: Expr,
    },
    /// `r.field op= expr;` — in-place update of a single record field.
    AssignField {
        var: String,
        field: String,
        op: AssignOp,
        expr: Expr,
    },
    If {
        cond: Expr,
        then_body: Vec<ActionStmt>,
        else_body: Vec<ActionStmt>,
    },
    /// `choose x in <Enum|Region|set_expr> [where P(x)] { ... } [else { ... }]` — nondeterministic witness choice.
    Choose {
        var: String,
        domain: Expr,
        cond: Option<Expr>,
        body: Vec<ActionStmt>,
        else_body: Option<Vec<ActionStmt>>,
    },
    /// `sample x from pool [where P(x)] { ... } [else { ... }]` — sampling without replacement
    /// from a finite `set<E>` state variable (atomically removes `x` from `pool`).
    Sample {
        var: String,
        pool: String,
        cond: Option<Expr>,
        body: Vec<ActionStmt>,
        else_body: Option<Vec<ActionStmt>>,
    },
    Nondet {
        branches: Vec<(String, Vec<ActionStmt>)>,
    },
    MatchOutcome {
        arms: Vec<(String, Vec<ActionStmt>)>,
    },
    /// Multi-variable (or single-variable) value match:
    /// `match (e1, ..., ek) [exhaustive_reachable] { (p1, ..., pk) => { ... }, ..., _ => { ... } }`
    Match {
        scrutinees: Vec<Expr>,
        exhaustive_reachable: bool,
        arms: Vec<(Vec<MatchPattern>, Vec<ActionStmt>)>,
        default_body: Option<Vec<ActionStmt>>,
    },
    Emit {
        name: String,
        #[serde(default)]
        args: Vec<EmitArg>,
    },
    Assert(Expr),
    Assume(Expr),
    /// Sequential action-to-action call (`do HelperAction(args...);`).
    DoAction {
        name: String,
        args: Vec<Expr>,
    },
    /// Actor status sugar: `kill(A);` -> sets `A.status = Dead` and removes `A` from `party`.
    KillActor(Expr),
    /// Actor movement sugar: `move_actor(A, Region);` -> sets `A.loc = Region`.
    MoveActor {
        actor: Expr,
        target: Expr,
    },
    /// Companion party sugar: `recruit(A);` -> adds `A` to `party` if `alive(A)`.
    RecruitActor(Expr),
    /// Companion party sugar: `dismiss(A);` -> removes `A` from `party`.
    DismissActor(Expr),
    /// Cyclic clock sugar: `tick(Clock [, delta]);` -> advances slot/day (absorbing at deadline) and fatigue.
    TickClock {
        clock: String,
        #[serde(default, skip_serializing_if = "Option::is_none")]
        delta: Option<Expr>,
    },
    /// Cyclic clock sugar: `rest(Clock [, delta]);` -> resets fatigue to 0 and optionally advances slots.
    RestClock {
        clock: String,
        #[serde(default, skip_serializing_if = "Option::is_none")]
        delta: Option<Expr>,
    },
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct DialogueNode {
    pub title: String,
    #[serde(default)]
    pub ambient: bool,
    pub location: Option<String>,
    #[serde(default)]
    pub requires: Vec<RequiresClause>,
    pub ensures: Option<Expr>,
    pub modifies: Vec<String>,
    pub decreases: Option<Expr>,
    pub tags: Vec<String>,
    pub body: Vec<DialogueStmt>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct CheckModifierDecl {
    /// Signed rational probability adjustment `delta_num / delta_den` (`delta_den > 0`).
    pub delta_num: i64,
    pub delta_den: u64,
    /// Optional author tooltip label (e.g. `"Understood his theatrics"`).
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub label: Option<String>,
    /// Boolean guard activating this modifier.
    pub cond: Expr,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct CheckProbRuleDecl {
    pub cond: Expr,
    pub num: u64,
    pub den: u64,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum PassiveCheckKind {
    Passive,
    AntiPassive,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub enum InlineCheckKind {
    /// Passive interjection check (never locks; explores Pass and Fail freely).
    Passive,
    /// One-shot Red Check (locks permanently after a single attempt, pass or fail).
    Red,
    /// Retryable White Check (locks on Fail at `eval(watermark)` + optional `reopen_on` snapshots;
    /// automatically reopens when watermark grows or any `reopen_on` trigger fires; locks on Pass).
    White {
        watermark: Expr,
        #[serde(default, skip_serializing_if = "Vec::is_empty")]
        reopen_on: Vec<Expr>,
        #[serde(default)]
        reopen_on_mods: bool,
    },
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub enum DialogueStmt {
    Line {
        speaker: Option<String>,
        text: String,
        interpolations: Vec<Expr>,
        tags: Vec<String>,
        line_id: Option<String>,
    },
    Set {
        var: String,
        op: AssignOp,
        expr: Expr,
    },
    /// `<<set m[k] op= expr>>`
    SetIndex {
        var: String,
        key: Expr,
        op: AssignOp,
        expr: Expr,
    },
    /// `<<set r.field op= expr>>`
    SetField {
        var: String,
        field: String,
        op: AssignOp,
        expr: Expr,
    },
    If {
        branches: Vec<(Expr, Vec<DialogueStmt>)>,
        else_body: Vec<DialogueStmt>,
    },
    Jump(String),
    Detour(String),
    Return,
    Stop,
    DoAction(String),
    /// `<<do Action(arg, ...)>>` for parameterized actions.
    DoActionWith(String, Vec<Expr>),
    Emit {
        name: String,
        #[serde(default)]
        args: Vec<EmitArg>,
    },
    Assert(Expr),
    Assume(Expr),
    ChoiceGroup(Vec<DialogueChoice>),
    /// Inline host skill check (`<<check Name [red | white on <expr>]>> <<pass>> ... <<fail>> ... <<endcheck>>`).
    InlineCheck {
        name: String,
        kind: InlineCheckKind,
        /// Optional rational pass probability `(num, den)` (`0 <= num <= den`, `den > 0`); default `1/2`.
        #[serde(default, skip_serializing_if = "Option::is_none")]
        pass_prob: Option<(u64, u64)>,
        /// Optional ordered conditional base probability overrides (`<<prob_when <cond> => p/q>>`).
        #[serde(default, skip_serializing_if = "Vec::is_empty")]
        prob_rules: Vec<CheckProbRuleDecl>,
        /// Optional additive rational probability modifiers (`<<mod +p/q ["label"] when <cond>>>`).
        #[serde(default, skip_serializing_if = "Vec::is_empty")]
        modifiers: Vec<CheckModifierDecl>,
        pass_body: Vec<DialogueStmt>,
        fail_body: Vec<DialogueStmt>,
    },
    /// Multi-variable (or single-variable) Yarn reaction table:
    /// `<<match (e1, ..., ek) [exhaustive_reachable]>> <<case (p1, ..., pk)>> ... <<default>> ... <<endmatch>>`
    Match {
        scrutinees: Vec<Expr>,
        exhaustive_reachable: bool,
        arms: Vec<(Vec<MatchPattern>, Vec<DialogueStmt>)>,
        default_body: Vec<DialogueStmt>,
        has_default: bool,
    },
    /// `<<kill A>>` — sets `A.status = Dead` and removes `A` from `party`.
    KillActor(Expr),
    /// `<<move_actor A R>>` — sets `A.loc = R`.
    MoveActor {
        actor: Expr,
        target: Expr,
    },
    /// `<<recruit A>>` — adds `A` to `party` if `alive(A)`.
    RecruitActor(Expr),
    /// `<<dismiss A>>` — removes `A` from `party`.
    DismissActor(Expr),
    /// Inline companion interjection hook:
    /// `<<interject Actor [when <expr>] [once]>> ... <<endinterject>>`
    Interject {
        actor: String,
        #[serde(default, skip_serializing_if = "Option::is_none")]
        cond: Option<Expr>,
        #[serde(default)]
        once: bool,
        body: Vec<DialogueStmt>,
        #[serde(default)]
        line: usize,
    },
    /// Named companion interjection slot (`<<interject_slot Name [max 1]>>`), populated by
    /// top-level `interject: Actor` / `at: Name` blocks.
    InterjectSlot {
        name: String,
        #[serde(default, skip_serializing_if = "Option::is_none")]
        max_triggers: Option<u8>,
        #[serde(default)]
        line: usize,
    },
    /// Zero-state-cost read-only voice interjection (`<<passive Name when <cond>>> ... <<endpassive>>`
    /// or `<<antipassive Name when <cond>>> ... <<endantipassive>>`).
    PassiveCheck {
        name: String,
        kind: PassiveCheckKind,
        cond: Expr,
        body: Vec<DialogueStmt>,
        #[serde(default)]
        line: usize,
    },
    /// `<<tick Clock [, delta]>>` — cyclic clock tick inside Yarn dialogue.
    TickClock {
        clock: String,
        #[serde(default, skip_serializing_if = "Option::is_none")]
        delta: Option<Expr>,
    },
    /// `<<rest Clock [, delta]>>` — cyclic clock rest inside Yarn dialogue.
    RestClock {
        clock: String,
        #[serde(default, skip_serializing_if = "Option::is_none")]
        delta: Option<Expr>,
    },
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct DialogueChoice {
    pub label: String,
    pub cond: Option<Expr>,
    pub once: bool,
    pub body: Vec<DialogueStmt>,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
pub enum UnaryOp {
    Not,
    Neg,
    Abs,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
pub enum BinaryOp {
    And,
    Or,
    Xor,
    Implies,
    Iff,
    Eq,
    Ne,
    Lt,
    Le,
    Gt,
    Ge,
    Add,
    Sub,
    Mul,
    Div,
    Rem,
    SatAdd,
    SatSub,
    In,
    NotIn,
    Subset,
    Union,
    Intersect,
    Diff,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
pub enum QuantKind {
    Forall,
    Exists,
    Count,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub enum QuantDomain {
    /// Named enum/Region or set-valued expression (`MyEnum`, `Region`, `bag`, `a union b`).
    Expr(Box<Expr>),
    /// Inclusive bounded integer range `lo..hi`.
    IntRange { lo: Box<Expr>, hi: Box<Expr> },
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub enum Expr {
    Bool(bool),
    Int(i64),
    Ident(String),
    PrimedIdent(String),
    OldIdent(String),
    SetLit(Vec<String>),
    Unary(UnaryOp, Box<Expr>),
    Binary(BinaryOp, Box<Expr>, Box<Expr>),
    Call(String, Vec<Expr>),
    Quantifier {
        kind: QuantKind,
        var: String,
        domain: QuantDomain,
        body: Box<Expr>,
    },
    /// `filter(s, x => pred(x))` — set comprehension `{ x \in s : pred(x) }`.
    SetFilter {
        set: Box<Expr>,
        var: String,
        pred: Box<Expr>,
    },
    /// `sum(domain, x => int_expr(x))` — integer reduction over a finite domain or set.
    Sum {
        domain: QuantDomain,
        var: String,
        body: Box<Expr>,
    },
    /// `fold(domain, init, (acc, x) => expr(acc, x))` — canonical ascending-order fold.
    Fold {
        domain: QuantDomain,
        init: Box<Expr>,
        acc_var: String,
        elem_var: String,
        body: Box<Expr>,
    },
    /// `choose_one(domain, x => pred(x), default)` — deterministic lowest-index Hilbert choice.
    ChooseOne {
        domain: QuantDomain,
        var: String,
        pred: Box<Expr>,
        default: Box<Expr>,
    },
    If {
        cond: Box<Expr>,
        then_br: Box<Expr>,
        else_br: Box<Expr>,
    },
    /// Total map literal `{ A: e1, B: e2 }` (optional `_: e` default).
    MapLit(Vec<(String, Expr)>),
    /// `m[k]`
    Index(Box<Expr>, Box<Expr>),
    /// `m with [k := v]`
    MapUpdate {
        map: Box<Expr>,
        key: Box<Expr>,
        value: Box<Expr>,
    },
    /// `match e { Pat => e1, ..., _ => en }`
    Match {
        scrutinee: Box<Expr>,
        arms: Vec<(MatchPattern, Expr)>,
    },
    /// `match (e1, e2, ...) { (p1, p2, ...) => e1, ..., _ => fallback }`
    MatchTuple {
        scrutinees: Vec<Expr>,
        arms: Vec<(Vec<MatchPattern>, Expr)>,
        default: Option<Box<Expr>>,
    },
    /// Lexical binding `let x = value in body`.
    Let {
        name: String,
        value: Box<Expr>,
        body: Box<Expr>,
    },
    /// `r.field` — record field projection.
    FieldAccess(Box<Expr>, String),
    /// Named record literal `RecordName { f1: e1, f2: e2 }`.
    RecordLit {
        name: String,
        fields: Vec<(String, Expr)>,
    },
    /// Functional record update `r with { f1: e1, f2: e2 }`.
    RecordUpdate {
        base: Box<Expr>,
        updates: Vec<(String, Expr)>,
    },
    /// Bounded list literal `[e1, e2, ...]`.
    ListLit(Vec<Expr>),
    /// Cyclic half-open window predicate `in_window(slot_expr, start..end)` (supports midnight wrap-around).
    InWindow {
        slot: Box<Expr>,
        start: Box<Expr>,
        end: Box<Expr>,
    },
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub enum MatchPattern {
    /// Enum variant, region name, or `true`/`false`.
    Name(String),
    Int(i64),
    Wildcard,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub enum CtlFormula {
    Atom(Expr),
    Not(Box<CtlFormula>),
    And(Box<CtlFormula>, Box<CtlFormula>),
    Or(Box<CtlFormula>, Box<CtlFormula>),
    Implies(Box<CtlFormula>, Box<CtlFormula>),
    EX(Box<CtlFormula>),
    AX(Box<CtlFormula>),
    EF(Box<CtlFormula>),
    AF(Box<CtlFormula>),
    EG(Box<CtlFormula>),
    AG(Box<CtlFormula>),
    EU(Box<CtlFormula>, Box<CtlFormula>),
    AU(Box<CtlFormula>, Box<CtlFormula>),
    EW(Box<CtlFormula>, Box<CtlFormula>),
    AW(Box<CtlFormula>, Box<CtlFormula>),
    ER(Box<CtlFormula>, Box<CtlFormula>),
    AR(Box<CtlFormula>, Box<CtlFormula>),
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub enum FairnessKind {
    Weak,
    Strong,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct FairnessClause {
    pub kind: FairnessKind,
    /// Action label selector (e.g. `PullLever`, `FightGuard::Win`, `Move(Entry->Courtyard)`).
    pub action_selector: String,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub enum LtlFormula {
    Atom(Expr),
    Not(Box<LtlFormula>),
    And(Box<LtlFormula>, Box<LtlFormula>),
    Or(Box<LtlFormula>, Box<LtlFormula>),
    Implies(Box<LtlFormula>, Box<LtlFormula>),
    Iff(Box<LtlFormula>, Box<LtlFormula>),
    Next(Box<LtlFormula>),
    Always(Box<LtlFormula>),
    Eventually(Box<LtlFormula>),
    Until(Box<LtlFormula>, Box<LtlFormula>),
    WeakUntil(Box<LtlFormula>, Box<LtlFormula>),
    Release(Box<LtlFormula>, Box<LtlFormula>),
    LeadsTo(Box<LtlFormula>, Box<LtlFormula>),
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub enum LtlProp {
    Always(Expr),
    Eventually(Expr),
    LeadsTo(Expr, Expr),
    /// Strong until: `P until Q` (Q must eventually hold; P holds until then).
    Until(Expr, Expr),
    /// Weak until: `P weak_until Q` (P holds until Q, or forever).
    WeakUntil(Expr, Expr),
    /// General nested LTL formula (`always eventually P`, `eventually always P`, `next P`, `P release Q`, etc.).
    Formula(LtlFormula),
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Default, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum FailsafeStrikeMode {
    /// Adversary may incapacitate a target actor from any non-terminal, out-of-dialogue state where `alive(A)` holds.
    #[default]
    Anywhere,
    /// Adversary may incapacitate a target actor only when `present(A)` holds (direct player encounter).
    WhenPresent,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum FailsafeKillBudget {
    /// At most `k` adversarial strikes (`Bounded(1)` checks each actor independently as a single point of failure).
    Bounded(u16),
    /// Unbounded simultaneous adversarial kills ("murderhobo" mode).
    All,
}

impl Default for FailsafeKillBudget {
    fn default() -> Self {
        Self::Bounded(1)
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
pub enum ProbBoundOp {
    Ge,
    Le,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub enum PropertyDecl {
    Invariant {
        name: String,
        expr: Expr,
    },
    TransitionInvariant {
        name: String,
        expr: Expr,
    },
    DeadlockFree {
        name: String,
        unless: Option<Expr>,
    },
    Reachable {
        name: String,
        expr: Expr,
    },
    NoSoftlock {
        name: String,
        formula: CtlFormula,
    },
    Ctl {
        name: String,
        formula: CtlFormula,
    },
    Temporal {
        name: String,
        fairness: Vec<FairnessClause>,
        prop: LtlProp,
    },
    /// Braided non-illusion-of-choice guardrail:
    /// `meaningful_choice Name: branch_a vs branch_b at convergence (differ_on | strictly_differ_on) (obs1, obs2, ...);`
    MeaningfulChoice {
        name: String,
        branch_a: Expr,
        branch_b: Expr,
        convergence: Expr,
        observables: Vec<Expr>,
        strict: bool,
    },
    /// Braided compounding reactivity guardrail:
    /// `reaction_coverage Name: at convergence over (obs1, obs2, ...) min_distinct K;`
    ReactionCoverage {
        name: String,
        convergence: Expr,
        observables: Vec<Expr>,
        min_distinct: usize,
    },
    /// Exact MDP worst-case reachability probability bound:
    /// `prob_min Name: target_expr (>= | <=) num/den;`
    ProbMin {
        name: String,
        target: Expr,
        op: ProbBoundOp,
        num: u64,
        den: u64,
    },
    /// Exact MDP best-case reachability probability bound:
    /// `prob_max Name: target_expr (>= | <=) num/den;`
    ProbMax {
        name: String,
        target: Expr,
        op: ProbBoundOp,
        num: u64,
        den: u64,
    },
    /// Exact DTMC conditional Total Variation distance / choice impact guardrail:
    /// `choice_impact Name: branch_a vs branch_b at convergence over (obs1, ...) min_tv num/den;`
    ChoiceImpact {
        name: String,
        branch_a: Expr,
        branch_b: Expr,
        convergence: Expr,
        observables: Vec<Expr>,
        min_tv_num: u64,
        min_tv_den: u64,
    },
    /// Adversarial killable-NPC failsafe verification:
    /// `failsafe_completable Name: goal (<expr>) [unless (<expr>)] [actors (...)] [adversary (...)] [strike (anywhere|when_present)] [max_kills (1|K|all)];`
    FailsafeCompletable {
        name: String,
        goal: Expr,
        #[serde(default, skip_serializing_if = "Option::is_none")]
        unless: Option<Expr>,
        #[serde(default, skip_serializing_if = "Vec::is_empty")]
        actors: Vec<String>,
        #[serde(default, skip_serializing_if = "Vec::is_empty")]
        adversary_statuses: Vec<String>,
        #[serde(default)]
        strike: FailsafeStrikeMode,
        #[serde(default)]
        max_kills: FailsafeKillBudget,
    },
    /// Intentional missable contract:
    /// - Node shorthand: `missable_after(<cond>) [strict] <NodeTitle> [unless (<expr>)];`
    /// - Named predicate form: `missable_after(<cond>) [strict] <Name>: <target_expr> [unless (<expr>)];`
    MissableAfter {
        name: String,
        after: Expr,
        #[serde(default, skip_serializing_if = "Option::is_none")]
        target_node: Option<String>,
        #[serde(default, skip_serializing_if = "Option::is_none")]
        target_expr: Option<Expr>,
        #[serde(default, skip_serializing_if = "Option::is_none")]
        unless: Option<Expr>,
        #[serde(default)]
        strict_closure: bool,
    },
    /// Rest/exhaustion anti-starvation safety property:
    /// `rest_safe Name: [clock] Clock [unless (<expr>)] [recover (<expr>)];`
    RestSafe {
        name: String,
        clock: String,
        #[serde(default, skip_serializing_if = "Option::is_none")]
        unless: Option<Expr>,
        #[serde(default, skip_serializing_if = "Option::is_none")]
        recover: Option<Expr>,
    },
    /// Hard-deadline feasibility property:
    /// `deadline_feasible Name: [target] <expr> before <Clock>;`
    DeadlineFeasible {
        name: String,
        target: Expr,
        clock: String,
    },
    /// Single-run co-reachability property:
    /// `co_reachable [Name:] (<exprA>, <exprB>);`
    CoReachable {
        name: String,
        expr_a: Expr,
        expr_b: Expr,
    },
    /// Single-run mutual-exclusivity property:
    /// `mutually_exclusive [Name:] (<exprA>, <exprB>);`
    MutuallyExclusive {
        name: String,
        expr_a: Expr,
        expr_b: Expr,
    },
}
