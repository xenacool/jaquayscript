//! Core IR value, type, expression, statement, and compiled program data structures.

use crate::bitset::BitSet256;
use jaquay_lang::{BinaryOp, QuantKind, UnaryOp};
use serde::{Deserialize, Serialize};

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord, Serialize, Deserialize)]
pub enum Value {
    Bool(bool),
    Int(i64),
    Enum(u16),
    Region(u16),
    Set(BitSet256),
    /// Packed total map `map<K, V>`: entry for key `k` lives at bits `[k*w, (k+1)*w)` where
    /// `w = IrType::map_entry_bits()` of the value type; integer entries are stored as `v - lo`.
    Map(u64),
    /// Bounded sequence `list<T, N>` (`len <= N <= 16`). Active elements `elems[0..len]` store
    /// unsigned domain offsets (`bool`: 0/1, `int[lo..hi]`: `v - lo`, `enum`/`region`: id);
    /// unused slots `elems[len..16]` are ALWAYS canonicalized to `0`.
    List { len: u8, elems: [u16; 16] },
}

/// Hard compile-time maximum capacity for bounded sequences `list<T, N>`.
pub const MAX_LIST_LEN: usize = 16;

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub enum IrType {
    Bool,
    IntRange { lo: i64, hi: i64 },
    Region,
    /// Finite bitset of declared regions (`<= 256`, stored in `Value::Set(BitSet256)`).
    RegionSet,
    Enum(u16),
    Set(u16),
    /// Total finite map from enum `key` to a scalar `value` type, packed into 64 bits.
    Map { key: u16, value: Box<IrType> },
    /// Bounded sequence `list<T, N>` of scalar elements (`1 <= max_len <= 16`).
    List { elem: Box<IrType>, max_len: u8 },
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct IrParam {
    pub name: String,
    pub ty: IrType,
}

pub(crate) fn is_false(b: &bool) -> bool {
    !*b
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct IrEnum {
    pub id: u16,
    pub name: String,
    pub variants: Vec<String>,
    /// True when declared `symmetric enum`: variants are interchangeable under `S_n` permutations.
    #[serde(default, skip_serializing_if = "is_false")]
    pub symmetric: bool,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct IrVar {
    pub id: u16,
    pub name: String,
    pub ty: IrType,
    pub init: Value,
    /// Non-empty when initialized with `one_of { ... }` (nondeterministic initial state set).
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub init_choices: Vec<Value>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct IrNavEdge {
    pub from: u16,
    pub to: u16,
    pub guard: IrExpr,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub enum IrExpr {
    Const(Value),
    Var(u16),
    PrimedVar(u16),
    OldVar(u16),
    QuantVar(String),
    /// Action parameter or `choose`-bound local (index into the evaluation `locals`).
    Local(u16),
    Unary(UnaryOp, Box<IrExpr>),
    Binary(BinaryOp, Box<IrExpr>, Box<IrExpr>),
    At(u16),
    Adjacent(u16, u16),
    Reachable(u16, u16),
    CanReach(u16),
    Visited(u16),
    AtNode(u16),
    InDialogue,
    Enabled(u16),
    Min(Box<IrExpr>, Box<IrExpr>),
    Max(Box<IrExpr>, Box<IrExpr>),
    Clamp(Box<IrExpr>, Box<IrExpr>, Box<IrExpr>),
    Card(Box<IrExpr>),
    IsEmpty(Box<IrExpr>),
    Quantifier {
        kind: QuantKind,
        var: String,
        enum_id: u16,
        body: Box<IrExpr>,
    },
    If {
        cond: Box<IrExpr>,
        then_br: Box<IrExpr>,
        else_br: Box<IrExpr>,
    },
    /// `visit_count(Node)` — saturating 0..=255 counter.
    VisitCount(u16),
    /// Dynamic finite set literal `{e1, e2, ...}` whose elements evaluate to enum variants.
    SetOf(Vec<IrExpr>),
    /// Total map literal; `entries[k]` is the value for key variant `k`.
    MapLit {
        value_ty: IrType,
        entries: Vec<IrExpr>,
    },
    /// `m[k]`
    Index {
        value_ty: IrType,
        map: Box<IrExpr>,
        key: Box<IrExpr>,
    },
    /// `m with [k := v]`
    MapUpdate {
        value_ty: IrType,
        map: Box<IrExpr>,
        key: Box<IrExpr>,
        value: Box<IrExpr>,
    },
    /// `match e { ... }` with exhaustiveness checked at compile time.
    Match {
        scrutinee: Box<IrExpr>,
        arms: Vec<(Value, IrExpr)>,
        default: Option<Box<IrExpr>>,
    },
    /// `filter(set, var => pred)` over `set<Enum>` (permutation-invariant for symmetric enums).
    SetFilter {
        var: String,
        enum_id: u16,
        set: Box<IrExpr>,
        pred: Box<IrExpr>,
    },
    /// `sum(set_or_enum, var => body)` over `Enum` or `set<Enum>` (permutation-invariant).
    Sum {
        var: String,
        enum_id: u16,
        set: Option<Box<IrExpr>>,
        body: Box<IrExpr>,
    },
    /// Bounded list literal `[e1, e2, ...]`.
    ListLit {
        elem_ty: IrType,
        max_len: u8,
        elems: Vec<IrExpr>,
    },
    /// `len(xs)` -> `int`
    ListLen(Box<IrExpr>),
    /// `head(xs)` -> `elem_ty` (fails closed with `BoundsOverflow` if empty)
    ListHead {
        elem_ty: IrType,
        list: Box<IrExpr>,
    },
    /// `last(xs)` -> `elem_ty` (fails closed with `BoundsOverflow` if empty)
    ListLast {
        elem_ty: IrType,
        list: Box<IrExpr>,
    },
    /// `tail(xs)` -> `list<T, N>` (fails closed with `BoundsOverflow` if empty)
    ListTail(Box<IrExpr>),
    /// `pop(xs)` -> `list<T, N>` (fails closed with `BoundsOverflow` if empty)
    ListPop(Box<IrExpr>),
    /// `nth(xs, i)` or `xs[i]` -> `elem_ty` (fails closed with `BoundsOverflow` if out of range)
    ListNth {
        elem_ty: IrType,
        list: Box<IrExpr>,
        index: Box<IrExpr>,
    },
    /// `append(xs, v)` -> `list<T, N>` (fails closed with `BoundsOverflow` if `len == max_len`)
    ListAppend {
        elem_ty: IrType,
        max_len: u8,
        list: Box<IrExpr>,
        elem: Box<IrExpr>,
    },
    /// `slice(xs, lo, hi)` -> `list<T, N>` (half-open `[lo..hi)`, fails closed on bad indices)
    ListSlice {
        list: Box<IrExpr>,
        lo: Box<IrExpr>,
        hi: Box<IrExpr>,
    },
    /// `contains(xs, v)` -> `bool`
    ListContains {
        elem_ty: IrType,
        list: Box<IrExpr>,
        elem: Box<IrExpr>,
    },
}

/// Compiled argument to a parameterized `emit EventName(arg1, ...)` / `<<emit EventName(...)>>` effect.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub enum IrEmitArg {
    Str(String),
    Expr { expr: IrExpr, ty: IrType },
}

/// Evaluated payload argument attached to an [`EmittedEffect`].
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub enum EffectArg {
    Str(String),
    Bool(bool),
    Int(i64),
    Enum { enum_name: String, variant: String },
    Region(String),
    Formatted(String),
}

impl EffectArg {
    pub fn as_str(&self) -> Option<&str> {
        match self {
            EffectArg::Str(s) | EffectArg::Region(s) | EffectArg::Formatted(s) => Some(s.as_str()),
            EffectArg::Enum { variant, .. } => Some(variant.as_str()),
            _ => None,
        }
    }

    pub fn as_int(&self) -> Option<i64> {
        match self {
            EffectArg::Int(n) => Some(*n),
            _ => None,
        }
    }

    pub fn as_bool(&self) -> Option<bool> {
        match self {
            EffectArg::Bool(b) => Some(*b),
            _ => None,
        }
    }

    pub fn display_value(&self) -> String {
        match self {
            EffectArg::Str(s) => format!("{s:?}"),
            EffectArg::Bool(b) => b.to_string(),
            EffectArg::Int(n) => n.to_string(),
            EffectArg::Enum { variant, .. } => variant.clone(),
            EffectArg::Region(r) => r.clone(),
            EffectArg::Formatted(s) => s.clone(),
        }
    }
}

/// Output-only host effect emitted by `emit EventName(arg1, ...)` or `<<emit EventName(arg1, ...)>>`.
/// Never stored in `WorldState` or ROBBD state bits (zero state-space overhead).
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct EmittedEffect {
    pub name: String,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub args: Vec<EffectArg>,
}

impl std::fmt::Display for EmittedEffect {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        if self.args.is_empty() {
            write!(f, "{}", self.name)
        } else {
            let rendered: Vec<String> = self.args.iter().map(|a| a.display_value()).collect();
            write!(f, "{}({})", self.name, rendered.join(", "))
        }
    }
}


/// Number of values of a scalar type, given enum cardinalities and region count.
pub fn domain_size_with(
    ty: &IrType,
    enum_len: impl Fn(u16) -> usize,
    region_count: usize,
) -> Option<u128> {
    match ty {
        IrType::Bool => Some(2),
        IrType::IntRange { lo, hi } => Some(((*hi as i128) - (*lo as i128) + 1).max(1) as u128),
        IrType::Enum(eid) => Some(enum_len(*eid).max(1) as u128),
        IrType::Region => Some(region_count.max(1) as u128),
        IrType::Set(_) | IrType::RegionSet | IrType::Map { .. } | IrType::List { .. } => None,
    }
}

/// Minimal bit width able to encode `n` distinct values (0 for singleton domains).
pub fn bits_for_domain(n: u128) -> u32 {
    if n <= 1 {
        0
    } else {
        128 - (n - 1).leading_zeros()
    }
}

pub(crate) fn entry_mask(w: u32) -> u64 {
    if w >= 64 { u64::MAX } else { (1u64 << w) - 1 }
}

pub(crate) fn shift_for(key: u16, w: u32) -> u32 {
    // Compile-time check guarantees `key_count * w <= 64`, so `key * w < 64` whenever `w > 0`.
    (key as u32).saturating_mul(w).min(63)
}

pub(crate) fn encode_entry(ty: &IrType, v: Value) -> Option<u64> {
    match (ty, v) {
        (IrType::Bool, Value::Bool(b)) => Some(b as u64),
        (IrType::IntRange { lo, hi }, Value::Int(n)) => {
            if n < *lo || n > *hi {
                return None;
            }
            Some(((n as i128) - (*lo as i128)) as u64)
        }
        (IrType::Enum(_), Value::Enum(e)) => Some(e as u64),
        (IrType::Region, Value::Region(r)) => Some(r as u64),
        _ => None,
    }
}

pub(crate) fn decode_entry(ty: &IrType, raw: u64) -> Value {
    match ty {
        IrType::Bool => Value::Bool(raw != 0),
        IrType::IntRange { lo, .. } => Value::Int(((*lo as i128) + (raw as i128)) as i64),
        IrType::Enum(_) => Value::Enum(raw as u16),
        IrType::Region => Value::Region(raw as u16),
        IrType::Set(_) | IrType::RegionSet | IrType::Map { .. } | IrType::List { .. } => {
            Value::Set(BitSet256::from_u64(raw))
        }
    }
}
