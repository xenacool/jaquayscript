//! Proof-carrying verified certificate generation & verification (Issue #21).
//!
//! Keeps the large exploration, SIVI (`stats.rs`), and forward-absorption (`blindspots.rs`)
//! engines outside the Lean 4 Trusted Computing Base: they emit compact, self-contained
//! exact-rational / inductive JSON certificates that are checked independently by the
//! Lean 4 machine-proved certificate checker (`proofs/metatheory/JaquayMetatheory/Cert.lean`,
//! compiled into `jaquay-lean-oracle`).
//!
//! Also provides a fast zero-dependency checked-`i128` Rust mirror verifier
//! (`verify_certificate_rust`, explicitly Tier-3) that fails closed on integer overflow
//! or malformed certificates, while full formal verification runs through the Tier-2
//! Lean-proved binary (`verify_bundle_lean`).

use crate::blindspots::BlindspotConfig;
use crate::shared::{
    ArmOutcome, ambient_node_matches_state, classify_tuple_outcome, dialogue_table_trigger_points,
    eval_table_tuple, find_owning_action_id,
};
use crate::stats::{MdpAction, MdpModel, PlayerActionKey, PolicyKind, StatsConfig};
use crate::{CheckOptions, NavCache, StateGraph, eval_expr_on_cached};
use jaquay_ir::{
    CompiledProgram, IrCtlFormula, IrExpr, IrProperty, ProbBoundOp, TransitionLabel, expr_uses_nav,
};
use serde::{Deserialize, Deserializer, Serialize, Serializer};
use std::collections::{BTreeMap, HashMap, VecDeque};
use std::io::{Read, Write};
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::time::Duration;

// ---------------------------------------------------------------------------
// 1. Exact Checked Rational Arithmetic (`i128 / u128`, zero `f64` trust)
// ---------------------------------------------------------------------------

/// Exact reduced rational `num / den` (`den > 0`), serialized as `[num, den]`
/// to match `JaquayMetatheory.Oracle.ExactRat` in `Main.lean`.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct Rat {
    pub num: i128,
    pub den: u128,
}

fn gcd_u128(mut a: u128, mut b: u128) -> u128 {
    while b != 0 {
        let r = a % b;
        a = b;
        b = r;
    }
    a
}

impl Rat {
    pub const ZERO: Self = Self { num: 0, den: 1 };
    pub const ONE: Self = Self { num: 1, den: 1 };

    pub fn new(num: i128, den: u128) -> Result<Self, String> {
        if den == 0 {
            return Err("rational denominator must be > 0".into());
        }
        if num == 0 {
            return Ok(Self::ZERO);
        }
        let g = gcd_u128(num.unsigned_abs(), den);
        let g_i = i128::try_from(g).map_err(|_| "rational gcd overflow".to_string())?;
        Ok(Self {
            num: num / g_i,
            den: den / g,
        })
    }

    pub fn from_u64(v: u64) -> Self {
        Self {
            num: v as i128,
            den: 1,
        }
    }

    pub fn is_zero(self) -> bool {
        self.num == 0
    }

    pub fn is_pos(self) -> bool {
        self.num > 0
    }

    pub fn is_nonneg(self) -> bool {
        self.num >= 0
    }

    pub fn in_unit(self) -> bool {
        if self.num < 0 {
            return false;
        }
        if let (Ok(n), Ok(d)) = (u64::try_from(self.num), u64::try_from(self.den)) {
            return jaquay_kernel::v1::rat_u64_in_unit(n, d);
        }
        self.den != 0 && self.num.unsigned_abs() <= self.den
    }

    pub fn checked_add(self, rhs: Self) -> Result<Self, String> {
        let g = gcd_u128(self.den, rhs.den);
        let ld = i128::try_from(self.den / g).map_err(|_| "rational add den overflow".to_string())?;
        let rd = i128::try_from(rhs.den / g).map_err(|_| "rational add den overflow".to_string())?;
        let t1 = self
            .num
            .checked_mul(rd)
            .ok_or_else(|| "rational add overflow".to_string())?;
        let t2 = rhs
            .num
            .checked_mul(ld)
            .ok_or_else(|| "rational add overflow".to_string())?;
        let num = t1
            .checked_add(t2)
            .ok_or_else(|| "rational add overflow".to_string())?;
        let den = (self.den / g)
            .checked_mul(rhs.den)
            .ok_or_else(|| "rational add den overflow".to_string())?;
        Self::new(num, den)
    }

    pub fn checked_sub(self, rhs: Self) -> Result<Self, String> {
        let neg_num = rhs
            .num
            .checked_neg()
            .ok_or_else(|| "rational sub overflow".to_string())?;
        self.checked_add(Self {
            num: neg_num,
            den: rhs.den,
        })
    }

    pub fn checked_mul(self, rhs: Self) -> Result<Self, String> {
        if self.num == 0 || rhs.num == 0 {
            return Ok(Self::ZERO);
        }
        // Cross-cancel before multiplying to minimize intermediate bit-width.
        let g1 = gcd_u128(self.num.unsigned_abs(), rhs.den);
        let g2 = gcd_u128(rhs.num.unsigned_abs(), self.den);
        let g1_i = i128::try_from(g1).map_err(|_| "rational mul overflow".to_string())?;
        let g2_i = i128::try_from(g2).map_err(|_| "rational mul overflow".to_string())?;
        let n1 = self.num / g1_i;
        let n2 = rhs.num / g2_i;
        let d1 = self.den / g2;
        let d2 = rhs.den / g1;
        let num = n1
            .checked_mul(n2)
            .ok_or_else(|| "rational mul num overflow".to_string())?;
        let den = d1
            .checked_mul(d2)
            .ok_or_else(|| "rational mul den overflow".to_string())?;
        Self::new(num, den)
    }

    pub fn checked_div(self, rhs: Self) -> Result<Self, String> {
        if rhs.num == 0 {
            return Err("rational division by zero".into());
        }
        let inv_num = if rhs.num < 0 {
            -(i128::try_from(rhs.den).map_err(|_| "rational div overflow".to_string())?)
        } else {
            i128::try_from(rhs.den).map_err(|_| "rational div overflow".to_string())?
        };
        let inv = Self::new(inv_num, rhs.num.unsigned_abs())?;
        self.checked_mul(inv)
    }

    pub fn checked_le(self, rhs: Self) -> Result<bool, String> {
        if self.den == 0 || rhs.den == 0 {
            return Err("rational denominator must be > 0".into());
        }
        if let (Ok(n1), Ok(d1), Ok(n2), Ok(d2)) = (
            u64::try_from(self.num),
            u64::try_from(self.den),
            u64::try_from(rhs.num),
            u64::try_from(rhs.den),
        ) {
            return Ok(jaquay_kernel::v1::rat_u64_le(n1, d1, n2, d2));
        }
        let ld = i128::try_from(self.den).map_err(|_| "rational cmp den overflow".to_string())?;
        let rd = i128::try_from(rhs.den).map_err(|_| "rational cmp den overflow".to_string())?;
        let lhs_prod = self
            .num
            .checked_mul(rd)
            .ok_or_else(|| "rational cmp overflow".to_string())?;
        let rhs_prod = rhs
            .num
            .checked_mul(ld)
            .ok_or_else(|| "rational cmp overflow".to_string())?;
        Ok(lhs_prod <= rhs_prod)
    }

    pub fn checked_eqv(self, rhs: Self) -> Result<bool, String> {
        if self.den == 0 || rhs.den == 0 {
            return Err("rational denominator must be > 0".into());
        }
        if let (Ok(n1), Ok(d1), Ok(n2), Ok(d2)) = (
            u64::try_from(self.num),
            u64::try_from(self.den),
            u64::try_from(rhs.num),
            u64::try_from(rhs.den),
        ) {
            return Ok(jaquay_kernel::v1::rat_u64_eq(n1, d1, n2, d2));
        }
        let ld = i128::try_from(self.den).map_err(|_| "rational eqv den overflow".to_string())?;
        let rd = i128::try_from(rhs.den).map_err(|_| "rational eqv den overflow".to_string())?;
        let lhs_prod = self
            .num
            .checked_mul(rd)
            .ok_or_else(|| "rational eqv overflow".to_string())?;
        let rhs_prod = rhs
            .num
            .checked_mul(ld)
            .ok_or_else(|| "rational eqv overflow".to_string())?;
        Ok(lhs_prod == rhs_prod)
    }

    /// Exact largest multiple of `1/den` that is `<= self`.
    pub fn floor_with_den(self, den: u128) -> Result<Self, String> {
        if den == 0 {
            return Err("quantization denominator must be > 0".into());
        }
        let d_i = i128::try_from(den).map_err(|_| "quantization den overflow".to_string())?;
        let sd_i = i128::try_from(self.den).map_err(|_| "quantization den overflow".to_string())?;
        let scaled = self
            .num
            .checked_mul(d_i)
            .ok_or_else(|| "floor_with_den overflow".to_string())?;
        let q = scaled.div_euclid(sd_i);
        Self::new(q, den)
    }

    /// Exact smallest multiple of `1/den` that is `>= self`.
    pub fn ceil_with_den(self, den: u128) -> Result<Self, String> {
        if den == 0 {
            return Err("quantization denominator must be > 0".into());
        }
        let d_i = i128::try_from(den).map_err(|_| "quantization den overflow".to_string())?;
        let sd_i = i128::try_from(self.den).map_err(|_| "quantization den overflow".to_string())?;
        let scaled = self
            .num
            .checked_mul(d_i)
            .ok_or_else(|| "ceil_with_den overflow".to_string())?;
        let q = scaled.div_euclid(sd_i);
        let r = scaled.rem_euclid(sd_i);
        let num = if r == 0 {
            q
        } else {
            q.checked_add(1)
                .ok_or_else(|| "ceil_with_den overflow".to_string())?
        };
        Self::new(num, den)
    }

    /// Untrusted `f64` seed quantized downward to `[0, 1]` with denominator `den`.
    pub fn from_f64_unit_floor(v: f64, den: u128) -> Self {
        if !v.is_finite() || v <= 0.0 {
            return Self::ZERO;
        }
        if v >= 1.0 {
            return Self::ONE;
        }
        let k = (v * (den as f64)).floor().clamp(0.0, den as f64) as i128;
        Self::new(k, den).unwrap_or(Self::ZERO)
    }

    /// Untrusted `f64` seed quantized upward to `[0, 1]` with denominator `den`.
    pub fn from_f64_unit_ceil(v: f64, den: u128) -> Self {
        if !v.is_finite() || v <= 0.0 {
            return Self::ZERO;
        }
        if v >= 1.0 {
            return Self::ONE;
        }
        let k = (v * (den as f64)).ceil().clamp(0.0, den as f64) as i128;
        Self::new(k, den).unwrap_or(Self::ONE)
    }

    /// Untrusted non-negative `f64` seed (may be `> 1`, e.g. occupation measure `nu`) quantized downward.
    pub fn from_f64_nonneg_floor(v: f64, den: u128) -> Result<Self, String> {
        if !v.is_finite() || v <= 0.0 {
            return Ok(Self::ZERO);
        }
        let scaled = (v * (den as f64)).floor();
        if scaled > (i64::MAX as f64) {
            return Err(format!("occupation measure {v} exceeds quantization range"));
        }
        Self::new(scaled as i128, den)
    }

    pub fn to_f64(self) -> f64 {
        (self.num as f64) / (self.den as f64)
    }
}

impl Serialize for Rat {
    fn serialize<S: Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        let num = i64::try_from(self.num).map_err(|_| {
            serde::ser::Error::custom(format!("rational numerator {} exceeds i64 range", self.num))
        })?;
        let den = u64::try_from(self.den).map_err(|_| {
            serde::ser::Error::custom(format!("rational denominator {} exceeds u64 range", self.den))
        })?;
        (num, den).serialize(serializer)
    }
}

impl<'de> Deserialize<'de> for Rat {
    fn deserialize<D: Deserializer<'de>>(deserializer: D) -> Result<Self, D::Error> {
        let (num, den) = <(i64, u64)>::deserialize(deserializer)?;
        if den == 0 {
            return Err(serde::de::Error::custom("rational denominator must be > 0"));
        }
        Ok(Self {
            num: num as i128,
            den: den as u128,
        })
    }
}

/// Sparse transition entry `[to_or_cat, num, den]` matching `Main.lean`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct RatEdge {
    pub target: usize,
    pub prob: Rat,
}

impl Serialize for RatEdge {
    fn serialize<S: Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        let num = i64::try_from(self.prob.num).map_err(|_| {
            serde::ser::Error::custom(format!(
                "edge rational numerator {} exceeds i64 range",
                self.prob.num
            ))
        })?;
        let den = u64::try_from(self.prob.den).map_err(|_| {
            serde::ser::Error::custom(format!(
                "edge rational denominator {} exceeds u64 range",
                self.prob.den
            ))
        })?;
        (self.target, num, den).serialize(serializer)
    }
}

impl<'de> Deserialize<'de> for RatEdge {
    fn deserialize<D: Deserializer<'de>>(deserializer: D) -> Result<Self, D::Error> {
        let (target, num, den) = <(usize, i64, u64)>::deserialize(deserializer)?;
        if den == 0 {
            return Err(serde::de::Error::custom("edge rational denominator must be > 0"));
        }
        Ok(Self {
            target,
            prob: Rat {
                num: num as i128,
                den: den as u128,
            },
        })
    }
}

// ---------------------------------------------------------------------------
// 2. Certificate Data Structures (Schema v1 — Direct Parity with `Main.lean`)
// ---------------------------------------------------------------------------

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum MdpOptMode {
    Max,
    Min,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum ThresholdOp {
    Ge,
    Le,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
pub struct ThresholdSpec {
    pub op: ThresholdOp,
    pub num: i64,
    pub den: u64,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct SafetyCert {
    pub label: String,
    pub n: usize,
    pub init: Vec<bool>,
    pub adj: Vec<Vec<usize>>,
    pub prop: Vec<bool>,
    pub inv: Vec<bool>,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct SafetyRefutationCert {
    pub label: String,
    pub n: usize,
    pub init: Vec<bool>,
    pub adj: Vec<Vec<usize>>,
    pub prop: Vec<bool>,
    pub trace: Vec<usize>,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct NoSoftlockCert {
    pub label: String,
    pub n: usize,
    pub init: Vec<bool>,
    pub adj: Vec<Vec<usize>>,
    pub ended: Vec<bool>,
    pub goal: Vec<bool>,
    pub inv: Vec<bool>,
    pub win: Vec<bool>,
    pub rank: Vec<usize>,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct NoSoftlockRefutationCert {
    pub label: String,
    pub n: usize,
    pub init: Vec<bool>,
    pub adj: Vec<Vec<usize>>,
    pub ended: Vec<bool>,
    pub goal: Vec<bool>,
    pub trap: Vec<bool>,
    pub trace: Vec<usize>,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct DeadlockFreeCert {
    pub label: String,
    pub n: usize,
    pub init: Vec<bool>,
    pub adj: Vec<Vec<usize>>,
    pub unless: Vec<bool>,
    pub inv: Vec<bool>,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct DeadlockFreeRefutationCert {
    pub label: String,
    pub n: usize,
    pub init: Vec<bool>,
    pub adj: Vec<Vec<usize>>,
    pub unless: Vec<bool>,
    pub trace: Vec<usize>,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct MdpSiviCert {
    pub label: String,
    pub n: usize,
    pub init: Vec<usize>,
    pub actions: Vec<Vec<Vec<RatEdge>>>,
    pub target: Vec<bool>,
    pub mode: MdpOptMode,
    pub lo: Vec<Rat>,
    pub hi: Vec<Rat>,
    pub policy: Vec<usize>,
    pub rank: Vec<usize>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub threshold: Option<ThresholdSpec>,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct MdpSiviRefutationCert {
    pub label: String,
    pub n: usize,
    pub init: Vec<usize>,
    pub actions: Vec<Vec<Vec<RatEdge>>>,
    pub target: Vec<bool>,
    pub mode: MdpOptMode,
    pub lo: Vec<Rat>,
    pub hi: Vec<Rat>,
    pub policy: Vec<usize>,
    pub rank: Vec<usize>,
    pub threshold: ThresholdSpec,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct CertFairClause {
    pub kind: String,
    pub acts: Vec<usize>,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct FairLassoRefutationCert {
    pub label: String,
    pub n: usize,
    pub init: Vec<bool>,
    pub edges: Vec<[usize; 3]>,
    pub fairness: Vec<CertFairClause>,
    pub prop: String,
    pub q: Vec<bool>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub p: Option<Vec<bool>>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub p_idx: Option<usize>,
    pub stem: Vec<[usize; 2]>,
    pub cycle: Vec<[usize; 2]>,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct DeadlockStemRefutationCert {
    pub label: String,
    pub n: usize,
    pub init: Vec<bool>,
    pub edges: Vec<[usize; 3]>,
    pub prop: String,
    pub q: Vec<bool>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub p: Option<Vec<bool>>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub p_idx: Option<usize>,
    pub stem: Vec<[usize; 2]>,
    pub end_state: usize,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct ForwardAbsorptionCert {
    pub label: String,
    pub n: usize,
    pub m: usize,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub category_labels: Vec<String>,
    pub alpha: Vec<Rat>,
    pub alpha_abs: Vec<Rat>,
    pub q_edges: Vec<Vec<RatEdge>>,
    pub r_edges: Vec<Vec<RatEdge>>,
    pub nu: Vec<Rat>,
    pub acc: Vec<Rat>,
    pub rem: Rat,
    pub claim_lo: Vec<Rat>,
    pub claim_hi: Vec<Rat>,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
#[serde(tag = "cert_kind", rename_all = "snake_case")]
pub enum Certificate {
    Safety(SafetyCert),
    SafetyRefutation(SafetyRefutationCert),
    NoSoftlock(NoSoftlockCert),
    NoSoftlockRefutation(NoSoftlockRefutationCert),
    DeadlockFree(DeadlockFreeCert),
    DeadlockFreeRefutation(DeadlockFreeRefutationCert),
    MdpSivi(MdpSiviCert),
    MdpSiviRefutation(MdpSiviRefutationCert),
    FairLassoRefutation(FairLassoRefutationCert),
    DeadlockStemRefutation(DeadlockStemRefutationCert),
    ForwardAbsorption(ForwardAbsorptionCert),
}

impl Certificate {
    pub fn label(&self) -> &str {
        match self {
            Certificate::Safety(c) => &c.label,
            Certificate::SafetyRefutation(c) => &c.label,
            Certificate::NoSoftlock(c) => &c.label,
            Certificate::NoSoftlockRefutation(c) => &c.label,
            Certificate::DeadlockFree(c) => &c.label,
            Certificate::DeadlockFreeRefutation(c) => &c.label,
            Certificate::MdpSivi(c) => &c.label,
            Certificate::MdpSiviRefutation(c) => &c.label,
            Certificate::FairLassoRefutation(c) => &c.label,
            Certificate::DeadlockStemRefutation(c) => &c.label,
            Certificate::ForwardAbsorption(c) => &c.label,
        }
    }

    pub fn kind_str(&self) -> &'static str {
        match self {
            Certificate::Safety(_) => "safety",
            Certificate::SafetyRefutation(_) => "safety_refutation",
            Certificate::NoSoftlock(_) => "no_softlock",
            Certificate::NoSoftlockRefutation(_) => "no_softlock_refutation",
            Certificate::DeadlockFree(_) => "deadlock_free",
            Certificate::DeadlockFreeRefutation(_) => "deadlock_free_refutation",
            Certificate::MdpSivi(_) => "mdp_sivi",
            Certificate::MdpSiviRefutation(_) => "mdp_sivi_refutation",
            Certificate::FairLassoRefutation(_) => "fair_lasso_refutation",
            Certificate::DeadlockStemRefutation(_) => "deadlock_stem_refutation",
            Certificate::ForwardAbsorption(_) => "forward_absorption",
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct OmittedProperty {
    pub label: String,
    pub kind: String,
    pub reason: String,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct CertificateBundle {
    pub schema_version: u32,
    pub source_command: String,
    pub states_explored: usize,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub assumptions: Vec<String>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub omitted_properties: Vec<OmittedProperty>,
    pub certificates: Vec<Certificate>,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct CertVerifyResult {
    pub label: String,
    pub cert_kind: String,
    pub valid: bool,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub detail: Option<String>,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct BundleVerifyReport {
    pub backend: String,
    pub all_valid: bool,
    pub total: usize,
    pub passed: usize,
    pub failed: usize,
    pub results: Vec<CertVerifyResult>,
}

// ---------------------------------------------------------------------------
// 3. Exact Rational MDP / DTMC Model Extraction (Zero `f64` Model Error)
// ---------------------------------------------------------------------------

#[derive(Debug, Clone)]
pub struct ExactMdpAction {
    pub key: PlayerActionKey,
    pub transitions: Vec<RatEdge>,
}

/// Finite MDP with exact rational transition distributions extracted directly from IR weights.
#[derive(Debug, Clone)]
pub struct ExactMdp {
    pub num_states: usize,
    init_states: Vec<usize>,
    actions: Vec<Vec<ExactMdpAction>>,
    parent_region: Vec<Option<u16>>,
}

fn check_outcomes_weight_exact(
    prog: &CompiledProgram,
    outcomes: &[String],
    outcome_weights: &[(u64, u64)],
) -> Result<Rat, String> {
    if !outcome_weights.is_empty() {
        let mut w = Rat::ONE;
        for &(num, den) in outcome_weights {
            if den == 0 {
                return Err("inline check dynamic weight has zero denominator".into());
            }
            let factor = Rat::new(num as i128, den as u128)?;
            w = w.checked_mul(factor)?;
        }
        return Ok(w);
    }
    let mut w = Rat::ONE;
    for tag in outcomes {
        if let Some((chk_name, res)) = tag.rsplit_once("::") {
            let (p_num, p_den) = prog
                .inline_checks
                .iter()
                .find(|c| c.name == chk_name)
                .and_then(|c| c.pass_prob)
                .filter(|&(_, den)| den > 0)
                .unwrap_or((1, 2));
            let factor = match res {
                "Pass" => Rat::new(p_num as i128, p_den as u128)?,
                "Fail" => {
                    let fail_num = p_den
                        .checked_sub(p_num)
                        .ok_or_else(|| format!("inline check '{chk_name}' has pass_prob > 1"))?;
                    Rat::new(fail_num as i128, p_den as u128)?
                }
                _ => Rat::ONE,
            };
            w = w.checked_mul(factor)?;
        }
    }
    Ok(w)
}

fn edge_player_key_and_weight_exact(
    prog: &CompiledProgram,
    lbl: &TransitionLabel,
) -> Result<(PlayerActionKey, Rat), String> {
    match lbl {
        TransitionLabel::Move { to, .. } => Ok((PlayerActionKey::Move { to: *to }, Rat::ONE)),
        TransitionLabel::Action {
            action_id,
            branch,
            args,
            ..
        } => {
            let w = match branch {
                Some(b) => Rat::from_u64(prog.actions[*action_id as usize].branch_weight(b)),
                None => Rat::ONE,
            };
            Ok((
                PlayerActionKey::Action {
                    action_id: *action_id,
                    args: args.clone(),
                },
                w,
            ))
        }
        TransitionLabel::EnterDialogue {
            node_id,
            outcomes,
            outcome_weights,
        } => Ok((
            PlayerActionKey::EnterDialogue { node_id: *node_id },
            check_outcomes_weight_exact(prog, outcomes, outcome_weights)?,
        )),
        TransitionLabel::ChooseDialogue {
            node_id,
            choice_idx,
            outcomes,
            outcome_weights,
            ..
        } => Ok((
            PlayerActionKey::ChooseDialogue {
                node_id: *node_id,
                choice_idx: *choice_idx,
            },
            check_outcomes_weight_exact(prog, outcomes, outcome_weights)?,
        )),
    }
}

impl ExactMdp {
    pub fn from_graph(prog: &CompiledProgram, graph: &StateGraph) -> Result<Self, String> {
        let n = graph.states.len();
        let mut actions = Vec::with_capacity(n);
        let mut parent_region = vec![None; n];

        for (sid, parent_slot) in parent_region.iter_mut().enumerate() {
            if let Some((pid, _)) = graph.parent[sid] {
                *parent_slot = jaquay_ir::current_region(prog, &graph.states[pid]);
            }
            let mut grouped: BTreeMap<PlayerActionKey, Vec<(usize, Rat)>> = BTreeMap::new();
            for (lbl, next_id) in &graph.edges[sid] {
                let (key, w) = edge_player_key_and_weight_exact(prog, lbl)?;
                grouped.entry(key).or_default().push((*next_id, w));
            }
            let mut state_acts = Vec::with_capacity(grouped.len());
            for (key, raw_edges) in grouped {
                let mut agg: BTreeMap<usize, Rat> = BTreeMap::new();
                let mut total = Rat::ZERO;
                for (tgt, w) in raw_edges {
                    if w.is_pos() {
                        let entry = agg.entry(tgt).or_insert(Rat::ZERO);
                        *entry = entry.checked_add(w)?;
                        total = total.checked_add(w)?;
                    }
                }
                if !total.is_pos() {
                    continue;
                }
                let mut transitions = Vec::with_capacity(agg.len());
                for (t, w) in agg {
                    transitions.push(RatEdge {
                        target: t,
                        prob: w.checked_div(total)?,
                    });
                }
                state_acts.push(ExactMdpAction { key, transitions });
            }
            actions.push(state_acts);
        }

        Ok(Self {
            num_states: n,
            init_states: (0..graph.num_roots).collect(),
            actions,
            parent_region,
        })
    }

    pub fn from_raw_actions(
        num_states: usize,
        init_states: Vec<usize>,
        actions: Vec<Vec<Vec<RatEdge>>>,
    ) -> Self {
        let wrapped = actions
            .into_iter()
            .map(|s_acts| {
                s_acts
                    .into_iter()
                    .enumerate()
                    .map(|(idx, transitions)| ExactMdpAction {
                        key: PlayerActionKey::Move { to: idx as u16 },
                        transitions,
                    })
                    .collect()
            })
            .collect();
        Self {
            num_states,
            init_states,
            actions: wrapped,
            parent_region: vec![None; num_states],
        }
    }

    pub fn to_f64_mdp(&self) -> MdpModel {
        let acts = self
            .actions
            .iter()
            .map(|s_acts| {
                s_acts
                    .iter()
                    .map(|a| MdpAction {
                        key: a.key.clone(),
                        transitions: a
                            .transitions
                            .iter()
                            .map(|e| (e.target, e.prob.to_f64()))
                            .collect(),
                    })
                    .collect()
            })
            .collect();
        MdpModel::from_actions(self.num_states, self.init_states.clone(), acts)
    }

    pub fn policy_action_weights(
        &self,
        sid: usize,
        policy: PolicyKind,
    ) -> Result<Vec<(&ExactMdpAction, Rat)>, String> {
        let acts = &self.actions[sid];
        if acts.is_empty() {
            return Ok(Vec::new());
        }
        let chosen: Vec<&ExactMdpAction> = match policy {
            PolicyKind::Uniform => acts.iter().collect(),
            PolicyKind::UniformNoBacktrack => {
                if let Some(prev_r) = self.parent_region[sid] {
                    let filtered: Vec<&ExactMdpAction> = acts
                        .iter()
                        .filter(|a| !matches!(a.key, PlayerActionKey::Move { to } if to == prev_r))
                        .collect();
                    if filtered.is_empty() {
                        acts.iter().collect()
                    } else {
                        filtered
                    }
                } else {
                    acts.iter().collect()
                }
            }
        };
        let inv_k = Rat::new(1, chosen.len() as u128)?;
        Ok(chosen.into_iter().map(|a| (a, inv_k)).collect())
    }

    pub fn induce_dtmc(&self, policy: PolicyKind) -> Result<Self, String> {
        let mut dtmc_actions = Vec::with_capacity(self.num_states);
        for sid in 0..self.num_states {
            let chosen = self.policy_action_weights(sid, policy)?;
            if chosen.is_empty() {
                dtmc_actions.push(Vec::new());
                continue;
            }
            let mut merged: BTreeMap<usize, Rat> = BTreeMap::new();
            for (act, w_act) in chosen {
                for edge in &act.transitions {
                    let contrib = w_act.checked_mul(edge.prob)?;
                    let entry = merged.entry(edge.target).or_insert(Rat::ZERO);
                    *entry = entry.checked_add(contrib)?;
                }
            }
            let transitions: Vec<RatEdge> = merged
                .into_iter()
                .filter(|(_, p)| p.is_pos())
                .map(|(target, prob)| RatEdge { target, prob })
                .collect();
            if transitions.is_empty() {
                dtmc_actions.push(Vec::new());
            } else {
                dtmc_actions.push(vec![ExactMdpAction {
                    key: PlayerActionKey::PolicyCombined,
                    transitions,
                }]);
            }
        }
        Ok(Self {
            num_states: self.num_states,
            init_states: self.init_states.clone(),
            actions: dtmc_actions,
            parent_region: self.parent_region.clone(),
        })
    }

    pub fn with_absorbing(&self, absorbing: &[bool]) -> Self {
        let mut actions = self.actions.clone();
        for (sid, &abs) in absorbing.iter().enumerate() {
            if abs && sid < actions.len() {
                actions[sid].clear();
            }
        }
        Self {
            num_states: self.num_states,
            init_states: self.init_states.clone(),
            actions,
            parent_region: self.parent_region.clone(),
        }
    }

    pub fn init_states(&self) -> &[usize] {
        &self.init_states
    }

    pub fn state_actions(&self, sid: usize) -> &[ExactMdpAction] {
        &self.actions[sid]
    }

    pub fn uniform_init_weight(&self) -> Result<Rat, String> {
        if self.init_states.is_empty() {
            return Err("empty initial state set".into());
        }
        Rat::new(1, self.init_states.len() as u128)
    }

    pub fn raw_actions(&self) -> Vec<Vec<Vec<RatEdge>>> {
        self.actions
            .iter()
            .map(|s_acts| s_acts.iter().map(|a| a.transitions.clone()).collect())
            .collect()
    }
}


mod emit;
mod verify;

pub use emit::{
    build_forward_absorption_cert, build_mdp_sivi_cert, build_no_softlock_cert,
    build_safety_or_refutation_cert, emit_blindspots_certificates, emit_check_certificates,
    emit_stats_certificates,
};
pub use verify::{
    default_lean_oracle_path, run_lean_oracle_batch, verify_bundle_lean, verify_bundle_rust,
    verify_certificate_rust,
};
