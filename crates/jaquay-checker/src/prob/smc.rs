//! Anytime-valid sequential Statistical Model Checking (SMC) for JaquayScript (Issue #15).
//!
//! Uses distribution-free **Waudby-Smith–Ramdas predictable plug-in betting supermartingales**
//! and running-intersection confidence sequences valid at arbitrary stopping times via **Ville's
//! inequality**:
//!
//!   `P(exists t >= 1 : p* not in [L_t, U_t]) <= alpha`
//!
//! Hard-Core Guarantees:
//! - **Zero parametric approximations:** Never uses Gaussian/Wald/t-intervals or Platt scaling.
//! - **Exact monotonicity & running intersection:** `0 <= L_{t-1} <= L_t <= U_t <= U_{t-1} <= 1`.
//! - **Conservative horizon truncation:** Rollouts that hit `max_steps` before reaching either
//!   target or a terminal/absorbing state feed `x_lo = 0` to the lower-bound supermartingale and
//!   `x_hi = 1` to the upper-bound supermartingale, preserving unbounded-horizon validity.
//! - **Exact DTMC parity with `stats.rs`:** Under `NoOpOracle` and `PolicyKind::Uniform`, chance
//!   weighting shares [`crate::stats::edge_player_key_and_weight`] identically.
//! - **Honest verdicts:** Verdicts are strictly typed as [`SmcVerdict`] and never conflated with
//!   exhaustive formal proofs.

use crate::host_oracle::{
    CombinedStep, HostFinding, HostStateOracle, NoOpOracle, replay_combined_trace,
    shrink_combined_trace,
};
use crate::stats::{
    PlayerActionKey, PolicyKind, ProbInterval, edge_player_key_and_weight, eval_observables_tuple,
};
use crate::{PropertyReport, Verdict};
use jaquay_ir::{
    CompiledProgram, EvalCtx, IrExpr, IrProperty, IrType, ProbBoundOp, StepOutput, TransitionLabel,
    WorldState, eval_bool_with_nav, expr_uses_nav, open_nav_adjacency, step_all_enabled,
};
use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, HashSet};

/// Safe betting truncation constant `c in (0, 1)` ensuring every multiplicative wealth factor
/// satisfies `1 + lambda * (X - m) >= 1 - c = 0.25 > 0` for all `X, m in [0, 1]`.
const BET_TRUNCATION: f64 = 0.75;

/// Conservative floating-point guard added to log rejection thresholds (`ln(threshold) + guard`).
const FP_LOG_GUARD: f64 = 1e-12;

/// Direction of a one-sided betting supermartingale test.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum TestDirection {
    /// Rejects composite null `H0: E[X] <= m` (proves `p > m`; builds lower confidence bound).
    GreaterThanNull,
    /// Rejects composite null `H0: E[X] >= m` (proves `p < m`; builds upper confidence bound).
    LessThanNull,
}

/// Exact nonnegative predictable plug-in betting supermartingale (`BettingEProcess`) testing a
/// single composite null (`E[X] <= null_mean` or `E[X] >= null_mean`) in `O(1)` time/memory per
/// observation.
///
/// By Ville's inequality, for every distribution on `[0, 1]` satisfying the null:
///   `P(exists t >= 1 : E_t >= 1 / alpha) <= alpha`.
#[derive(Debug, Clone)]
pub struct BettingEProcess {
    null_mean: f64,
    direction: TestDirection,
    alpha: f64,
    n: usize,
    sum_y: f64,
    sum_sq_dev: f64,
    log_wealth: f64,
    max_log_wealth: f64,
    infinite_wealth: bool,
}

impl BettingEProcess {
    /// Creates a new `BettingEProcess` for `null_mean in [0, 1]` at significance level
    /// `alpha in (0, 1)`.
    pub fn new(null_mean: f64, direction: TestDirection, alpha: f64) -> Result<Self, String> {
        if !(0.0..=1.0).contains(&null_mean) || !null_mean.is_finite() {
            return Err(format!("null_mean must be in [0, 1], got {null_mean}"));
        }
        if !(0.0 < alpha && alpha < 1.0) || !alpha.is_finite() {
            return Err(format!("alpha must be in (0, 1), got {alpha}"));
        }
        Ok(Self {
            null_mean,
            direction,
            alpha,
            n: 0,
            sum_y: 0.0,
            sum_sq_dev: 0.0,
            log_wealth: 0.0,
            max_log_wealth: 0.0,
            infinite_wealth: false,
        })
    }

    /// Updates the supermartingale with one bounded observation `x in [0, 1]`.
    pub fn update(&mut self, x: f64) {
        let x_clamped = x.clamp(0.0, 1.0);
        // Map LessThanNull onto GreaterThanNull via exact symmetry Y = 1 - X, m' = 1 - m.
        let (y, m) = match self.direction {
            TestDirection::GreaterThanNull => (x_clamped, self.null_mean),
            TestDirection::LessThanNull => (1.0 - x_clamped, 1.0 - self.null_mean),
        };

        let t = (self.n + 1) as f64;
        // Strictly F_{t-1}-measurable plug-in mean and variance (Waudby-Smith & Ramdas 2024).
        let mu_hat = (0.5 + self.sum_y) / t;
        let var_hat = (0.25 + self.sum_sq_dev) / t;
        let lambda_dot =
            ((2.0 * (1.0 / self.alpha).ln()) / (var_hat * t * (t + 1.0).ln())).sqrt();

        self.n += 1;
        self.sum_y += y;
        let dev = y - mu_hat;
        self.sum_sq_dev += dev * dev;

        if self.infinite_wealth {
            return;
        }
        if m <= 0.0 {
            if y > 0.0 {
                self.infinite_wealth = true;
                self.log_wealth = f64::INFINITY;
                self.max_log_wealth = f64::INFINITY;
            }
            return;
        }
        let lambda = lambda_dot.min(BET_TRUNCATION / m);
        let factor = 1.0 + lambda * (y - m);
        debug_assert!(factor >= 1.0 - BET_TRUNCATION - 1e-12);
        self.log_wealth += factor.max(1e-15).ln();
        if self.log_wealth > self.max_log_wealth {
            self.max_log_wealth = self.log_wealth;
        }
    }

    /// Number of observations ingested so far.
    pub fn count(&self) -> usize {
        self.n
    }

    /// Running maximum e-value `sup_{s <= t} E_s` (valid as a test martingale statistic under
    /// Ville's inequality).
    pub fn e_value(&self) -> f64 {
        if self.infinite_wealth || self.max_log_wealth > 700.0 {
            f64::INFINITY
        } else {
            self.max_log_wealth.exp()
        }
    }

    /// Running maximum log e-value `sup_{s <= t} ln(E_s)`.
    pub fn max_log_e_value(&self) -> f64 {
        self.max_log_wealth
    }

    /// Returns `true` iff the supermartingale has crossed `1 / alpha` (conservative FP guard).
    pub fn rejected(&self) -> bool {
        self.infinite_wealth || self.max_log_wealth >= (1.0 / self.alpha).ln() + FP_LOG_GUARD
    }
}

/// Internal one-sided predictable betting sequence storing `(y_i, lambda_dot_i)` so exact
/// log-wealth can be bisected over `m in [0, 1]` without grid discretization error.
#[derive(Debug, Clone)]
struct OneSidedBoundTracker {
    half_alpha: f64,
    sum_y: f64,
    sum_sq_dev: f64,
    any_positive: bool,
    obs: Vec<(f64, f64)>,
    best_lower: f64,
}

impl OneSidedBoundTracker {
    fn new(half_alpha: f64) -> Self {
        Self {
            half_alpha,
            sum_y: 0.0,
            sum_sq_dev: 0.0,
            any_positive: false,
            obs: Vec::new(),
            best_lower: 0.0,
        }
    }

    fn update(&mut self, y: f64) {
        let y_c = y.clamp(0.0, 1.0);
        let t = (self.obs.len() + 1) as f64;
        let mu_hat = (0.5 + self.sum_y) / t;
        let var_hat = (0.25 + self.sum_sq_dev) / t;
        // Notice: `lambda_dot` is strictly F_{t-1}-measurable and independent of `m`.
        let lambda_dot =
            ((2.0 * (1.0 / self.half_alpha).ln()) / (var_hat * t * (t + 1.0).ln())).sqrt();

        self.obs.push((y_c, lambda_dot));
        if y_c > 0.0 {
            self.any_positive = true;
        }
        self.sum_y += y_c;
        let dev = y_c - mu_hat;
        self.sum_sq_dev += dev * dev;
    }

    /// Evaluates `ln K_t^+(m)`. Guaranteed monotonically non-increasing in `m in [0, 1]`.
    fn log_wealth_at(&self, m: f64) -> f64 {
        if m <= 0.0 {
            return if self.any_positive {
                f64::INFINITY
            } else {
                0.0
            };
        }
        let max_lam = BET_TRUNCATION / m;
        let mut acc = 0.0f64;
        for &(y, lam_dot) in &self.obs {
            let lam = lam_dot.min(max_lam);
            let factor = 1.0 + lam * (y - m);
            acc += factor.max(1e-15).ln();
        }
        acc
    }

    /// Recomputes the exact current lower bound `sup { m in [0, 1] : ln K_t^+(m) >= ln(1/half_alpha) }`
    /// via 44-step bisection (`< 1e-13` accuracy) and intersects with `self.best_lower`.
    fn refresh_lower_bound(&mut self) -> f64 {
        if self.obs.is_empty() || !self.any_positive {
            return self.best_lower;
        }
        let log_thresh = (1.0 / self.half_alpha).ln() + FP_LOG_GUARD;
        // Fast skip if current wealth at `best_lower` doesn't even exceed threshold.
        if self.best_lower > 0.0 && self.log_wealth_at(self.best_lower) < log_thresh {
            return self.best_lower;
        }
        let mut lo = self.best_lower;
        let mut hi = 1.0f64;
        for _ in 0..44 {
            let mid = 0.5 * (lo + hi);
            if self.log_wealth_at(mid) >= log_thresh {
                lo = mid;
            } else {
                hi = mid;
            }
        }
        if lo > self.best_lower {
            self.best_lower = lo;
        }
        self.best_lower
    }
}

/// Anytime-valid two-sided running-intersection confidence sequence `[L_t, U_t] ⊆ [0, 1]`
/// built from two exact one-sided Waudby-Smith–Ramdas betting supermartingales at level `alpha/2`
/// each.
///
/// Supports conservative interval-valued observations `(x_lo, x_hi)` (`0 <= x_lo <= x <= x_hi <= 1`)
/// for horizon-truncated rollouts without losing unbounded-horizon validity.
#[derive(Debug, Clone)]
pub struct ConfidenceSequence {
    alpha: f64,
    n: usize,
    sum_lo: f64,
    sum_hi: f64,
    horizon_truncated: usize,
    lower_tracker: OneSidedBoundTracker,
    upper_flipped_tracker: OneSidedBoundTracker,
    last_refreshed_n: usize,
}

impl ConfidenceSequence {
    /// Creates a new anytime-valid confidence sequence at significance level `alpha in (0, 1)`.
    pub fn new(alpha: f64) -> Result<Self, String> {
        if !(0.0 < alpha && alpha < 1.0) || !alpha.is_finite() {
            return Err(format!("alpha must be in (0, 1), got {alpha}"));
        }
        let half = 0.5 * alpha;
        Ok(Self {
            alpha,
            n: 0,
            sum_lo: 0.0,
            sum_hi: 0.0,
            horizon_truncated: 0,
            lower_tracker: OneSidedBoundTracker::new(half),
            upper_flipped_tracker: OneSidedBoundTracker::new(half),
            last_refreshed_n: 0,
        })
    }

    /// Ingests an exact bounded observation `x in [0, 1]`.
    pub fn update(&mut self, x: f64) {
        let xc = x.clamp(0.0, 1.0);
        self.update_bounds_obs(xc, xc, false);
    }

    /// Ingests a conservative interval observation `0 <= x_lo <= x <= x_hi <= 1`
    /// (e.g., `(0.0, 1.0)` for a horizon-truncated rollout).
    pub fn update_bounds_obs(&mut self, x_lo: f64, x_hi: f64, was_horizon_truncated: bool) {
        let lo = x_lo.clamp(0.0, 1.0);
        let hi = x_hi.clamp(lo, 1.0);
        self.n += 1;
        self.sum_lo += lo;
        self.sum_hi += hi;
        if was_horizon_truncated {
            self.horizon_truncated += 1;
        }
        self.lower_tracker.update(lo);
        self.upper_flipped_tracker.update(1.0 - hi);

        // Periodic running-intersection checkpoints so anytime monotonicity stays tight without
        // bisecting on every single sample for large N.
        let should_checkpoint = self.n <= 32
            || (self.n <= 256 && self.n.is_multiple_of(16))
            || self.n.is_multiple_of(32);
        if should_checkpoint {
            self.refresh();
        }
    }

    /// Forces a running-intersection refresh at the current sample index `n`.
    pub fn refresh(&mut self) {
        if self.last_refreshed_n == self.n {
            return;
        }
        self.lower_tracker.refresh_lower_bound();
        self.upper_flipped_tracker.refresh_lower_bound();
        self.last_refreshed_n = self.n;
    }

    /// Returns the current anytime-valid confidence sequence `[L_t, U_t] ⊆ [0, 1]`.
    pub fn interval(&mut self) -> ProbInterval {
        self.refresh();
        let raw_lo = self.lower_tracker.best_lower.clamp(0.0, 1.0);
        let raw_hi = (1.0 - self.upper_flipped_tracker.best_lower).clamp(0.0, 1.0);
        // Clamp `lo <= hi` cleanly (can only invert in the <= alpha Type-I miscoverage event).
        let lo = raw_lo.min(raw_hi);
        let hi = raw_hi;
        ProbInterval::new(lo, hi)
    }

    /// Half-width `(U_t - L_t) / 2` of the current confidence sequence.
    pub fn half_width(&mut self) -> f64 {
        0.5 * self.interval().width()
    }

    pub fn alpha(&self) -> f64 {
        self.alpha
    }

    pub fn count(&self) -> usize {
        self.n
    }

    pub fn hits_lower(&self) -> f64 {
        self.sum_lo
    }

    pub fn horizon_truncated(&self) -> usize {
        self.horizon_truncated
    }

    /// Empirical point estimate (midpoint of conservative empirical averages when truncated).
    pub fn empirical_mean(&self) -> f64 {
        if self.n == 0 {
            0.5
        } else {
            0.5 * (self.sum_lo + self.sum_hi) / (self.n as f64)
        }
    }
}

/// Honest statistical verdict type for SMC (strictly separate from exhaustive `Verdict::Pass`).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum SmcVerdict {
    /// Anytime-valid confidence sequence estimation (no pass/fail threshold tested).
    StatisticalEstimate,
    /// One-sided betting e-process rejected the failure null at level `alpha/2` (`E_t >= 2/alpha`).
    SequentialPass,
    /// One-sided betting e-process rejected the passing null at level `alpha/2` (`E_t >= 2/alpha`).
    SequentialFail,
    /// Sample budget exhausted before either sequential e-process reached `2/alpha`.
    Inconclusive,
}

impl SmcVerdict {
    pub fn as_str(self) -> &'static str {
        match self {
            SmcVerdict::StatisticalEstimate => "STATISTICAL_ESTIMATE",
            SmcVerdict::SequentialPass => "SEQUENTIAL_PASS",
            SmcVerdict::SequentialFail => "SEQUENTIAL_FAIL",
            SmcVerdict::Inconclusive => "INCONCLUSIVE",
        }
    }
}

/// Configuration for anytime-valid sequential SMC (`jaquay stats --smc`).
#[derive(Debug, Clone, Copy, Serialize, Deserialize)]
pub struct SmcConfig {
    /// Maximum rollout trajectories to sample.
    pub max_samples: usize,
    /// Maximum transitions per rollout before marking `horizon_truncated`.
    pub max_steps: usize,
    /// Anytime-valid Type-I miscoverage budget `alpha in (0, 1)` (default `0.01`).
    pub alpha: f64,
    /// Deterministic SplitMix64 PRNG seed.
    pub seed: u64,
    /// Player policy used to resolve nondeterministic player choices.
    pub policy: PolicyKind,
    /// Optional target half-width `(cs_hi - cs_lo) / 2` for anytime-valid early stopping.
    pub target_half_width: Option<f64>,
    /// Stop early when all declared sequential `prob_min`/`prob_max` tests have decided
    /// (and target half-width, if configured, is met).
    pub stop_when_properties_decided: bool,
}

impl Default for SmcConfig {
    fn default() -> Self {
        Self {
            max_samples: 2_000,
            max_steps: 256,
            alpha: 0.01,
            seed: 42,
            policy: PolicyKind::Uniform,
            target_half_width: None,
            stop_when_properties_decided: false,
        }
    }
}

impl SmcConfig {
    pub fn validate(&self) -> Result<(), String> {
        if self.max_samples == 0 {
            return Err("SmcConfig.max_samples must be >= 1".into());
        }
        if self.max_steps == 0 {
            return Err("SmcConfig.max_steps must be >= 1".into());
        }
        if !(0.0 < self.alpha && self.alpha < 1.0) || !self.alpha.is_finite() {
            return Err(format!(
                "SmcConfig.alpha must be in (0, 1), got {}",
                self.alpha
            ));
        }
        if let Some(hw) = self.target_half_width
            && (!(0.0 < hw && hw < 0.5) || !hw.is_finite())
        {
            return Err(format!(
                "SmcConfig.target_half_width must be in (0, 0.5), got {hw}"
            ));
        }
        Ok(())
    }
}

/// Anytime-valid statistical estimate for a single probability quantity.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct SmcEstimate {
    pub label: String,
    pub verdict: SmcVerdict,
    pub samples: usize,
    pub hits: usize,
    pub horizon_truncated_rollouts: usize,
    pub estimate: f64,
    pub cs_lo: f64,
    pub cs_hi: f64,
    pub alpha: f64,
}

/// Anytime-valid probability mass estimate for one observable outcome tuple.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct SmcOutcomeMass {
    pub tuple: Vec<String>,
    pub hits: usize,
    pub estimate: f64,
    pub cs_lo: f64,
    pub cs_hi: f64,
    pub rare_below_1pct: bool,
}

/// Anytime-valid hitting probability estimate for a declared `<<match>>` reaction arm.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct SmcMatchArmMass {
    pub table_name: String,
    pub pattern_label: String,
    pub hits: usize,
    pub estimate: f64,
    pub cs_lo: f64,
    pub cs_hi: f64,
    pub rare_below_1pct: bool,
}

/// Sequential hypothesis-test result for a declared `prob_min` or `prob_max` property evaluated
/// under the induced policy DTMC.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct SmcPropertyResult {
    pub name: String,
    pub kind: String,
    pub op: String,
    pub threshold: f64,
    pub verdict: SmcVerdict,
    pub samples: usize,
    pub hits: usize,
    pub horizon_truncated_rollouts: usize,
    pub estimate: f64,
    pub cs_lo: f64,
    pub cs_hi: f64,
    pub alpha: f64,
    pub e_value_pass: f64,
    pub e_value_fail: f64,
    pub note: String,
}

/// Full anytime-valid sequential SMC report returned by [`smc_program`] and
/// [`smc_program_with_oracle`].
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct SmcReport<A> {
    pub verdict: SmcVerdict,
    pub samples_run: usize,
    pub max_samples: usize,
    pub max_steps: usize,
    pub alpha: f64,
    pub seed: u64,
    pub policy: PolicyKind,
    pub stopped_early: bool,
    pub horizon_truncated_rollouts: usize,
    pub runtime_violation_rollouts: usize,
    pub target_estimate: Option<SmcEstimate>,
    pub scope_label: Option<String>,
    pub var_names: Vec<String>,
    pub outcome_masses: Vec<SmcOutcomeMass>,
    pub match_arm_masses: Vec<SmcMatchArmMass>,
    pub property_results: Vec<SmcPropertyResult>,
    /// Host-side `ALWAYS` invariant violation rate estimate and shrunk counterexamples.
    pub host_violation_estimate: Option<SmcEstimate>,
    pub host_findings: Vec<HostFinding<A>>,
    /// Anytime-valid reachability estimates for host-declared `SOMETIMES` witness tags.
    pub host_witness_estimates: Vec<SmcEstimate>,
}

#[inline]
fn splitmix64(state: &mut u64) -> u64 {
    *state = state.wrapping_add(0x9e37_79b9_7f4a_7c15);
    let mut z = *state;
    z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
    z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
    z ^ (z >> 31)
}

/// Uniform float in `[0, 1)` with full 53-bit IEEE-754 mantissa resolution.
#[inline]
fn next_unit_f64(state: &mut u64) -> f64 {
    ((splitmix64(state) >> 11) as f64) * (1.0 / ((1u64 << 53) as f64))
}

fn eval_pred(prog: &CompiledProgram, state: &WorldState, expr: &IrExpr, uses_nav: bool) -> bool {
    if uses_nav {
        let Ok(adj) = open_nav_adjacency(prog, state) else {
            return false;
        };
        eval_bool_with_nav(expr, EvalCtx::new(prog, state), Some(&adj)).unwrap_or(false)
    } else {
        eval_bool_with_nav(expr, EvalCtx::new(prog, state), None).unwrap_or(false)
    }
}

struct PropTracker {
    name: String,
    kind: String,
    op: ProbBoundOp,
    threshold: f64,
    target_expr: IrExpr,
    uses_nav: bool,
    cs: ConfidenceSequence,
    e_pass: BettingEProcess,
    e_fail: BettingEProcess,
    hits: usize,
    decided: Option<SmcVerdict>,
}

impl PropTracker {
    fn new(
        name: String,
        kind: String,
        target_expr: IrExpr,
        op: ProbBoundOp,
        num: u64,
        den: u64,
        alpha: f64,
    ) -> Result<Self, String> {
        let threshold = (num as f64) / (den as f64);
        let half_alpha = 0.5 * alpha;
        let (pass_dir, fail_dir) = match op {
            ProbBoundOp::Ge => (TestDirection::GreaterThanNull, TestDirection::LessThanNull),
            ProbBoundOp::Le => (TestDirection::LessThanNull, TestDirection::GreaterThanNull),
        };
        let uses_nav = expr_uses_nav(&target_expr);
        Ok(Self {
            name,
            kind,
            op,
            threshold,
            target_expr,
            uses_nav,
            cs: ConfidenceSequence::new(alpha)?,
            e_pass: BettingEProcess::new(threshold, pass_dir, half_alpha)?,
            e_fail: BettingEProcess::new(threshold, fail_dir, half_alpha)?,
            hits: 0,
            decided: None,
        })
    }

    fn record(&mut self, hit: bool, horizon_truncated: bool) {
        let (x_lo, x_hi, trunc) = if hit {
            self.hits += 1;
            (1.0, 1.0, false)
        } else if horizon_truncated {
            (0.0, 1.0, true)
        } else {
            (0.0, 0.0, false)
        };
        self.cs.update_bounds_obs(x_lo, x_hi, trunc);

        // Conservative feeding into pass/fail e-processes so horizon truncation can never cause a
        // false SequentialPass or false SequentialFail.
        match self.op {
            ProbBoundOp::Ge => {
                self.e_pass.update(x_lo);
                self.e_fail.update(x_hi);
            }
            ProbBoundOp::Le => {
                self.e_pass.update(x_hi);
                self.e_fail.update(x_lo);
            }
        }
        if self.decided.is_none() {
            if self.e_pass.rejected() {
                self.decided = Some(SmcVerdict::SequentialPass);
            } else if self.e_fail.rejected() {
                self.decided = Some(SmcVerdict::SequentialFail);
            }
        }
    }

    fn matches_state(&self, prog: &CompiledProgram, world: &WorldState) -> bool {
        eval_pred(prog, world, &self.target_expr, self.uses_nav)
    }

    fn is_decided(&self) -> bool {
        self.decided.is_some()
    }

    fn is_resolved_within(&mut self, hw: f64) -> bool {
        self.decided.is_some() || self.cs.half_width() <= hw
    }

    fn into_result(mut self) -> SmcPropertyResult {
        let iv = self.cs.interval();
        let verdict = self.decided.unwrap_or(SmcVerdict::Inconclusive);
        let op_str = match self.op {
            ProbBoundOp::Ge => ">=",
            ProbBoundOp::Le => "<=",
        };
        SmcPropertyResult {
            name: self.name,
            kind: self.kind,
            op: op_str.into(),
            threshold: self.threshold,
            verdict,
            samples: self.cs.count(),
            hits: self.hits,
            horizon_truncated_rollouts: self.cs.horizon_truncated(),
            estimate: self.cs.empirical_mean(),
            cs_lo: iv.lo,
            cs_hi: iv.hi,
            alpha: self.cs.alpha(),
            e_value_pass: self.e_pass.e_value(),
            e_value_fail: self.e_fail.e_value(),
            note: "policy DTMC anytime-valid sequential test (not an exhaustive MDP quantifier proof)"
                .into(),
        }
    }
}

/// Runs standalone anytime-valid sequential SMC on `prog` (using [`NoOpOracle`]).
pub fn smc_program(
    prog: &CompiledProgram,
    cfg: SmcConfig,
    target: Option<(&str, &IrExpr)>,
    scope: Option<(&str, &IrExpr)>,
    vars: &[(String, IrExpr, IrType)],
) -> Result<SmcReport<()>, String> {
    smc_program_with_oracle(prog, cfg, &NoOpOracle, target, scope, vars)
}

/// Runs anytime-valid sequential SMC over the coupled product of `prog` and `oracle`, allowing
/// live host distributions (`HostStateOracle::chance_weight`), interleaved host actions, host
/// `ALWAYS` invariant violation monitoring (with shrunk replayable traces), and host `SOMETIMES`
/// witness reachability confidence sequences.
#[allow(clippy::too_many_arguments)]
pub fn smc_program_with_oracle<O: HostStateOracle>(
    prog: &CompiledProgram,
    cfg: SmcConfig,
    oracle: &O,
    target: Option<(&str, &IrExpr)>,
    scope: Option<(&str, &IrExpr)>,
    vars: &[(String, IrExpr, IrType)],
) -> Result<SmcReport<O::HostAction>, String> {
    cfg.validate()?;

    let init_states = prog.initial_states();
    if init_states.is_empty() {
        return Err("program has no initial states".into());
    }

    let mut rng = cfg.seed;

    let target_uses_nav = target.map(|(_, e)| expr_uses_nav(e)).unwrap_or(false);
    let mut target_cs = if target.is_some() {
        Some(ConfidenceSequence::new(cfg.alpha)?)
    } else {
        None
    };
    let mut target_hits = 0usize;

    let scope_uses_nav = scope.map(|(_, e)| expr_uses_nav(e)).unwrap_or(false);
    let obs_exprs: Vec<(IrExpr, IrType)> = vars
        .iter()
        .map(|(_, e, t)| (e.clone(), t.clone()))
        .collect();
    let mut outcome_trackers: BTreeMap<Vec<String>, (ConfidenceSequence, usize)> = BTreeMap::new();
    let mut prior_scope_truncated: Vec<bool> = Vec::with_capacity(cfg.max_samples.min(4096));

    // Match-arm trackers (one per reaction table arm)
    let mut match_trackers: Vec<(String, String, ConfidenceSequence, usize)> = Vec::new();
    let mut table_arm_offsets: Vec<usize> = Vec::with_capacity(prog.reaction_tables.len());
    for table in &prog.reaction_tables {
        table_arm_offsets.push(match_trackers.len());
        for arm in &table.arms {
            match_trackers.push((
                table.name.clone(),
                arm.pattern_label.clone(),
                ConfidenceSequence::new(cfg.alpha)?,
                0,
            ));
        }
    }

    // Declarative `prob_min` / `prob_max` sequential test trackers
    let mut prop_trackers: Vec<PropTracker> = Vec::new();
    for prop in &prog.properties {
        match prop {
            IrProperty::ProbMin {
                name,
                target: expr,
                op,
                num,
                den,
            } => {
                prop_trackers.push(PropTracker::new(
                    name.clone(),
                    "prob_min".into(),
                    expr.clone(),
                    *op,
                    *num,
                    *den,
                    cfg.alpha,
                )?);
            }
            IrProperty::ProbMax {
                name,
                target: expr,
                op,
                num,
                den,
            } => {
                prop_trackers.push(PropTracker::new(
                    name.clone(),
                    "prob_max".into(),
                    expr.clone(),
                    *op,
                    *num,
                    *den,
                    cfg.alpha,
                )?);
            }
            _ => {}
        }
    }

    // Host invariant & witness tracking
    let mut host_viol_cs = ConfidenceSequence::new(cfg.alpha)?;
    let mut host_viol_hits = 0usize;
    let mut host_findings_map: BTreeMap<String, HostFinding<O::HostAction>> = BTreeMap::new();
    let mut witness_trackers: BTreeMap<String, (ConfidenceSequence, usize)> = BTreeMap::new();
    let mut prior_rollout_truncated: Vec<bool> = Vec::with_capacity(cfg.max_samples.min(4096));
    let mut any_host_activity = false;

    let mut samples_run = 0usize;
    let mut stopped_early = false;
    let mut horizon_truncated_rollouts = 0usize;
    let mut runtime_violation_rollouts = 0usize;

    let mut trace: Vec<CombinedStep<O::HostAction>> = Vec::with_capacity(cfg.max_steps.min(512));
    let mut arm_hit_flags: Vec<bool> = vec![false; match_trackers.len()];
    let mut prop_hit_flags: Vec<bool> = vec![false; prop_trackers.len()];
    let mut witnesses_this_rollout: HashSet<String> = HashSet::new();

    for _sample_idx in 0..cfg.max_samples {
        samples_run += 1;
        trace.clear();
        arm_hit_flags.fill(false);
        prop_hit_flags.fill(false);
        witnesses_this_rollout.clear();

        // Pick initial state uniformly (matches `aggregate_init_avg` in `stats.rs`)
        let init_idx = if init_states.len() == 1 {
            0
        } else {
            (splitmix64(&mut rng) as usize) % init_states.len()
        };
        let mut cur_world = init_states[init_idx].clone();
        let mut cur_host = oracle.initial_state(prog, &cur_world);
        let mut prev_region: Option<u16> = None;

        let mut target_hit = false;
        let mut outcome_tuple: Option<Vec<String>> = None;
        let mut host_violated_this_rollout = false;
        let mut runtime_viol_this_rollout = false;
        let mut reached_terminal = false;

        // Helper closure-like check at current `(cur_world, cur_host)`
        let check_state_obs = |world: &WorldState,
                                   host: &O::HostState,
                                   tr: &[CombinedStep<O::HostAction>],
                                   target_hit: &mut bool,
                                   outcome_tuple: &mut Option<Vec<String>>,
                                   arm_hit_flags: &mut [bool],
                                   prop_hit_flags: &mut [bool],
                                   host_violated: &mut bool,
                                   witnesses_seen: &mut HashSet<String>,
                                   host_findings_map: &mut BTreeMap<
            String,
            HostFinding<O::HostAction>,
        >,
                                   any_host_activity: &mut bool| {
            if !*target_hit
                && let Some((_, texpr)) = target
                && eval_pred(prog, world, texpr, target_uses_nav)
            {
                *target_hit = true;
            }
            if !obs_exprs.is_empty()
                && outcome_tuple.is_none()
                && let Some((_, sexpr)) = scope
                && eval_pred(prog, world, sexpr, scope_uses_nav)
            {
                *outcome_tuple = Some(eval_observables_tuple(prog, world, &obs_exprs));
            }
            for (pi, pt) in prop_trackers.iter().enumerate() {
                if !prop_hit_flags[pi] && pt.matches_state(prog, world) {
                    prop_hit_flags[pi] = true;
                }
            }
            // Ambient reaction table arm observation (matches `stats.rs` ambient semantics)
            if world.dialogue.is_none() {
                for (ti, table) in prog.reaction_tables.iter().enumerate() {
                    let Some(nid) = table.node_id else { continue };
                    let node = &prog.nodes[nid as usize];
                    if !node.ambient {
                        continue;
                    }
                    if let Some(loc) = node.location
                        && jaquay_ir::current_region(prog, world) != Some(loc)
                    {
                        continue;
                    }
                    if let Some(req) = node.requires_expr()
                        && !eval_bool_with_nav(&req, EvalCtx::new(prog, world), None)
                            .unwrap_or(false)
                    {
                        continue;
                    }
                    let base = table_arm_offsets[ti];
                    for (aj, arm) in table.arms.iter().enumerate() {
                        if eval_bool_with_nav(&arm.cond, EvalCtx::new(prog, world), None)
                            .unwrap_or(false)
                        {
                            arm_hit_flags[base + aj] = true;
                            break;
                        }
                    }
                }
            }
            // Host invariants
            let viols = oracle.check_invariants(prog, world, host);
            if !viols.is_empty() {
                *any_host_activity = true;
                *host_violated = true;
                // Only shrink/replay when starting from `prog.initial_state()` (single root) or
                // when `init_idx == 0` so `replay_combined_trace` matches identically.
                if init_idx == 0 {
                    for viol in viols {
                        if host_findings_map.contains_key(&viol.name) {
                            continue;
                        }
                        let target_name = viol.name.clone();
                        let shrunk = shrink_combined_trace(prog, oracle, tr, |res, _| {
                            res.violation.is_none()
                                && oracle
                                    .check_invariants(prog, &res.world, &res.host)
                                    .iter()
                                    .any(|v| v.name == target_name)
                        });
                        if let Ok(replayed) = replay_combined_trace(prog, oracle, &shrunk) {
                            let detail = oracle
                                .check_invariants(prog, &replayed.world, &replayed.host)
                                .into_iter()
                                .find(|v| v.name == target_name)
                                .map(|v| v.detail)
                                .unwrap_or(viol.detail);
                            host_findings_map.insert(
                                target_name.clone(),
                                HostFinding {
                                    report: PropertyReport {
                                        name: target_name,
                                        kind: "host_invariant".into(),
                                        verdict: Verdict::Fail,
                                        detail: format!(
                                            "{detail} [found by HostStateOracle SMC; shrunk {} -> {} step(s)]",
                                            tr.len(),
                                            shrunk.len()
                                        ),
                                        trace: replayed.steps,
                                        cycle: Vec::new(),
                                        trace_replayed: true,
                                    },
                                    trace: shrunk,
                                    original_trace_len: tr.len(),
                                },
                            );
                        }
                    }
                }
            }
            // Host `SOMETIMES` witnesses
            for tag in oracle.check_witnesses(prog, world, host) {
                *any_host_activity = true;
                witnesses_seen.insert(tag);
            }
        };

        // Observe initial state (step 0)
        check_state_obs(
            &cur_world,
            &cur_host,
            &trace,
            &mut target_hit,
            &mut outcome_tuple,
            &mut arm_hit_flags,
            &mut prop_hit_flags,
            &mut host_violated_this_rollout,
            &mut witnesses_this_rollout,
            &mut host_findings_map,
            &mut any_host_activity,
        );

        for _step in 0..cfg.max_steps {
            let jaq_steps = step_all_enabled(prog, &cur_world);
            let mut grouped: BTreeMap<PlayerActionKey, Vec<(StepOutput, f64)>> = BTreeMap::new();
            for s in jaq_steps {
                if s.violation.is_some() {
                    runtime_viol_this_rollout = true;
                    continue;
                }
                let (key, static_w) = edge_player_key_and_weight(prog, &s.label);
                let w = match oracle.chance_weight(prog, &cur_world, &cur_host, &s.label) {
                    Some(hw) => {
                        if !hw.is_finite() || hw < 0.0 {
                            return Err(format!(
                                "HostStateOracle::chance_weight returned invalid weight {hw} on '{}'",
                                prog.format_label(&s.label)
                            ));
                        }
                        any_host_activity = true;
                        hw
                    }
                    None => static_w,
                };
                if w > 0.0 {
                    grouped.entry(key).or_default().push((s, w));
                }
            }

            let jaq_actions: Vec<(PlayerActionKey, Vec<(StepOutput, f64)>)> =
                grouped.into_iter().collect();
            let host_actions = oracle.enabled_actions(prog, &cur_world, &cur_host);
            if !host_actions.is_empty() {
                any_host_activity = true;
            }

            if jaq_actions.is_empty() && host_actions.is_empty() {
                reached_terminal = true;
                break;
            }

            // Build candidate indices under `cfg.policy`
            enum Pick {
                Jaq(usize),
                Host(usize),
            }
            let mut picks: Vec<Pick> = Vec::with_capacity(jaq_actions.len() + host_actions.len());
            if cfg.policy == PolicyKind::UniformNoBacktrack
                && let Some(pr) = prev_region
            {
                for (i, (key, _)) in jaq_actions.iter().enumerate() {
                    if !matches!(key, PlayerActionKey::Move { to } if *to == pr) {
                        picks.push(Pick::Jaq(i));
                    }
                }
                for j in 0..host_actions.len() {
                    picks.push(Pick::Host(j));
                }
            }
            if picks.is_empty() {
                for i in 0..jaq_actions.len() {
                    picks.push(Pick::Jaq(i));
                }
                for j in 0..host_actions.len() {
                    picks.push(Pick::Host(j));
                }
            }

            let chosen_pick = &picks[(splitmix64(&mut rng) as usize) % picks.len()];
            match *chosen_pick {
                Pick::Jaq(idx) => {
                    let (_, ref outcomes) = jaq_actions[idx];
                    let total_w: f64 = outcomes.iter().map(|(_, w)| *w).sum();
                    let u = next_unit_f64(&mut rng) * total_w;
                    let mut acc = 0.0f64;
                    let mut chosen_out_idx = outcomes.len() - 1;
                    for (oi, (_, w)) in outcomes.iter().enumerate() {
                        acc += *w;
                        if u < acc {
                            chosen_out_idx = oi;
                            break;
                        }
                    }
                    let chosen_step = &outcomes[chosen_out_idx].0;

                    // Track non-ambient reaction `<<match>>` arm hits on this transition
                    for (ti, table) in prog.reaction_tables.iter().enumerate() {
                        let is_ambient = table
                            .node_id
                            .is_some_and(|nid| prog.nodes[nid as usize].ambient);
                        if is_ambient {
                            continue;
                        }
                        let relevant = match (table.node_id, &chosen_step.label) {
                            (Some(nid), TransitionLabel::EnterDialogue { node_id, .. }) => {
                                *node_id == nid
                            }
                            (Some(nid), TransitionLabel::ChooseDialogue { node_id, .. }) => {
                                *node_id == nid
                            }
                            (None, TransitionLabel::Action { .. }) => true,
                            _ => false,
                        };
                        if relevant {
                            let base = table_arm_offsets[ti];
                            for (aj, arm) in table.arms.iter().enumerate() {
                                if eval_bool_with_nav(
                                    &arm.cond,
                                    EvalCtx::new(prog, &cur_world),
                                    None,
                                )
                                .unwrap_or(false)
                                {
                                    arm_hit_flags[base + aj] = true;
                                    break;
                                }
                            }
                        }
                    }

                    let pre_world = cur_world;
                    if matches!(chosen_step.label, TransitionLabel::Move { .. }) {
                        prev_region = jaquay_ir::current_region(prog, &pre_world);
                    }
                    cur_world = chosen_step.next_state.clone();
                    oracle.on_jaq_step(prog, &pre_world, chosen_step, &mut cur_host);
                    trace.push(CombinedStep::Jaq(chosen_step.label.clone()));
                }
                Pick::Host(idx) => {
                    let act = &host_actions[idx];
                    oracle
                        .apply_host_action(prog, &cur_world, &mut cur_host, act)
                        .map_err(|e| format!("HostStateOracle::apply_host_action failed: {e}"))?;
                    trace.push(CombinedStep::Host(act.clone()));
                }
            }

            check_state_obs(
                &cur_world,
                &cur_host,
                &trace,
                &mut target_hit,
                &mut outcome_tuple,
                &mut arm_hit_flags,
                &mut prop_hit_flags,
                &mut host_violated_this_rollout,
                &mut witnesses_this_rollout,
                &mut host_findings_map,
                &mut any_host_activity,
            );
        }

        // Terminal-state outcome evaluation when `--when` scope is omitted
        if !obs_exprs.is_empty() && scope.is_none() && reached_terminal && outcome_tuple.is_none() {
            outcome_tuple = Some(eval_observables_tuple(prog, &cur_world, &obs_exprs));
        }

        let horizon_truncated = !reached_terminal;
        if horizon_truncated {
            horizon_truncated_rollouts += 1;
        }
        if runtime_viol_this_rollout {
            runtime_violation_rollouts += 1;
        }

        // 1. Update target CS
        if let Some(ref mut tcs) = target_cs {
            if target_hit {
                target_hits += 1;
                tcs.update(1.0);
            } else if horizon_truncated {
                tcs.update_bounds_obs(0.0, 1.0, true);
            } else {
                tcs.update(0.0);
            }
        }

        // 2. Update outcome-tuple CSs (lazy replay for newly discovered tuples)
        if !obs_exprs.is_empty() {
            let scope_truncated = outcome_tuple.is_none() && horizon_truncated;
            if let Some(ref tup) = outcome_tuple
                && !outcome_trackers.contains_key(tup)
            {
                let mut cs = ConfidenceSequence::new(cfg.alpha)?;
                for &was_trunc in &prior_scope_truncated {
                    if was_trunc {
                        cs.update_bounds_obs(0.0, 1.0, true);
                    } else {
                        cs.update(0.0);
                    }
                }
                outcome_trackers.insert(tup.clone(), (cs, 0));
            }
            for (tup, (cs, hits)) in &mut outcome_trackers {
                if outcome_tuple.as_ref() == Some(tup) {
                    *hits += 1;
                    cs.update(1.0);
                } else if scope_truncated {
                    cs.update_bounds_obs(0.0, 1.0, true);
                } else {
                    cs.update(0.0);
                }
            }
            prior_scope_truncated.push(scope_truncated);
        }

        // 3. Update reaction match-arm CSs
        for (idx, (_, _, cs, hits)) in match_trackers.iter_mut().enumerate() {
            if arm_hit_flags[idx] {
                *hits += 1;
                cs.update(1.0);
            } else if horizon_truncated {
                cs.update_bounds_obs(0.0, 1.0, true);
            } else {
                cs.update(0.0);
            }
        }

        // 4. Update declarative `prob_min` / `prob_max` sequential tests
        for (pi, pt) in prop_trackers.iter_mut().enumerate() {
            pt.record(prop_hit_flags[pi], horizon_truncated);
        }

        // 5. Update host violation & witness CSs
        if host_violated_this_rollout {
            host_viol_hits += 1;
            host_viol_cs.update(1.0);
        } else if horizon_truncated {
            host_viol_cs.update_bounds_obs(0.0, 1.0, true);
        } else {
            host_viol_cs.update(0.0);
        }

        for tag in &witnesses_this_rollout {
            if !witness_trackers.contains_key(tag) {
                let mut cs = ConfidenceSequence::new(cfg.alpha)?;
                for &was_trunc in &prior_rollout_truncated {
                    if was_trunc {
                        cs.update_bounds_obs(0.0, 1.0, true);
                    } else {
                        cs.update(0.0);
                    }
                }
                witness_trackers.insert(tag.clone(), (cs, 0));
            }
        }
        for (tag, (cs, hits)) in &mut witness_trackers {
            if witnesses_this_rollout.contains(tag) {
                *hits += 1;
                cs.update(1.0);
            } else if horizon_truncated {
                cs.update_bounds_obs(0.0, 1.0, true);
            } else {
                cs.update(0.0);
            }
        }
        prior_rollout_truncated.push(horizon_truncated);

        // 6. Check anytime-valid early-stopping conditions (valid via Ville's inequality!)
        let can_check_stop = samples_run <= 32 || samples_run.is_multiple_of(16);
        if can_check_stop && (cfg.target_half_width.is_some() || cfg.stop_when_properties_decided) {
            let hw_met = match cfg.target_half_width {
                Some(hw) => {
                    let target_ok = match target_cs.as_mut() {
                        Some(tcs) => tcs.half_width() <= hw,
                        None => true,
                    };
                    let props_ok = prop_trackers
                        .iter_mut()
                        .all(|pt| pt.is_resolved_within(hw));
                    let outcomes_ok = if target_cs.is_none() && !outcome_trackers.is_empty() {
                        outcome_trackers
                            .values_mut()
                            .all(|(cs, _)| cs.half_width() <= hw)
                    } else {
                        true
                    };
                    target_ok && props_ok && outcomes_ok
                }
                None => true,
            };
            let props_decided = !cfg.stop_when_properties_decided
                || (!prop_trackers.is_empty() && prop_trackers.iter().all(PropTracker::is_decided));

            let triggered = match (cfg.target_half_width.is_some(), cfg.stop_when_properties_decided)
            {
                (true, true) => hw_met && props_decided,
                (true, false) => hw_met,
                (false, true) => props_decided,
                (false, false) => false,
            };
            if triggered && samples_run < cfg.max_samples {
                stopped_early = true;
                break;
            }
        }
    }

    // Finalize report
    let target_estimate = match (target, target_cs) {
        (Some((label, _)), Some(mut tcs)) => {
            let iv = tcs.interval();
            Some(SmcEstimate {
                label: label.to_string(),
                verdict: SmcVerdict::StatisticalEstimate,
                samples: tcs.count(),
                hits: target_hits,
                horizon_truncated_rollouts: tcs.horizon_truncated(),
                estimate: tcs.empirical_mean(),
                cs_lo: iv.lo,
                cs_hi: iv.hi,
                alpha: tcs.alpha(),
            })
        }
        _ => None,
    };

    let mut outcome_masses: Vec<SmcOutcomeMass> = outcome_trackers
        .into_iter()
        .map(|(tuple, (mut cs, hits))| {
            let iv = cs.interval();
            SmcOutcomeMass {
                tuple,
                hits,
                estimate: cs.empirical_mean(),
                cs_lo: iv.lo,
                cs_hi: iv.hi,
                rare_below_1pct: iv.hi < 0.01,
            }
        })
        .collect();
    outcome_masses.sort_by(|a, b| {
        b.estimate
            .partial_cmp(&a.estimate)
            .unwrap_or(std::cmp::Ordering::Equal)
            .then_with(|| a.tuple.cmp(&b.tuple))
    });

    let match_arm_masses: Vec<SmcMatchArmMass> = match_trackers
        .into_iter()
        .map(|(table_name, pattern_label, mut cs, hits)| {
            let iv = cs.interval();
            SmcMatchArmMass {
                table_name,
                pattern_label,
                hits,
                estimate: cs.empirical_mean(),
                cs_lo: iv.lo,
                cs_hi: iv.hi,
                rare_below_1pct: iv.hi < 0.01,
            }
        })
        .collect();

    let property_results: Vec<SmcPropertyResult> = prop_trackers
        .into_iter()
        .map(PropTracker::into_result)
        .collect();

    let host_violation_estimate = if any_host_activity || host_viol_hits > 0 {
        let iv = host_viol_cs.interval();
        Some(SmcEstimate {
            label: "host_invariants_violated".into(),
            verdict: SmcVerdict::StatisticalEstimate,
            samples: host_viol_cs.count(),
            hits: host_viol_hits,
            horizon_truncated_rollouts: host_viol_cs.horizon_truncated(),
            estimate: host_viol_cs.empirical_mean(),
            cs_lo: iv.lo,
            cs_hi: iv.hi,
            alpha: host_viol_cs.alpha(),
        })
    } else {
        None
    };

    let host_witness_estimates: Vec<SmcEstimate> = witness_trackers
        .into_iter()
        .map(|(tag, (mut cs, hits))| {
            let iv = cs.interval();
            SmcEstimate {
                label: tag,
                verdict: SmcVerdict::StatisticalEstimate,
                samples: cs.count(),
                hits,
                horizon_truncated_rollouts: cs.horizon_truncated(),
                estimate: cs.empirical_mean(),
                cs_lo: iv.lo,
                cs_hi: iv.hi,
                alpha: cs.alpha(),
            }
        })
        .collect();

    let overall_verdict = if property_results
        .iter()
        .any(|p| p.verdict == SmcVerdict::SequentialFail)
    {
        SmcVerdict::SequentialFail
    } else if !property_results.is_empty()
        && property_results
            .iter()
            .all(|p| p.verdict == SmcVerdict::SequentialPass)
    {
        SmcVerdict::SequentialPass
    } else if !property_results.is_empty() {
        SmcVerdict::Inconclusive
    } else {
        SmcVerdict::StatisticalEstimate
    };

    Ok(SmcReport {
        verdict: overall_verdict,
        samples_run,
        max_samples: cfg.max_samples,
        max_steps: cfg.max_steps,
        alpha: cfg.alpha,
        seed: cfg.seed,
        policy: cfg.policy,
        stopped_early,
        horizon_truncated_rollouts,
        runtime_violation_rollouts,
        target_estimate,
        scope_label: scope.map(|(s, _)| s.to_string()),
        var_names: vars.iter().map(|(n, _, _)| n.clone()).collect(),
        outcome_masses,
        match_arm_masses,
        property_results,
        host_violation_estimate,
        host_findings: host_findings_map.into_values().collect(),
        host_witness_estimates,
    })
}
