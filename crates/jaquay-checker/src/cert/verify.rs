//! Independent Rust and Lean 4 (`jaquay-lean-oracle`) certificate verifiers.

use super::emit::act_exp_exact;
use super::*;

// ---------------------------------------------------------------------------
// 6. Tier-3 Fast Checked-`i128` Rust Mirror Verifier (Exact Parity with `Cert.lean`)
// ---------------------------------------------------------------------------

struct GraphView<'a> {
    n: usize,
    init: &'a [bool],
    adj: &'a [Vec<usize>],
}

impl GraphView<'_> {
    fn check_inductive(&self, inv: &[bool]) -> Result<bool, String> {
        if self.init.len() != self.n || self.adj.len() != self.n || inv.len() != self.n {
            return Err("graph vector length mismatch".into());
        }
        for s in 0..self.n {
            if self.init[s] && !inv[s] {
                return Ok(false);
            }
            for &t in &self.adj[s] {
                if t >= self.n {
                    return Err(format!("edge target {t} out of bounds for n={}", self.n));
                }
                if inv[s] && !inv[t] {
                    return Ok(false);
                }
            }
        }
        Ok(true)
    }

    fn check_trace_valid(&self, trace: &[usize]) -> Result<Option<usize>, String> {
        if self.init.len() != self.n || self.adj.len() != self.n {
            return Err("graph vector length mismatch".into());
        }
        for row in self.adj {
            for &t in row {
                if t >= self.n {
                    return Err(format!("edge target {t} out of bounds for n={}", self.n));
                }
            }
        }
        if trace.is_empty() {
            return Ok(None);
        }
        for &s in trace {
            if s >= self.n {
                return Err(format!("trace state {s} out of bounds for n={}", self.n));
            }
        }
        if !self.init[trace[0]] {
            return Ok(None);
        }
        for w in trace.windows(2) {
            if !self.adj[w[0]].contains(&w[1]) {
                return Ok(None);
            }
        }
        Ok(Some(*trace.last().unwrap()))
    }
}

fn check_mdp_well_formed_rust(n: usize, init: &[usize], actions: &[Vec<Vec<RatEdge>>]) -> Result<bool, String> {
    if init.is_empty() || actions.len() != n {
        return Ok(false);
    }
    for &r in init {
        if r >= n {
            return Err(format!("init state {r} out of bounds for n={n}"));
        }
    }
    for s_acts in actions {
        for act in s_acts {
            if act.is_empty() {
                return Ok(false);
            }
            let mut sum = Rat::ZERO;
            for e in act {
                if e.target >= n {
                    return Err(format!("transition target {} out of bounds for n={n}", e.target));
                }
                if e.prob.den == 0 || !e.prob.in_unit() {
                    return Ok(false);
                }
                sum = sum.checked_add(e.prob)?;
            }
            if !sum.checked_eqv(Rat::ONE)? {
                return Ok(false);
            }
        }
    }
    Ok(true)
}

struct MdpBoundsView<'a> {
    n: usize,
    init: &'a [usize],
    actions: &'a [Vec<Vec<RatEdge>>],
    target: &'a [bool],
    mode: MdpOptMode,
    lo: &'a [Rat],
    hi: &'a [Rat],
    policy: &'a [usize],
    rank: &'a [usize],
}

fn verify_mdp_bounds_rust(c: &MdpBoundsView<'_>) -> Result<bool, String> {
    if c.target.len() != c.n
        || c.lo.len() != c.n
        || c.hi.len() != c.n
        || c.policy.len() != c.n
        || c.rank.len() != c.n
    {
        return Err("mdp_sivi vector length mismatch".into());
    }
    if !check_mdp_well_formed_rust(c.n, c.init, c.actions)? {
        return Ok(false);
    }
    for s in 0..c.n {
        if c.lo[s].den == 0 || !c.lo[s].in_unit() || c.hi[s].den == 0 || !c.hi[s].in_unit() {
            return Ok(false);
        }
    }
    match c.mode {
        MdpOptMode::Max => {
            for s in 0..c.n {
                if c.target[s] {
                    if !c.hi[s].checked_eqv(Rat::ONE)? {
                        return Ok(false);
                    }
                } else {
                    for act in &c.actions[s] {
                        let exp = act_exp_exact(act, c.hi)?;
                        if !exp.checked_le(c.hi[s])? {
                            return Ok(false);
                        }
                    }
                    if c.lo[s].is_pos() {
                        let Some(act) = c.actions[s].get(c.policy[s]) else {
                            return Ok(false);
                        };
                        let exp = act_exp_exact(act, c.lo)?;
                        if !c.lo[s].checked_le(exp)? {
                            return Ok(false);
                        }
                        let has_drop = act.iter().any(|e| {
                            e.prob.is_pos()
                                && (c.target[e.target] || c.rank[e.target] < c.rank[s])
                        });
                        if !has_drop {
                            return Ok(false);
                        }
                    }
                }
            }
        }
        MdpOptMode::Min => {
            for s in 0..c.n {
                if c.target[s] {
                    if !c.hi[s].checked_eqv(Rat::ONE)? {
                        return Ok(false);
                    }
                } else {
                    if !c.actions[s].is_empty() {
                        let Some(act) = c.actions[s].get(c.policy[s]) else {
                            return Ok(false);
                        };
                        let exp = act_exp_exact(act, c.hi)?;
                        if !exp.checked_le(c.hi[s])? {
                            return Ok(false);
                        }
                    }
                    if c.lo[s].is_pos() {
                        if c.actions[s].is_empty() {
                            return Ok(false);
                        }
                        for act in &c.actions[s] {
                            let exp = act_exp_exact(act, c.lo)?;
                            if !c.lo[s].checked_le(exp)? {
                                return Ok(false);
                            }
                            let has_drop = act.iter().any(|e| {
                                e.prob.is_pos()
                                    && (c.target[e.target] || c.rank[e.target] < c.rank[s])
                            });
                            if !has_drop {
                                return Ok(false);
                            }
                        }
                    }
                }
            }
        }
    }
    Ok(true)
}

struct LtsView<'a> {
    n: usize,
    edges: &'a [[usize; 3]],
}

impl LtsView<'_> {
    fn check_edge_chain(&self, steps: &[[usize; 2]], end_state: usize) -> Result<bool, String> {
        if end_state >= self.n {
            return Err(format!("end_state {end_state} out of bounds for n={}", self.n));
        }
        for &[u, _, v] in self.edges {
            if u >= self.n || v >= self.n {
                return Err(format!(
                    "lts edge [{u}, _, {v}] out of bounds for n={}",
                    self.n
                ));
            }
        }
        for &[s, _] in steps {
            if s >= self.n {
                return Err(format!("lts step state {s} out of bounds for n={}", self.n));
            }
        }
        for i in 0..steps.len() {
            let [u, a] = steps[i];
            let v = if i + 1 < steps.len() {
                steps[i + 1][0]
            } else {
                end_state
            };
            if !self.edges.contains(&[u, a, v]) {
                return Ok(false);
            }
        }
        Ok(true)
    }
}

/// Fast Tier-3 checked-`i128` Rust mirror of `JaquayMetatheory.Cert` (fails closed on overflow
/// or malformed certificates; use `verify_bundle_lean` for Tier-2 Lean-proved verification).
pub fn verify_certificate_rust(cert: &Certificate) -> Result<bool, String> {
    match cert {
        Certificate::Safety(c) => {
            if c.prop.len() != c.n {
                return Err("safety cert prop length mismatch".into());
            }
            let g = GraphView { n: c.n, init: &c.init, adj: &c.adj };
            if !g.check_inductive(&c.inv)? {
                return Ok(false);
            }
            Ok((0..c.n).all(|s| !c.inv[s] || c.prop[s]))
        }
        Certificate::SafetyRefutation(c) => {
            if c.prop.len() != c.n {
                return Err("safety_refutation prop length mismatch".into());
            }
            let g = GraphView { n: c.n, init: &c.init, adj: &c.adj };
            let Some(last) = g.check_trace_valid(&c.trace)? else {
                return Ok(false);
            };
            Ok(!c.prop[last])
        }
        Certificate::NoSoftlock(c) => {
            if c.ended.len() != c.n
                || c.goal.len() != c.n
                || c.win.len() != c.n
                || c.rank.len() != c.n
            {
                return Err("no_softlock vector length mismatch".into());
            }
            let g = GraphView { n: c.n, init: &c.init, adj: &c.adj };
            if !g.check_inductive(&c.inv)? {
                return Ok(false);
            }
            for s in 0..c.n {
                if c.inv[s] && !c.ended[s] && !c.win[s] {
                    return Ok(false);
                }
                if c.win[s] && !c.goal[s] {
                    let has_drop = c.adj[s]
                        .iter()
                        .any(|&t| c.win[t] && c.rank[t] < c.rank[s]);
                    if !has_drop {
                        return Ok(false);
                    }
                }
            }
            Ok(true)
        }
        Certificate::NoSoftlockRefutation(c) => {
            if c.ended.len() != c.n || c.goal.len() != c.n || c.trap.len() != c.n {
                return Err("no_softlock_refutation vector length mismatch".into());
            }
            let g = GraphView { n: c.n, init: &c.init, adj: &c.adj };
            let Some(bad) = g.check_trace_valid(&c.trace)? else {
                return Ok(false);
            };
            if c.ended[bad] || !c.trap[bad] {
                return Ok(false);
            }
            for s in 0..c.n {
                if c.trap[s] && (c.goal[s] || c.adj[s].iter().any(|&t| !c.trap[t])) {
                    return Ok(false);
                }
            }
            Ok(true)
        }
        Certificate::DeadlockFree(c) => {
            if c.unless.len() != c.n {
                return Err("deadlock_free unless length mismatch".into());
            }
            let g = GraphView { n: c.n, init: &c.init, adj: &c.adj };
            if !g.check_inductive(&c.inv)? {
                return Ok(false);
            }
            Ok((0..c.n).all(|s| !c.inv[s] || c.unless[s] || !c.adj[s].is_empty()))
        }
        Certificate::DeadlockFreeRefutation(c) => {
            if c.unless.len() != c.n {
                return Err("deadlock_free_refutation unless length mismatch".into());
            }
            let g = GraphView { n: c.n, init: &c.init, adj: &c.adj };
            let Some(last) = g.check_trace_valid(&c.trace)? else {
                return Ok(false);
            };
            Ok(!c.unless[last] && c.adj[last].is_empty())
        }
        Certificate::MdpSivi(c) => {
            let view = MdpBoundsView {
                n: c.n,
                init: &c.init,
                actions: &c.actions,
                target: &c.target,
                mode: c.mode,
                lo: &c.lo,
                hi: &c.hi,
                policy: &c.policy,
                rank: &c.rank,
            };
            if !verify_mdp_bounds_rust(&view)? {
                return Ok(false);
            }
            if let Some(thr) = c.threshold {
                let t = Rat::new(thr.num as i128, thr.den as u128)?;
                let ok = match thr.op {
                    ThresholdOp::Ge => {
                        let mut all = true;
                        for &r in &c.init {
                            if let (Ok(ln), Ok(ld), Ok(hn), Ok(hd), Ok(tn)) = (
                                u64::try_from(c.lo[r].num),
                                u64::try_from(c.lo[r].den),
                                u64::try_from(c.hi[r].num),
                                u64::try_from(c.hi[r].den),
                                u64::try_from(thr.num),
                            ) {
                                if jaquay_kernel::rat_interval_ge_verdict(
                                    ln, ld, hn, hd, tn, thr.den,
                                ) != jaquay_kernel::RatIntervalVerdict::Pass
                                {
                                    all = false;
                                    break;
                                }
                            } else if !t.checked_le(c.lo[r])? {
                                all = false;
                                break;
                            }
                        }
                        all
                    }
                    ThresholdOp::Le => {
                        let mut all = true;
                        for &r in &c.init {
                            if let (Ok(ln), Ok(ld), Ok(hn), Ok(hd), Ok(tn)) = (
                                u64::try_from(c.lo[r].num),
                                u64::try_from(c.lo[r].den),
                                u64::try_from(c.hi[r].num),
                                u64::try_from(c.hi[r].den),
                                u64::try_from(thr.num),
                            ) {
                                if jaquay_kernel::rat_interval_le_verdict(
                                    ln, ld, hn, hd, tn, thr.den,
                                ) != jaquay_kernel::RatIntervalVerdict::Pass
                                {
                                    all = false;
                                    break;
                                }
                            } else if !c.hi[r].checked_le(t)? {
                                all = false;
                                break;
                            }
                        }
                        all
                    }
                };
                if !ok {
                    return Ok(false);
                }
            }
            Ok(true)
        }
        Certificate::MdpSiviRefutation(c) => {
            let view = MdpBoundsView {
                n: c.n,
                init: &c.init,
                actions: &c.actions,
                target: &c.target,
                mode: c.mode,
                lo: &c.lo,
                hi: &c.hi,
                policy: &c.policy,
                rank: &c.rank,
            };
            if !verify_mdp_bounds_rust(&view)? {
                return Ok(false);
            }
            let t = Rat::new(c.threshold.num as i128, c.threshold.den as u128)?;
            let mut refuted = false;
            for &r in &c.init {
                let strict = match c.threshold.op {
                    ThresholdOp::Ge => !t.checked_le(c.hi[r])?,
                    ThresholdOp::Le => !c.lo[r].checked_le(t)?,
                };
                if strict {
                    refuted = true;
                    break;
                }
            }
            Ok(refuted)
        }
        Certificate::FairLassoRefutation(c) => {
            if c.init.len() != c.n || c.q.len() != c.n {
                return Err("fair_lasso_refutation vector length mismatch".into());
            }
            let Some(&[entry, _]) = c.cycle.first() else {
                return Ok(false);
            };
            let mut all_steps = Vec::with_capacity(c.stem.len() + c.cycle.len());
            all_steps.extend_from_slice(&c.stem);
            all_steps.extend_from_slice(&c.cycle);
            let first_state = c.stem.first().map(|s| s[0]).unwrap_or(entry);
            if first_state >= c.n || !c.init[first_state] {
                return Ok(false);
            }
            let lts = LtsView { n: c.n, edges: &c.edges };
            if !lts.check_edge_chain(&all_steps, entry)? {
                return Ok(false);
            }
            for clause in &c.fairness {
                let taken = c.cycle.iter().any(|&[_, a]| clause.acts.contains(&a));
                if taken {
                    continue;
                }
                let enabled_at = |s: usize| {
                    c.edges
                        .iter()
                        .any(|&[u, a, _]| u == s && clause.acts.contains(&a))
                };
                let ok = match clause.kind.as_str() {
                    "weak" => c.cycle.iter().any(|&[s, _]| !enabled_at(s)),
                    "strong" => c.cycle.iter().all(|&[s, _]| !enabled_at(s)),
                    other => return Err(format!("unknown fairness kind '{other}'")),
                };
                if !ok {
                    return Ok(false);
                }
            }
            match c.prop.as_str() {
                "eventually" => Ok(all_steps.iter().all(|&[s, _]| !c.q[s])),
                "always_eventually" => Ok(c.cycle.iter().all(|&[s, _]| !c.q[s])),
                "eventually_always" => Ok(c.cycle.iter().any(|&[s, _]| !c.q[s])),
                "leads_to" => {
                    let Some(p) = &c.p else {
                        return Err("fair_lasso_refutation leads_to missing 'p'".into());
                    };
                    if p.len() != c.n {
                        return Err("fair_lasso_refutation p length mismatch".into());
                    }
                    let Some(p_idx) = c.p_idx else {
                        return Err("fair_lasso_refutation leads_to missing 'p_idx'".into());
                    };
                    if p_idx > c.stem.len() {
                        return Ok(false);
                    }
                    let p_state = all_steps.get(p_idx).map(|s| s[0]).unwrap_or(entry);
                    Ok(p[p_state] && all_steps[p_idx..].iter().all(|&[s, _]| !c.q[s]))
                }
                other => Err(format!("fair_lasso_refutation: unknown prop '{other}'")),
            }
        }
        Certificate::DeadlockStemRefutation(c) => {
            if c.init.len() != c.n || c.q.len() != c.n {
                return Err("deadlock_stem_refutation vector length mismatch".into());
            }
            if c.end_state >= c.n {
                return Err(format!("end_state {} out of bounds for n={}", c.end_state, c.n));
            }
            let first_state = c.stem.first().map(|s| s[0]).unwrap_or(c.end_state);
            if first_state >= c.n || !c.init[first_state] {
                return Ok(false);
            }
            let lts = LtsView { n: c.n, edges: &c.edges };
            if !lts.check_edge_chain(&c.stem, c.end_state)? {
                return Ok(false);
            }
            let is_dead = !c.edges.iter().any(|&[u, _, _]| u == c.end_state);
            if !is_dead {
                return Ok(false);
            }
            match c.prop.as_str() {
                "eventually" => Ok(!c.q[c.end_state] && c.stem.iter().all(|&[s, _]| !c.q[s])),
                "leads_to" => {
                    let Some(p) = &c.p else {
                        return Err("deadlock_stem_refutation leads_to missing 'p'".into());
                    };
                    if p.len() != c.n {
                        return Err("deadlock_stem_refutation p length mismatch".into());
                    }
                    let Some(p_idx) = c.p_idx else {
                        return Err("deadlock_stem_refutation leads_to missing 'p_idx'".into());
                    };
                    if p_idx > c.stem.len() {
                        return Ok(false);
                    }
                    let p_state = c.stem.get(p_idx).map(|s| s[0]).unwrap_or(c.end_state);
                    Ok(p[p_state]
                        && !c.q[c.end_state]
                        && c.stem[p_idx..].iter().all(|&[s, _]| !c.q[s]))
                }
                other => Err(format!("deadlock_stem_refutation: unknown prop '{other}'")),
            }
        }
        Certificate::ForwardAbsorption(c) => {
            if c.alpha.len() != c.n
                || c.alpha_abs.len() != c.m
                || c.q_edges.len() != c.n
                || c.r_edges.len() != c.n
                || c.nu.len() != c.n
                || c.acc.len() != c.m
                || c.claim_lo.len() != c.m
                || c.claim_hi.len() != c.m
            {
                return Err("forward_absorption vector length mismatch".into());
            }
            let mut sum_init = Rat::ZERO;
            for &a in &c.alpha {
                if a.den == 0 || !a.is_nonneg() {
                    return Ok(false);
                }
                sum_init = sum_init.checked_add(a)?;
            }
            for &a in &c.alpha_abs {
                if a.den == 0 || !a.is_nonneg() {
                    return Ok(false);
                }
                sum_init = sum_init.checked_add(a)?;
            }
            if !sum_init.checked_le(Rat::ONE)? {
                return Ok(false);
            }
            for s in 0..c.n {
                let mut row_sum = Rat::ZERO;
                for e in &c.q_edges[s] {
                    if e.target >= c.n {
                        return Err(format!("q_edge target {} out of bounds", e.target));
                    }
                    if e.prob.den == 0 || !e.prob.is_nonneg() {
                        return Ok(false);
                    }
                    row_sum = row_sum.checked_add(e.prob)?;
                }
                for e in &c.r_edges[s] {
                    if e.target >= c.m {
                        return Err(format!("r_edge cat {} out of bounds", e.target));
                    }
                    if e.prob.den == 0 || !e.prob.is_nonneg() {
                        return Ok(false);
                    }
                    row_sum = row_sum.checked_add(e.prob)?;
                }
                if !row_sum.checked_le(Rat::ONE)? {
                    return Ok(false);
                }
            }
            let mut in_q = vec![Rat::ZERO; c.n];
            let mut acc_r = vec![Rat::ZERO; c.m];
            for u in 0..c.n {
                if c.nu[u].den == 0 || !c.nu[u].is_nonneg() {
                    return Ok(false);
                }
                for e in &c.q_edges[u] {
                    in_q[e.target] = in_q[e.target].checked_add(c.nu[u].checked_mul(e.prob)?)?;
                }
                for e in &c.r_edges[u] {
                    acc_r[e.target] = acc_r[e.target].checked_add(c.nu[u].checked_mul(e.prob)?)?;
                }
            }
            let mut sum_mu_rem = Rat::ZERO;
            for (s, &in_q_s) in in_q.iter().enumerate().take(c.n) {
                let mu_rem = c.alpha[s].checked_add(in_q_s)?.checked_sub(c.nu[s])?;
                if !mu_rem.is_nonneg() {
                    return Ok(false);
                }
                sum_mu_rem = sum_mu_rem.checked_add(mu_rem)?;
            }
            if c.rem.den == 0 || !c.rem.checked_eqv(sum_mu_rem)? {
                return Ok(false);
            }
            for (k, &acc_r_k) in acc_r.iter().enumerate().take(c.m) {
                let expected_acc = c.alpha_abs[k].checked_add(acc_r_k)?;
                if c.acc[k].den == 0 || !c.acc[k].checked_eqv(expected_acc)? {
                    return Ok(false);
                }
                if c.claim_lo[k].den == 0 || !c.claim_lo[k].checked_le(c.acc[k])? {
                    return Ok(false);
                }
                let is_empty = c.alpha_abs[k].is_zero()
                    && c.r_edges
                        .iter()
                        .all(|row| row.iter().all(|e| e.target != k || e.prob.is_zero()));
                if is_empty {
                    if c.claim_hi[k].den == 0 || !c.claim_hi[k].checked_eqv(Rat::ZERO)? {
                        return Ok(false);
                    }
                } else {
                    let ub = c.acc[k].checked_add(c.rem)?;
                    if c.claim_hi[k].den == 0 || !ub.checked_le(c.claim_hi[k])? {
                        return Ok(false);
                    }
                }
            }
            Ok(true)
        }
    }
}

pub fn verify_bundle_rust(bundle: &CertificateBundle) -> Result<BundleVerifyReport, String> {
    if bundle.schema_version != 1 {
        return Err(format!(
            "unsupported certificate bundle schema_version={} (expected 1)",
            bundle.schema_version
        ));
    }
    let mut results = Vec::with_capacity(bundle.certificates.len());
    let mut passed = 0usize;
    let mut failed = 0usize;
    for cert in &bundle.certificates {
        match verify_certificate_rust(cert) {
            Ok(valid) => {
                if valid {
                    passed += 1;
                } else {
                    failed += 1;
                }
                results.push(CertVerifyResult {
                    label: cert.label().to_string(),
                    cert_kind: cert.kind_str().to_string(),
                    valid,
                    detail: if valid {
                        None
                    } else {
                        Some("certificate failed exact Rust mirror check".into())
                    },
                });
            }
            Err(e) => {
                failed += 1;
                results.push(CertVerifyResult {
                    label: cert.label().to_string(),
                    cert_kind: cert.kind_str().to_string(),
                    valid: false,
                    detail: Some(e),
                });
            }
        }
    }
    Ok(BundleVerifyReport {
        backend: "rust_i128_mirror".into(),
        all_valid: failed == 0,
        total: results.len(),
        passed,
        failed,
        results,
    })
}

// ---------------------------------------------------------------------------
// 7. Tier-2 Lean-Proved Subprocess Verifier (`jaquay-lean-oracle`)
// ---------------------------------------------------------------------------

/// Locates the compiled Lean 4 `jaquay-lean-oracle` binary if present.
pub fn default_lean_oracle_path() -> Option<PathBuf> {
    if let Ok(p) = std::env::var("JAQUAY_LEAN_ORACLE") {
        let pb = PathBuf::from(p);
        if pb.is_file() {
            return Some(pb);
        }
    }
    let rel = Path::new("proofs/metatheory/.lake/build/bin/jaquay-lean-oracle");
    if rel.is_file() {
        return Some(rel.to_path_buf());
    }
    if let Ok(cwd) = std::env::current_dir() {
        let mut dir = Some(cwd.as_path());
        while let Some(d) = dir {
            let cand = d.join(rel);
            if cand.is_file() {
                return Some(cand);
            }
            dir = d.parent();
        }
    }
    None
}

/// Runs an external Lean 4 oracle binary on a JSON batch payload using threaded stdio pipes
/// and a hard wall-clock timeout.
pub fn run_lean_oracle_batch(
    bin: &Path,
    payload: Vec<u8>,
    timeout_secs: u64,
) -> Result<(std::process::ExitStatus, Vec<u8>, Vec<u8>), String> {
    let mut child = Command::new(bin)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .map_err(|e| format!("failed to spawn '{}': {e}", bin.display()))?;

    let mut stdin = child
        .stdin
        .take()
        .ok_or_else(|| "failed to open child stdin".to_string())?;
    let mut stdout = child
        .stdout
        .take()
        .ok_or_else(|| "failed to open child stdout".to_string())?;
    let mut stderr = child
        .stderr
        .take()
        .ok_or_else(|| "failed to open child stderr".to_string())?;

    let writer = std::thread::spawn(move || {
        let _ = stdin.write_all(&payload);
        drop(stdin);
    });
    let out_reader = std::thread::spawn(move || {
        let mut buf = Vec::new();
        let _ = stdout.read_to_end(&mut buf);
        buf
    });
    let err_reader = std::thread::spawn(move || {
        let mut buf = Vec::new();
        let _ = stderr.read_to_end(&mut buf);
        buf
    });

    let child_arc = std::sync::Arc::new(std::sync::Mutex::new(child));
    let waiter_child = std::sync::Arc::clone(&child_arc);
    let (tx, rx) = std::sync::mpsc::channel();
    let _waiter = std::thread::spawn(move || {
        let status = loop {
            let step = {
                let mut guard = waiter_child.lock().expect("child mutex poisoned");
                guard.try_wait()
            };
            match step {
                Ok(Some(st)) => break Ok(st),
                Ok(None) => std::thread::sleep(Duration::from_millis(5)),
                Err(e) => break Err(e),
            }
        };
        let _ = tx.send(status);
    });

    let wait_budget = Duration::from_secs(timeout_secs.max(1));
    let status = match rx.recv_timeout(wait_budget) {
        Ok(Ok(st)) => st,
        Ok(Err(e)) => {
            if let Ok(mut guard) = child_arc.lock() {
                let _ = guard.kill();
                let _ = guard.wait();
            }
            return Err(format!("error waiting for Lean verifier: {e}"));
        }
        Err(_) => {
            if let Ok(mut guard) = child_arc.lock() {
                let _ = guard.kill();
                let _ = guard.wait();
            }
            return Err(format!(
                "Lean 4 certificate verifier timed out after {timeout_secs}s"
            ));
        }
    };
    let _ = writer.join();
    let out_bytes = out_reader.join().unwrap_or_default();
    let err_bytes = err_reader.join().unwrap_or_default();
    Ok((status, out_bytes, err_bytes))
}

/// Verifies every certificate in `bundle` by invoking the compiled Lean 4 `jaquay-lean-oracle`
/// binary (`Cert.lean` machine-proved checkers) using threaded stdio and a hard timeout.
pub fn verify_bundle_lean(
    bundle: &CertificateBundle,
    oracle_bin: Option<&Path>,
    timeout_secs: u64,
) -> Result<BundleVerifyReport, String> {
    if bundle.schema_version != 1 {
        return Err(format!(
            "unsupported certificate bundle schema_version={} (expected 1)",
            bundle.schema_version
        ));
    }
    let bin_owned: PathBuf = match oracle_bin {
        Some(p) => p.to_path_buf(),
        None => default_lean_oracle_path().ok_or_else(|| {
            "compiled Lean 4 certificate checker `jaquay-lean-oracle` not found \
             (build it with `cd proofs/metatheory && lake build jaquay-lean-oracle` \
             or set JAQUAY_LEAN_ORACLE)"
                .to_string()
        })?,
    };
    if !bin_owned.is_file() {
        return Err(format!(
            "Lean oracle binary not found at '{}'",
            bin_owned.display()
        ));
    }
    if bundle.certificates.is_empty() {
        return Ok(BundleVerifyReport {
            backend: "lean4_cert".into(),
            all_valid: true,
            total: 0,
            passed: 0,
            failed: 0,
            results: Vec::new(),
        });
    }

    let mut queries = Vec::with_capacity(bundle.certificates.len());
    for cert in &bundle.certificates {
        let mut val = serde_json::to_value(cert)
            .map_err(|e| format!("failed to serialize certificate: {e}"))?;
        let obj = val
            .as_object_mut()
            .ok_or_else(|| "certificate must serialize to JSON object".to_string())?;
        obj.insert(
            "kind".to_string(),
            serde_json::Value::String("verify_cert".to_string()),
        );
        queries.push(val);
    }
    let payload = serde_json::to_vec(&serde_json::json!({ "queries": queries }))
        .map_err(|e| format!("failed to encode Lean batch payload: {e}"))?;

    let (status, out_bytes, err_bytes) =
        run_lean_oracle_batch(&bin_owned, payload, timeout_secs)?;

    let out_str = String::from_utf8_lossy(&out_bytes);
    let parsed: serde_json::Value = serde_json::from_str(out_str.trim()).map_err(|e| {
        let err_str = String::from_utf8_lossy(&err_bytes);
        format!(
            "Lean verifier returned non-JSON output (status={status}): {e}\nstdout: {out_str}\nstderr: {err_str}"
        )
    })?;

    if parsed.get("ok").and_then(|v| v.as_bool()) != Some(true) {
        let err_msg = parsed
            .get("error")
            .and_then(|v| v.as_str())
            .unwrap_or("unknown Lean verifier error");
        return Err(format!("Lean verifier rejected payload: {err_msg}"));
    }

    let raw_results = parsed
        .get("results")
        .and_then(|v| v.as_array())
        .ok_or_else(|| "Lean verifier output missing 'results' array".to_string())?;
    if raw_results.len() != bundle.certificates.len() {
        return Err(format!(
            "Lean verifier returned {} results for {} certificates",
            raw_results.len(),
            bundle.certificates.len()
        ));
    }

    let mut results = Vec::with_capacity(raw_results.len());
    let mut passed = 0usize;
    let mut failed = 0usize;
    for (cert, item) in bundle.certificates.iter().zip(raw_results.iter()) {
        let valid = item
            .get("valid")
            .and_then(|v| v.as_bool())
            .unwrap_or(false);
        if valid {
            passed += 1;
        } else {
            failed += 1;
        }
        results.push(CertVerifyResult {
            label: cert.label().to_string(),
            cert_kind: cert.kind_str().to_string(),
            valid,
            detail: if valid {
                None
            } else {
                Some("rejected by Lean 4 machine-proved certificate checker (Cert.lean)".into())
            },
        });
    }

    Ok(BundleVerifyReport {
        backend: "lean4_cert".into(),
        all_valid: failed == 0,
        total: results.len(),
        passed,
        failed,
        results,
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn run_lean_oracle_batch_fails_closed_on_missing_binary() {
        let missing = Path::new("/nonexistent/jaquay-lean-oracle-missing-bin");
        let err = run_lean_oracle_batch(missing, b"{}".to_vec(), 2).unwrap_err();
        assert!(err.contains("failed to spawn"), "unexpected err: {err}");
    }
}
