//! Exact-rational proof-carrying certificate builders and CLI emitters (`check`, `stats`, `blindspots`).

use super::*;

// ---------------------------------------------------------------------------
// 4. Certificate Builders (Safety, Anti-Softlock, MDP SIVI, Forward Absorption)
// ---------------------------------------------------------------------------

fn graph_adj_and_init(graph: &StateGraph) -> (Vec<bool>, Vec<Vec<usize>>) {
    let n = graph.states.len();
    let mut init = vec![false; n];
    init[..graph.num_roots.min(n)].fill(true);
    let mut adj = Vec::with_capacity(n);
    for s in 0..n {
        let mut nbrs: Vec<usize> = graph.edges[s].iter().map(|&(_, t)| t).collect();
        nbrs.sort_unstable();
        nbrs.dedup();
        adj.push(nbrs);
    }
    (init, adj)
}

fn eval_state_ctl_predicate(
    prog: &CompiledProgram,
    graph: &StateGraph,
    f: &IrCtlFormula,
    nav_cache: &mut NavCache,
) -> Option<Vec<bool>> {
    let n = graph.states.len();
    match f {
        IrCtlFormula::Atom(expr) => {
            let uses_nav = expr_uses_nav(expr);
            Some(
                (0..n)
                    .map(|s| {
                        eval_expr_on_cached(prog, &graph.states[s], s, expr, uses_nav, nav_cache)
                    })
                    .collect(),
            )
        }
        IrCtlFormula::Not(inner) => {
            let v = eval_state_ctl_predicate(prog, graph, inner, nav_cache)?;
            Some(v.into_iter().map(|b| !b).collect())
        }
        IrCtlFormula::And(a, b) => {
            let va = eval_state_ctl_predicate(prog, graph, a, nav_cache)?;
            let vb = eval_state_ctl_predicate(prog, graph, b, nav_cache)?;
            Some(va.into_iter().zip(vb).map(|(x, y)| x && y).collect())
        }
        IrCtlFormula::Or(a, b) => {
            let va = eval_state_ctl_predicate(prog, graph, a, nav_cache)?;
            let vb = eval_state_ctl_predicate(prog, graph, b, nav_cache)?;
            Some(va.into_iter().zip(vb).map(|(x, y)| x || y).collect())
        }
        IrCtlFormula::Implies(a, b) => {
            let va = eval_state_ctl_predicate(prog, graph, a, nav_cache)?;
            let vb = eval_state_ctl_predicate(prog, graph, b, nav_cache)?;
            Some(va.into_iter().zip(vb).map(|(x, y)| !x || y).collect())
        }
        _ => None,
    }
}

fn reconstruct_state_trace(graph: &StateGraph, mut sid: usize) -> Vec<usize> {
    let mut rev = vec![sid];
    while let Some((pid, _)) = graph.parent[sid] {
        rev.push(pid);
        sid = pid;
    }
    rev.reverse();
    rev
}

pub fn build_safety_or_refutation_cert(
    label: String,
    graph: &StateGraph,
    prop: Vec<bool>,
) -> Certificate {
    let n = graph.states.len();
    let (init, adj) = graph_adj_and_init(graph);
    if let Some(bad_sid) = prop.iter().position(|&p| !p) {
        let trace = reconstruct_state_trace(graph, bad_sid);
        Certificate::SafetyRefutation(SafetyRefutationCert {
            label,
            n,
            init,
            adj,
            prop,
            trace,
        })
    } else {
        Certificate::Safety(SafetyCert {
            label,
            n,
            init,
            adj,
            prop,
            inv: vec![true; n],
        })
    }
}

pub fn build_no_softlock_or_refutation_cert(
    label: String,
    graph: &StateGraph,
    ended: Vec<bool>,
    goal: Vec<bool>,
) -> Certificate {
    let n = graph.states.len();
    let (init, adj) = graph_adj_and_init(graph);
    // Compute exact backward `EF(goal)` winning set and shortest-distance rank via BFS on `graph.preds`.
    let mut win = vec![false; n];
    let mut rank = vec![0usize; n];
    let mut q = VecDeque::new();
    for s in 0..n {
        if goal[s] {
            win[s] = true;
            rank[s] = 0;
            q.push_back(s);
        }
    }
    while let Some(u) = q.pop_front() {
        for &p in &graph.preds[u] {
            if !win[p] {
                win[p] = true;
                rank[p] = rank[u] + 1;
                q.push_back(p);
            }
        }
    }
    if let Some(bad_sid) = (0..n).find(|&s| !ended[s] && !win[s]) {
        // Complement of backward `EF(goal)` is automatically a step-closed trap disjoint from `goal`.
        let trap: Vec<bool> = win.iter().map(|&w| !w).collect();
        let trace = reconstruct_state_trace(graph, bad_sid);
        Certificate::NoSoftlockRefutation(NoSoftlockRefutationCert {
            label,
            n,
            init,
            adj,
            ended,
            goal,
            trap,
            trace,
        })
    } else {
        Certificate::NoSoftlock(NoSoftlockCert {
            label,
            n,
            init,
            adj,
            ended,
            goal,
            inv: vec![true; n],
            win,
            rank,
        })
    }
}

pub fn build_no_softlock_cert(
    label: String,
    graph: &StateGraph,
    ended: Vec<bool>,
    goal: Vec<bool>,
) -> Option<NoSoftlockCert> {
    match build_no_softlock_or_refutation_cert(label, graph, ended, goal) {
        Certificate::NoSoftlock(c) => Some(c),
        _ => None,
    }
}

pub fn build_deadlock_free_or_refutation_cert(
    label: String,
    graph: &StateGraph,
    unless: Vec<bool>,
) -> Certificate {
    let n = graph.states.len();
    let (init, adj) = graph_adj_and_init(graph);
    if let Some(bad_sid) = (0..n).find(|&s| !unless[s] && adj[s].is_empty()) {
        let trace = reconstruct_state_trace(graph, bad_sid);
        Certificate::DeadlockFreeRefutation(DeadlockFreeRefutationCert {
            label,
            n,
            init,
            adj,
            unless,
            trace,
        })
    } else {
        Certificate::DeadlockFree(DeadlockFreeCert {
            label,
            n,
            init,
            adj,
            unless,
            inv: vec![true; n],
        })
    }
}

struct LtsEncoding {
    init: Vec<bool>,
    edges: Vec<[usize; 3]>,
    label_to_id: HashMap<jaquay_ir::TransitionLabel, usize>,
    fairness: Vec<CertFairClause>,
}

fn build_lts_encoding(
    prog: &CompiledProgram,
    graph: &StateGraph,
    fairness: &[jaquay_lang::FairnessClause],
) -> LtsEncoding {
    let n = graph.states.len();
    let mut init = vec![false; n];
    init[..graph.num_roots.min(n)].fill(true);
    let mut label_to_id: HashMap<jaquay_ir::TransitionLabel, usize> = HashMap::new();
    let mut id_to_label: Vec<jaquay_ir::TransitionLabel> = Vec::new();
    let mut edges: Vec<[usize; 3]> = Vec::new();
    for (u, outs) in graph.edges.iter().enumerate() {
        for (lbl, v) in outs {
            let act_id = *label_to_id.entry(lbl.clone()).or_insert_with(|| {
                let id = id_to_label.len();
                id_to_label.push(lbl.clone());
                id
            });
            edges.push([u, act_id, *v]);
        }
    }
    let cert_fairness: Vec<CertFairClause> = fairness
        .iter()
        .map(|fc| {
            let kind = match fc.kind {
                jaquay_lang::FairnessKind::Weak => "weak",
                jaquay_lang::FairnessKind::Strong => "strong",
            }
            .to_string();
            let acts: Vec<usize> = id_to_label
                .iter()
                .enumerate()
                .filter(|(_, lbl)| crate::ltl::label_matches_selector(prog, lbl, &fc.action_selector))
                .map(|(id, _)| id)
                .collect();
            CertFairClause { kind, acts }
        })
        .collect();
    LtsEncoding {
        init,
        edges,
        label_to_id,
        fairness: cert_fairness,
    }
}

fn match_label_walk(
    graph: &StateGraph,
    label_to_id: &HashMap<jaquay_ir::TransitionLabel, usize>,
    start: usize,
    labels: &[jaquay_ir::TransitionLabel],
    expected_end: usize,
) -> Option<Vec<[usize; 2]>> {
    fn dfs(
        graph: &StateGraph,
        label_to_id: &HashMap<jaquay_ir::TransitionLabel, usize>,
        cur: usize,
        labels: &[jaquay_ir::TransitionLabel],
        expected_end: usize,
        acc: &mut Vec<[usize; 2]>,
    ) -> bool {
        if labels.is_empty() {
            return cur == expected_end;
        }
        let target_lbl = &labels[0];
        let Some(&act_id) = label_to_id.get(target_lbl) else {
            return false;
        };
        for (lbl, next) in &graph.edges[cur] {
            if lbl == target_lbl {
                acc.push([cur, act_id]);
                if dfs(graph, label_to_id, *next, &labels[1..], expected_end, acc) {
                    return true;
                }
                acc.pop();
            }
        }
        false
    }
    let mut acc = Vec::with_capacity(labels.len());
    if dfs(graph, label_to_id, start, labels, expected_end, &mut acc) {
        Some(acc)
    } else {
        None
    }
}

fn try_build_temporal_cert(
    prog: &CompiledProgram,
    graph: &StateGraph,
    name: &str,
    fairness: &[jaquay_lang::FairnessClause],
    prop: &jaquay_ir::IrLtlProp,
    nav_cache: &mut NavCache,
) -> Result<Certificate, OmittedProperty> {
    let n = graph.states.len();
    let eval_pred = |e: &IrExpr, nc: &mut NavCache| -> Vec<bool> {
        let uses_nav = expr_uses_nav(e);
        (0..n)
            .map(|s| eval_expr_on_cached(prog, &graph.states[s], s, e, uses_nav, nc))
            .collect()
    };
    let matcher = |l: &jaquay_ir::TransitionLabel, s: &str| {
        crate::ltl::label_matches_selector(prog, l, s)
    };

    match prop {
        jaquay_ir::IrLtlProp::Always(p) => {
            let p_vec = eval_pred(p, nav_cache);
            Ok(build_safety_or_refutation_cert(
                format!("temporal:{name}"),
                graph,
                p_vec,
            ))
        }
        jaquay_ir::IrLtlProp::Eventually(q) => {
            let q_vec = eval_pred(q, nav_cache);
            let not_q: Vec<bool> = q_vec.iter().map(|&b| !b).collect();
            let starts: Vec<usize> = (0..graph.num_roots).filter(|&r| not_q[r]).collect();
            if starts.is_empty() {
                return Err(OmittedProperty {
                    label: format!("temporal:{name}"),
                    kind: "temporal".into(),
                    reason: "passing LTL property has no completeness certificate yet in Cert.lean"
                        .into(),
                });
            }
            let allowed = crate::ltl::reachable_within_mask(graph, &starts, &not_q);
            let Some((entry_sid, cycle_labels)) =
                crate::ltl::find_fair_cycle_or_stutter_mask(&matcher, graph, &allowed, fairness)
            else {
                return Err(OmittedProperty {
                    label: format!("temporal:{name}"),
                    kind: "temporal".into(),
                    reason: "passing LTL property has no completeness certificate yet in Cert.lean"
                        .into(),
                });
            };
            let (root_sid, stem_labels) =
                crate::ltl::bfs_path_within(graph, &starts, &not_q, entry_sid)
                    .unwrap_or((starts[0], Vec::new()));
            let lts = build_lts_encoding(prog, graph, fairness);
            let Some(stem) =
                match_label_walk(graph, &lts.label_to_id, root_sid, &stem_labels, entry_sid)
            else {
                return Err(OmittedProperty {
                    label: format!("temporal:{name}"),
                    kind: "temporal".into(),
                    reason: "failed to reconstruct LTS stem steps for refutation certificate"
                        .into(),
                });
            };
            if cycle_labels.is_empty() {
                Ok(Certificate::DeadlockStemRefutation(
                    DeadlockStemRefutationCert {
                        label: format!("temporal:{name}"),
                        n,
                        init: lts.init,
                        edges: lts.edges,
                        prop: "eventually".into(),
                        q: q_vec,
                        p: None,
                        p_idx: None,
                        stem,
                        end_state: entry_sid,
                    },
                ))
            } else {
                let Some(cycle) =
                    match_label_walk(graph, &lts.label_to_id, entry_sid, &cycle_labels, entry_sid)
                else {
                    return Err(OmittedProperty {
                        label: format!("temporal:{name}"),
                        kind: "temporal".into(),
                        reason:
                            "failed to reconstruct LTS cycle steps for refutation certificate"
                                .into(),
                    });
                };
                Ok(Certificate::FairLassoRefutation(FairLassoRefutationCert {
                    label: format!("temporal:{name}"),
                    n,
                    init: lts.init,
                    edges: lts.edges,
                    fairness: lts.fairness,
                    prop: "eventually".into(),
                    q: q_vec,
                    p: None,
                    p_idx: None,
                    stem,
                    cycle,
                }))
            }
        }
        jaquay_ir::IrLtlProp::LeadsTo(p, q) => {
            let p_vec = eval_pred(p, nav_cache);
            let q_vec = eval_pred(q, nav_cache);
            let not_q: Vec<bool> = q_vec.iter().map(|&b| !b).collect();
            let starts: Vec<usize> = (0..n).filter(|&i| p_vec[i] && not_q[i]).collect();
            if starts.is_empty() {
                return Err(OmittedProperty {
                    label: format!("temporal:{name}"),
                    kind: "temporal".into(),
                    reason: "passing LTL property has no completeness certificate yet in Cert.lean"
                        .into(),
                });
            }
            let allowed = crate::ltl::reachable_within_mask(graph, &starts, &not_q);
            let Some((entry_sid, cycle_labels)) =
                crate::ltl::find_fair_cycle_or_stutter_mask(&matcher, graph, &allowed, fairness)
            else {
                return Err(OmittedProperty {
                    label: format!("temporal:{name}"),
                    kind: "temporal".into(),
                    reason: "passing LTL property has no completeness certificate yet in Cert.lean"
                        .into(),
                });
            };
            let (p_start, tail_labels) =
                crate::ltl::bfs_path_within(graph, &starts, &not_q, entry_sid)
                    .unwrap_or((entry_sid, Vec::new()));
            let prefix_states = reconstruct_state_trace(graph, p_start);
            let root_sid = prefix_states[0];
            let prefix_labels = graph.trace_labels_to(p_start);
            let lts = build_lts_encoding(prog, graph, fairness);
            let Some(mut stem) =
                match_label_walk(graph, &lts.label_to_id, root_sid, &prefix_labels, p_start)
            else {
                return Err(OmittedProperty {
                    label: format!("temporal:{name}"),
                    kind: "temporal".into(),
                    reason: "failed to reconstruct LTS prefix steps for leads_to refutation".into(),
                });
            };
            let p_idx = stem.len();
            let Some(tail_steps) =
                match_label_walk(graph, &lts.label_to_id, p_start, &tail_labels, entry_sid)
            else {
                return Err(OmittedProperty {
                    label: format!("temporal:{name}"),
                    kind: "temporal".into(),
                    reason: "failed to reconstruct LTS tail steps for leads_to refutation".into(),
                });
            };
            stem.extend(tail_steps);
            if cycle_labels.is_empty() {
                Ok(Certificate::DeadlockStemRefutation(
                    DeadlockStemRefutationCert {
                        label: format!("temporal:{name}"),
                        n,
                        init: lts.init,
                        edges: lts.edges,
                        prop: "leads_to".into(),
                        q: q_vec,
                        p: Some(p_vec),
                        p_idx: Some(p_idx),
                        stem,
                        end_state: entry_sid,
                    },
                ))
            } else {
                let Some(cycle) =
                    match_label_walk(graph, &lts.label_to_id, entry_sid, &cycle_labels, entry_sid)
                else {
                    return Err(OmittedProperty {
                        label: format!("temporal:{name}"),
                        kind: "temporal".into(),
                        reason:
                            "failed to reconstruct LTS cycle steps for leads_to refutation".into(),
                    });
                };
                Ok(Certificate::FairLassoRefutation(FairLassoRefutationCert {
                    label: format!("temporal:{name}"),
                    n,
                    init: lts.init,
                    edges: lts.edges,
                    fairness: lts.fairness,
                    prop: "leads_to".into(),
                    q: q_vec,
                    p: Some(p_vec),
                    p_idx: Some(p_idx),
                    stem,
                    cycle,
                }))
            }
        }
        jaquay_ir::IrLtlProp::Until(..)
        | jaquay_ir::IrLtlProp::WeakUntil(..)
        | jaquay_ir::IrLtlProp::Formula(..) => Err(OmittedProperty {
            label: format!("temporal:{name}"),
            kind: "temporal".into(),
            reason: "general LTL until/formula certificates are not yet supported by Cert.lean"
                .into(),
        }),
    }
}

pub(super) fn act_exp_exact(edges: &[RatEdge], v: &[Rat]) -> Result<Rat, String> {
    let mut sum = Rat::ZERO;
    for e in edges {
        let term = e.prob.checked_mul(v[e.target])?;
        sum = sum.checked_add(term)?;
    }
    Ok(sum)
}

fn quant_den_for_eps(eps: f64) -> u128 {
    if eps < 1e-8 {
        10_000_000_000u128 // 10^10
    } else {
        1_000_000_000u128 // 10^9
    }
}

/// Builds an exact rational `MdpSiviCert` for `P_max` or `P_min` using exact fixed-denominator
/// monotone Bellman repair (zero floating-point trust in the emitted certificate).
pub fn build_mdp_sivi_cert(
    label: String,
    mdp: &ExactMdp,
    target: &[bool],
    mode: MdpOptMode,
    eps: f64,
    max_iters: usize,
    threshold: Option<ThresholdSpec>,
) -> Result<MdpSiviCert, String> {
    mdp.build_sivi_cert(label, target, mode, eps, max_iters, threshold)
}

impl ExactMdp {
    fn build_sivi_cert(
        &self,
        label: String,
        target: &[bool],
        mode: MdpOptMode,
        eps: f64,
        max_iters: usize,
        threshold: Option<ThresholdSpec>,
    ) -> Result<MdpSiviCert, String> {
        let mdp = self;
        let n = mdp.num_states;
        if target.len() != n {
            return Err(format!("target length {} != num_states {n}", target.len()));
        }
        if mdp.init_states.is_empty() {
            return Err("cannot emit MDP certificate for empty initial state set".into());
        }

    let f64_mdp = mdp.to_f64_mdp();
    let intervals = match mode {
        MdpOptMode::Max => f64_mdp.reach_prob_max(target, eps, max_iters)?,
        MdpOptMode::Min => f64_mdp.reach_prob_min(target, eps, max_iters)?,
    };

    let den = quant_den_for_eps(eps);
    let max_repair_passes = max_iters.max(10_000);

    let (lo, hi, policy, rank) = match mode {
        MdpOptMode::Max => {
            // Backward BFS from target to detect exact `prob0`.
            let mut rev: Vec<Vec<usize>> = vec![Vec::new(); n];
            for s in 0..n {
                for act in &mdp.actions[s] {
                    for e in &act.transitions {
                        if e.prob.is_pos() {
                            rev[e.target].push(s);
                        }
                    }
                }
            }
            let mut can_reach = target.to_vec();
            let mut q: VecDeque<usize> = (0..n).filter(|&s| target[s]).collect();
            while let Some(u) = q.pop_front() {
                for &p in &rev[u] {
                    if !can_reach[p] {
                        can_reach[p] = true;
                        q.push_back(p);
                    }
                }
            }

            // 1. Upper bound `hi`: seed from `ceil_D(hi_f64)`, then monotone upward repair.
            let mut hi: Vec<Rat> = (0..n)
                .map(|s| {
                    if target[s] {
                        Rat::ONE
                    } else if !can_reach[s] {
                        Rat::ZERO
                    } else {
                        Rat::from_f64_unit_ceil(intervals[s].hi, den)
                    }
                })
                .collect();
            let mut repaired_hi = false;
            for _ in 0..max_repair_passes {
                let mut changed = false;
                for s in 0..n {
                    if target[s] {
                        continue;
                    }
                    let mut max_exp = Rat::ZERO;
                    for act in &mdp.actions[s] {
                        let e = act_exp_exact(&act.transitions, &hi)?;
                        if !e.checked_le(max_exp)? {
                            max_exp = e;
                        }
                    }
                    if !max_exp.checked_le(hi[s])? {
                        let bumped = max_exp.ceil_with_den(den)?;
                        hi[s] = if bumped.checked_le(Rat::ONE)? {
                            bumped
                        } else {
                            Rat::ONE
                        };
                        changed = true;
                    }
                }
                if !changed {
                    repaired_hi = true;
                    break;
                }
            }
            if !repaired_hi {
                return Err(format!(
                    "P_max upper-bound exact rational repair did not converge in {max_repair_passes} passes"
                ));
            }

            // 2. Lower bound `lo` + witness policy `pol` + witness `rank`:
            //    Build `pol` & `rank` layer-by-layer from `target` using near-optimal actions
            //    so every state with `lo > 0` has an EC-free positive-probability step decreasing `rank`.
            let mut ranked = vec![false; n];
            let mut rank = vec![0usize; n];
            let mut policy = vec![0usize; n];
            for s in 0..n {
                if target[s] {
                    ranked[s] = true;
                    rank[s] = 0;
                }
            }
            let opt_tol = (eps * 16.0).max(1e-7);
            let mut layer = 1usize;
            loop {
                let mut newly_ranked = Vec::new();
                for s in 0..n {
                    if ranked[s] || !can_reach[s] || intervals[s].lo <= 0.0 {
                        continue;
                    }
                    let mut best_act: Option<(usize, f64)> = None;
                    for (a_idx, act) in mdp.actions[s].iter().enumerate() {
                        let hits_ranked = act
                            .transitions
                            .iter()
                            .any(|e| e.prob.is_pos() && ranked[e.target]);
                        if !hits_ranked {
                            continue;
                        }
                        let exp_f64: f64 = act
                            .transitions
                            .iter()
                            .map(|e| e.prob.to_f64() * intervals[e.target].lo)
                            .sum();
                        if exp_f64 + opt_tol >= intervals[s].lo
                            && best_act.is_none_or(|(_, prev)| exp_f64 > prev)
                        {
                            best_act = Some((a_idx, exp_f64));
                        }
                    }
                    if let Some((a_idx, _)) = best_act {
                        newly_ranked.push((s, a_idx));
                    }
                }
                if newly_ranked.is_empty() {
                    break;
                }
                for (s, a_idx) in newly_ranked {
                    ranked[s] = true;
                    rank[s] = layer;
                    policy[s] = a_idx;
                }
                layer += 1;
            }

            let mut lo: Vec<Rat> = (0..n)
                .map(|s| {
                    if target[s] {
                        Rat::ONE
                    } else if !ranked[s] {
                        Rat::ZERO
                    } else {
                        Rat::from_f64_unit_floor(intervals[s].lo, den)
                    }
                })
                .collect();

            // Monotone downward repair of `lo` under fixed witness policy `policy`.
            let mut repaired_lo = false;
            for _ in 0..max_repair_passes {
                let mut changed = false;
                for s in 0..n {
                    if target[s] || !lo[s].is_pos() {
                        continue;
                    }
                    let rhs = act_exp_exact(&mdp.actions[s][policy[s]].transitions, &lo)?;
                    if !lo[s].checked_le(rhs)? {
                        let floored = rhs.floor_with_den(den)?;
                        lo[s] = if floored.is_nonneg() {
                            floored
                        } else {
                            Rat::ZERO
                        };
                        changed = true;
                    }
                }
                if !changed {
                    repaired_lo = true;
                    break;
                }
            }
            if !repaired_lo {
                return Err(format!(
                    "P_max lower-bound exact rational repair did not converge in {max_repair_passes} passes"
                ));
            }
            (lo, hi, policy, rank)
        }
        MdpOptMode::Min => {
            // 1. Universal rank on `R*` (`forall_can_reach` iteration numbers).
            let mut ranked = vec![false; n];
            let mut rank = vec![0usize; n];
            for s in 0..n {
                if target[s] {
                    ranked[s] = true;
                    rank[s] = 0;
                }
            }
            let mut layer = 1usize;
            loop {
                let mut newly = Vec::new();
                for s in 0..n {
                    if ranked[s] || mdp.actions[s].is_empty() {
                        continue;
                    }
                    let all_hit = mdp.actions[s].iter().all(|act| {
                        act.transitions
                            .iter()
                            .any(|e| e.prob.is_pos() && ranked[e.target])
                    });
                    if all_hit {
                        newly.push(s);
                    }
                }
                if newly.is_empty() {
                    break;
                }
                for s in newly {
                    ranked[s] = true;
                    rank[s] = layer;
                }
                layer += 1;
            }

            // 2. Lower bound `lo`: seed from `floor_D(lo_f64)` on `ranked`, monotone downward repair.
            let mut lo: Vec<Rat> = (0..n)
                .map(|s| {
                    if target[s] {
                        Rat::ONE
                    } else if !ranked[s] {
                        Rat::ZERO
                    } else {
                        Rat::from_f64_unit_floor(intervals[s].lo, den)
                    }
                })
                .collect();
            let mut repaired_lo = false;
            for _ in 0..max_repair_passes {
                let mut changed = false;
                for s in 0..n {
                    if target[s] || !lo[s].is_pos() {
                        continue;
                    }
                    let mut min_exp: Option<Rat> = None;
                    for act in &mdp.actions[s] {
                        let e = act_exp_exact(&act.transitions, &lo)?;
                        if min_exp.is_none_or(|cur| e.checked_le(cur).unwrap_or(false)) {
                            min_exp = Some(e);
                        }
                    }
                    let rhs = min_exp.unwrap_or(Rat::ZERO);
                    if !lo[s].checked_le(rhs)? {
                        let floored = rhs.floor_with_den(den)?;
                        lo[s] = if floored.is_nonneg() {
                            floored
                        } else {
                            Rat::ZERO
                        };
                        changed = true;
                    }
                }
                if !changed {
                    repaired_lo = true;
                    break;
                }
            }
            if !repaired_lo {
                return Err(format!(
                    "P_min lower-bound exact rational repair did not converge in {max_repair_passes} passes"
                ));
            }

            // 3. Upper bound `hi` + minimizing witness policy `policy`.
            let mut hi: Vec<Rat> = (0..n)
                .map(|s| {
                    if target[s] {
                        Rat::ONE
                    } else if !ranked[s] {
                        Rat::ZERO
                    } else {
                        Rat::from_f64_unit_ceil(intervals[s].hi, den)
                    }
                })
                .collect();
            let mut policy = vec![0usize; n];
            for s in 0..n {
                if target[s] || mdp.actions[s].is_empty() {
                    continue;
                }
                let mut best_idx = 0usize;
                let mut best_val: Option<Rat> = None;
                for (a_idx, act) in mdp.actions[s].iter().enumerate() {
                    let e = act_exp_exact(&act.transitions, &hi)?;
                    if best_val.is_none_or(|cur| !cur.checked_le(e).unwrap_or(true)) {
                        best_val = Some(e);
                        best_idx = a_idx;
                    }
                }
                policy[s] = best_idx;
            }
            let mut repaired_hi = false;
            for _ in 0..max_repair_passes {
                let mut changed = false;
                for s in 0..n {
                    if target[s] || mdp.actions[s].is_empty() {
                        continue;
                    }
                    let rhs = act_exp_exact(&mdp.actions[s][policy[s]].transitions, &hi)?;
                    if !rhs.checked_le(hi[s])? {
                        let bumped = rhs.ceil_with_den(den)?;
                        hi[s] = if bumped.checked_le(Rat::ONE)? {
                            bumped
                        } else {
                            Rat::ONE
                        };
                        changed = true;
                    }
                }
                if !changed {
                    repaired_hi = true;
                    break;
                }
            }
            if !repaired_hi {
                return Err(format!(
                    "P_min upper-bound exact rational repair did not converge in {max_repair_passes} passes"
                ));
            }
            (lo, hi, policy, rank)
        }
    };

    let cert = MdpSiviCert {
        label,
        n,
        init: mdp.init_states.clone(),
        actions: mdp.raw_actions(),
        target: target.to_vec(),
        mode,
        lo,
        hi,
        policy,
        rank,
        threshold,
    };
    Ok(cert)
    }
}

/// Builds an exact rational `ForwardAbsorptionCert` from an exact sparse absorbing chain
/// `(alpha, alpha_abs, q_edges, r_edges)`.
#[allow(clippy::too_many_arguments)]
pub fn build_forward_absorption_cert(
    label: String,
    category_labels: Vec<String>,
    alpha: Vec<Rat>,
    alpha_abs: Vec<Rat>,
    q_edges: Vec<Vec<RatEdge>>,
    r_edges: Vec<Vec<RatEdge>>,
    eps: f64,
    max_iters: usize,
) -> Result<ForwardAbsorptionCert, String> {
    let n = alpha.len();
    let m = alpha_abs.len();
    if q_edges.len() != n || r_edges.len() != n {
        return Err("absorbing chain edge vector length mismatch".into());
    }

    // 1. Run fast `f64` forward propagation to obtain untrusted occupation-measure seed `nu_f64`.
    let mut mu: Vec<f64> = alpha.iter().map(|r| r.to_f64()).collect();
    let mut nu_f64 = vec![0.0f64; n];
    let mut rem_f64: f64 = mu.iter().sum();
    for _ in 0..max_iters {
        if rem_f64 <= eps {
            break;
        }
        let mut mu_next = vec![0.0f64; n];
        for s in 0..n {
            let ms = mu[s];
            if ms <= 0.0 {
                continue;
            }
            nu_f64[s] += ms;
            for e in &q_edges[s] {
                mu_next[e.target] += ms * e.prob.to_f64();
            }
        }
        mu = mu_next;
        rem_f64 = mu.iter().sum();
    }

    // 2. Quantize `nu` downward and run exact monotone downward flow repair until
    //    `nu[s] <= alpha[s] + ∑_u nu[u] Q(u, s)` holds everywhere in exact `Rat`.
    let den = quant_den_for_eps(eps);
    let mut nu = Vec::with_capacity(n);
    for &v in &nu_f64 {
        nu.push(Rat::from_f64_nonneg_floor(v, den)?);
    }

    let max_repair_passes = max_iters.max(10_000);
    let mut in_q = vec![Rat::ZERO; n];
    let mut repaired = false;
    for _ in 0..max_repair_passes {
        in_q.fill(Rat::ZERO);
        for u in 0..n {
            if !nu[u].is_pos() {
                continue;
            }
            for e in &q_edges[u] {
                let contrib = nu[u].checked_mul(e.prob)?;
                in_q[e.target] = in_q[e.target].checked_add(contrib)?;
            }
        }
        let mut changed = false;
        for s in 0..n {
            let rhs = alpha[s].checked_add(in_q[s])?;
            if !nu[s].checked_le(rhs)? {
                let floored = rhs.floor_with_den(den)?;
                nu[s] = if floored.is_nonneg() {
                    floored
                } else {
                    Rat::ZERO
                };
                changed = true;
            }
        }
        if !changed {
            repaired = true;
            break;
        }
    }
    if !repaired {
        return Err(format!(
            "forward absorption occupation repair did not converge in {max_repair_passes} passes"
        ));
    }

    // 3. Recompute exact `mu_rem`, `rem`, `acc`, and empty-category guarded `claim_lo`/`claim_hi`.
    in_q.fill(Rat::ZERO);
    let mut acc_r = vec![Rat::ZERO; m];
    for u in 0..n {
        if !nu[u].is_pos() {
            continue;
        }
        for e in &q_edges[u] {
            in_q[e.target] = in_q[e.target].checked_add(nu[u].checked_mul(e.prob)?)?;
        }
        for e in &r_edges[u] {
            acc_r[e.target] = acc_r[e.target].checked_add(nu[u].checked_mul(e.prob)?)?;
        }
    }

    let mut rem = Rat::ZERO;
    for s in 0..n {
        let lhs = alpha[s].checked_add(in_q[s])?;
        let mu_rem_s = lhs.checked_sub(nu[s])?;
        rem = rem.checked_add(mu_rem_s)?;
    }

    let mut acc = Vec::with_capacity(m);
    let mut claim_lo = Vec::with_capacity(m);
    let mut claim_hi = Vec::with_capacity(m);
    for k in 0..m {
        let a_k = alpha_abs[k].checked_add(acc_r[k])?;
        let is_empty = alpha_abs[k].is_zero()
            && r_edges
                .iter()
                .all(|row| row.iter().all(|e| e.target != k || e.prob.is_zero()));
        let hi_k = if is_empty {
            Rat::ZERO
        } else {
            a_k.checked_add(rem)?
        };
        acc.push(a_k);
        claim_lo.push(a_k);
        claim_hi.push(hi_k);
    }

    Ok(ForwardAbsorptionCert {
        label,
        n,
        m,
        category_labels,
        alpha,
        alpha_abs,
        q_edges,
        r_edges,
        nu,
        acc,
        rem,
        claim_lo,
        claim_hi,
    })
}

// ---------------------------------------------------------------------------
// 5. High-Level Emitters for `jaquay check`, `jaquay stats`, `jaquay blindspots`
// ---------------------------------------------------------------------------

fn ensure_complete_sound_graph(
    graph: &StateGraph,
    context: &str,
    max_states: usize,
) -> Result<(), String> {
    if graph.truncated {
        return Err(format!(
            "state-space exploration truncated at max_states={max_states}; refusing to emit {context} certificates (fail-closed)"
        ));
    }
    if let Some((_, lbl, viol)) = graph.runtime_violations.first() {
        return Err(format!(
            "state-space exploration recorded {} runtime contract violation(s) (first on {lbl:?}: {viol:?}); refusing to emit {context} certificates over a graph with dropped crashing transitions (fail-closed)",
            graph.runtime_violations.len()
        ));
    }
    Ok(())
}

/// Emits proof-carrying certificates for `jaquay check` (safety invariants, safety refutations,
/// anti-softlock ranking witnesses, and `prob_min`/`prob_max` SIVI bounds).
/// Fails closed if state-space exploration is truncated or recorded any runtime violation.
pub fn emit_check_certificates(
    prog: &CompiledProgram,
    opts: CheckOptions,
) -> Result<CertificateBundle, String> {
    let graph = StateGraph::explore_with_options(prog, opts);
    ensure_complete_sound_graph(&graph, "check", opts.max_states)?;
    let n = graph.states.len();
    let mut nav_cache = NavCache::new(n, prog.regions.len());
    let mut certs = Vec::new();
    let mut omitted_properties = Vec::new();
    let mut exact_mdp_opt: Option<(ExactMdp, Option<StateGraph>)> = None;

    for prop in &prog.properties {
        match prop {
            IrProperty::Invariant { name, expr } => {
                let uses_nav = expr_uses_nav(expr);
                let p_vec: Vec<bool> = (0..n)
                    .map(|s| {
                        eval_expr_on_cached(
                            prog,
                            &graph.states[s],
                            s,
                            expr,
                            uses_nav,
                            &mut nav_cache,
                        )
                    })
                    .collect();
                certs.push(build_safety_or_refutation_cert(
                    format!("invariant:{name}"),
                    &graph,
                    p_vec,
                ));
            }
            IrProperty::NoSoftlock { name, formula } | IrProperty::Ctl { name, formula } => {
                let prefix = if matches!(prop, IrProperty::NoSoftlock { .. }) {
                    "no_softlock"
                } else {
                    "ctl"
                };
                if let IrCtlFormula::AG(inner) = formula {
                    if let Some((ended, goal)) =
                        try_decompose_no_softlock(prog, &graph, inner, &mut nav_cache)
                    {
                        certs.push(build_no_softlock_or_refutation_cert(
                            format!("{prefix}:{name}"),
                            &graph,
                            ended,
                            goal,
                        ));
                    } else if let Some(p_vec) =
                        eval_state_ctl_predicate(prog, &graph, inner, &mut nav_cache)
                    {
                        certs.push(build_safety_or_refutation_cert(
                            format!("{prefix}:{name}"),
                            &graph,
                            p_vec,
                        ));
                    } else {
                        omitted_properties.push(OmittedProperty {
                            label: format!("{prefix}:{name}"),
                            kind: prefix.into(),
                            reason: "nested CTL formula inside AG is not yet supported by Cert.lean".into(),
                        });
                    }
                } else {
                    omitted_properties.push(OmittedProperty {
                        label: format!("{prefix}:{name}"),
                        kind: prefix.into(),
                        reason: "non-AG CTL formula is not yet supported by Cert.lean".into(),
                    });
                }
            }
            IrProperty::ProbMin {
                name,
                target,
                op,
                num,
                den,
            }
            | IrProperty::ProbMax {
                name,
                target,
                op,
                num,
                den,
            } => {
                let is_max = matches!(prop, IrProperty::ProbMax { .. });
                if exact_mdp_opt.is_none() {
                    // Build unreduced graph if symmetry/POR was on so probabilities are exact.
                    if opts.use_symmetry || opts.use_por {
                        let raw_opts = CheckOptions {
                            max_states: opts.max_states,
                            use_symmetry: false,
                            use_por: false,
                        };
                        let raw_graph = StateGraph::explore_with_options(prog, raw_opts);
                        ensure_complete_sound_graph(
                            &raw_graph,
                            "unreduced probabilistic check",
                            opts.max_states,
                        )?;
                        let mdp = ExactMdp::from_graph(prog, &raw_graph)?;
                        exact_mdp_opt = Some((mdp, Some(raw_graph)));
                    } else {
                        let mdp = ExactMdp::from_graph(prog, &graph)?;
                        exact_mdp_opt = Some((mdp, None));
                    }
                }
                let (mdp, raw_graph_opt) = exact_mdp_opt.as_ref().unwrap();
                let uses_nav = expr_uses_nav(target);
                let tgt_vec: Vec<bool> = match raw_graph_opt {
                    Some(raw_graph) => {
                        let mut raw_nav = NavCache::new(raw_graph.states.len(), prog.regions.len());
                        (0..raw_graph.states.len())
                            .map(|s| {
                                eval_expr_on_cached(
                                    prog,
                                    &raw_graph.states[s],
                                    s,
                                    target,
                                    uses_nav,
                                    &mut raw_nav,
                                )
                            })
                            .collect()
                    }
                    None => (0..n)
                        .map(|s| {
                            eval_expr_on_cached(
                                prog,
                                &graph.states[s],
                                s,
                                target,
                                uses_nav,
                                &mut nav_cache,
                            )
                        })
                        .collect(),
                };
                let mode = if is_max {
                    MdpOptMode::Max
                } else {
                    MdpOptMode::Min
                };
                let thr_op = match op {
                    ProbBoundOp::Ge => ThresholdOp::Ge,
                    ProbBoundOp::Le => ThresholdOp::Le,
                };
                let thr = ThresholdSpec {
                    op: thr_op,
                    num: *num as i64,
                    den: *den,
                };
                let scfg = StatsConfig::default();
                let cert = build_mdp_sivi_cert(
                    format!("{}:{name}", if is_max { "prob_max" } else { "prob_min" }),
                    mdp,
                    &tgt_vec,
                    mode,
                    scfg.epsilon,
                    scfg.max_iters,
                    Some(thr),
                )?;
                let thr_rat = Rat::new(thr.num as i128, thr.den as u128)?;
                let strictly_refuted = match thr.op {
                    ThresholdOp::Ge => cert
                        .init
                        .iter()
                        .any(|&r| !thr_rat.checked_le(cert.hi[r]).unwrap_or(true)),
                    ThresholdOp::Le => cert
                        .init
                        .iter()
                        .any(|&r| !cert.lo[r].checked_le(thr_rat).unwrap_or(true)),
                };
                if strictly_refuted {
                    certs.push(Certificate::MdpSiviRefutation(MdpSiviRefutationCert {
                        label: cert.label,
                        n: cert.n,
                        init: cert.init,
                        actions: cert.actions,
                        target: cert.target,
                        mode: cert.mode,
                        lo: cert.lo,
                        hi: cert.hi,
                        policy: cert.policy,
                        rank: cert.rank,
                        threshold: thr,
                    }));
                } else {
                    // Preserves `threshold: Some(thr)` so passing bounds certify VALID and
                    // inconclusive straddling intervals fail closed as INVALID.
                    certs.push(Certificate::MdpSivi(cert));
                }
            }
            IrProperty::TransitionInvariant { name, .. } => {
                omitted_properties.push(OmittedProperty {
                    label: format!("transition_invariant:{name}"),
                    kind: "transition_invariant".into(),
                    reason: "transition invariants are not yet supported by Cert.lean".into(),
                });
            }
            IrProperty::DeadlockFree { name, unless } => {
                let unless_vec: Vec<bool> = match unless {
                    Some(expr) => {
                        let uses_nav = expr_uses_nav(expr);
                        (0..n)
                            .map(|s| {
                                eval_expr_on_cached(
                                    prog,
                                    &graph.states[s],
                                    s,
                                    expr,
                                    uses_nav,
                                    &mut nav_cache,
                                )
                            })
                            .collect()
                    }
                    None => vec![false; n],
                };
                certs.push(build_deadlock_free_or_refutation_cert(
                    format!("deadlock_free:{name}"),
                    &graph,
                    unless_vec,
                ));
            }
            IrProperty::Reachable { name, .. } => {
                omitted_properties.push(OmittedProperty {
                    label: format!("reachable:{name}"),
                    kind: "reachable".into(),
                    reason: "existential reachability certificates are not yet supported by Cert.lean".into(),
                });
            }
            IrProperty::Temporal {
                name,
                fairness,
                prop: ltl_prop,
            } => match try_build_temporal_cert(
                prog,
                &graph,
                name,
                fairness,
                ltl_prop,
                &mut nav_cache,
            ) {
                Ok(cert) => certs.push(cert),
                Err(omitted) => omitted_properties.push(omitted),
            },
            IrProperty::MeaningfulChoice { name, .. } => {
                omitted_properties.push(OmittedProperty {
                    label: format!("meaningful_choice:{name}"),
                    kind: "meaningful_choice".into(),
                    reason: "meaningful_choice audits are not yet supported by Cert.lean".into(),
                });
            }
            IrProperty::ReactionCoverage { name, .. } => {
                omitted_properties.push(OmittedProperty {
                    label: format!("reaction_coverage:{name}"),
                    kind: "reaction_coverage".into(),
                    reason: "reaction_coverage audits are not yet supported by Cert.lean".into(),
                });
            }
            IrProperty::ChoiceImpact { name, .. } => {
                omitted_properties.push(OmittedProperty {
                    label: format!("choice_impact:{name}"),
                    kind: "choice_impact".into(),
                    reason: "choice_impact audits are not yet supported by Cert.lean".into(),
                });
            }
            IrProperty::FailsafeCompletable { name, .. } => {
                omitted_properties.push(OmittedProperty {
                    label: format!("failsafe_completable:{name}"),
                    kind: "failsafe_completable".into(),
                    reason: "failsafe_completable audits are not yet supported by Cert.lean".into(),
                });
            }
            IrProperty::MissableAfter { name, .. } => {
                omitted_properties.push(OmittedProperty {
                    label: format!("missable_after:{name}"),
                    kind: "missable_after".into(),
                    reason: "missable_after audits are not yet supported by Cert.lean".into(),
                });
            }
            IrProperty::RestSafe { name, .. } => {
                omitted_properties.push(OmittedProperty {
                    label: format!("rest_safe:{name}"),
                    kind: "rest_safe".into(),
                    reason: "rest_safe CTL properties are not yet supported by Cert.lean".into(),
                });
            }
            IrProperty::DeadlineFeasible { name, .. } => {
                omitted_properties.push(OmittedProperty {
                    label: format!("deadline_feasible:{name}"),
                    kind: "deadline_feasible".into(),
                    reason: "deadline_feasible reachability properties are not yet supported by Cert.lean".into(),
                });
            }
            IrProperty::CoReachable { name, .. } => {
                omitted_properties.push(OmittedProperty {
                    label: format!("co_reachable:{name}"),
                    kind: "co_reachable".into(),
                    reason: "co_reachable CTL properties are not yet supported by Cert.lean".into(),
                });
            }
            IrProperty::MutuallyExclusive { name, .. } => {
                omitted_properties.push(OmittedProperty {
                    label: format!("mutually_exclusive:{name}"),
                    kind: "mutually_exclusive".into(),
                    reason: "mutually_exclusive CTL properties are not yet supported by Cert.lean".into(),
                });
            }
        }
    }

    Ok(CertificateBundle {
        schema_version: 1,
        source_command: "check".into(),
        states_explored: n,
        assumptions: prog.assumptions.clone(),
        omitted_properties,
        certificates: certs,
    })
}

fn try_decompose_no_softlock(
    prog: &CompiledProgram,
    graph: &StateGraph,
    inner: &IrCtlFormula,
    nav_cache: &mut NavCache,
) -> Option<(Vec<bool>, Vec<bool>)> {
    let n = graph.states.len();
    match inner {
        IrCtlFormula::EF(goal_f) => {
            let goal = eval_state_ctl_predicate(prog, graph, goal_f, nav_cache)?;
            Some((vec![false; n], goal))
        }
        IrCtlFormula::Implies(pre_f, rhs) => {
            if let IrCtlFormula::EF(goal_f) = rhs.as_ref() {
                let pre = eval_state_ctl_predicate(prog, graph, pre_f, nav_cache)?;
                let goal = eval_state_ctl_predicate(prog, graph, goal_f, nav_cache)?;
                let ended = pre.into_iter().map(|b| !b).collect();
                Some((ended, goal))
            } else {
                None
            }
        }
        IrCtlFormula::Or(a, b) => match (a.as_ref(), b.as_ref()) {
            (IrCtlFormula::EF(goal_f), ended_f) | (ended_f, IrCtlFormula::EF(goal_f)) => {
                let ended = eval_state_ctl_predicate(prog, graph, ended_f, nav_cache)?;
                let goal = eval_state_ctl_predicate(prog, graph, goal_f, nav_cache)?;
                Some((ended, goal))
            }
            _ => None,
        },
        _ => None,
    }
}

/// Emits exact rational SIVI certificates for `jaquay stats` (`policy` DTMC + `P_min` + `P_max`
/// on `--target` if provided, and on declared `prob_min`/`prob_max` properties).
pub fn emit_stats_certificates(
    prog: &CompiledProgram,
    cfg: StatsConfig,
    target: Option<(&str, &IrExpr)>,
) -> Result<CertificateBundle, String> {
    let opts = CheckOptions {
        max_states: cfg.max_states,
        use_symmetry: false,
        use_por: false,
    };
    let graph = StateGraph::explore_with_options(prog, opts);
    ensure_complete_sound_graph(&graph, "stats", cfg.max_states)?;
    let n = graph.states.len();
    let mut nav_cache = NavCache::new(n, prog.regions.len());
    let mdp = ExactMdp::from_graph(prog, &graph)?;
    let dtmc = mdp.induce_dtmc(cfg.policy)?;
    let mut certs = Vec::new();

    if let Some((lbl, expr)) = target {
        let uses_nav = expr_uses_nav(expr);
        let tgt: Vec<bool> = (0..n)
            .map(|s| {
                eval_expr_on_cached(prog, &graph.states[s], s, expr, uses_nav, &mut nav_cache)
            })
            .collect();
        certs.push(Certificate::MdpSivi(build_mdp_sivi_cert(
            format!("stats_policy:{lbl}"),
            &dtmc,
            &tgt,
            MdpOptMode::Max,
            cfg.epsilon,
            cfg.max_iters,
            None,
        )?));
        certs.push(Certificate::MdpSivi(build_mdp_sivi_cert(
            format!("stats_mdp_min:{lbl}"),
            &mdp,
            &tgt,
            MdpOptMode::Min,
            cfg.epsilon,
            cfg.max_iters,
            None,
        )?));
        certs.push(Certificate::MdpSivi(build_mdp_sivi_cert(
            format!("stats_mdp_max:{lbl}"),
            &mdp,
            &tgt,
            MdpOptMode::Max,
            cfg.epsilon,
            cfg.max_iters,
            None,
        )?));
    }

    // Also emit certificates for terminal/deadlock reachability if no explicit target was supplied.
    if target.is_none() {
        let terminal: Vec<bool> = (0..n).map(|s| graph.edges[s].is_empty()).collect();
        if terminal.iter().any(|&b| b) {
            certs.push(Certificate::MdpSivi(build_mdp_sivi_cert(
                "stats_policy:terminal".into(),
                &dtmc,
                &terminal,
                MdpOptMode::Max,
                cfg.epsilon,
                cfg.max_iters,
                None,
            )?));
            certs.push(Certificate::MdpSivi(build_mdp_sivi_cert(
                "stats_mdp_min:terminal".into(),
                &mdp,
                &terminal,
                MdpOptMode::Min,
                cfg.epsilon,
                cfg.max_iters,
                None,
            )?));
            certs.push(Certificate::MdpSivi(build_mdp_sivi_cert(
                "stats_mdp_max:terminal".into(),
                &mdp,
                &terminal,
                MdpOptMode::Max,
                cfg.epsilon,
                cfg.max_iters,
                None,
            )?));
        }
    }

    Ok(CertificateBundle {
        schema_version: 1,
        source_command: "stats".into(),
        states_explored: n,
        assumptions: prog.assumptions.clone(),
        omitted_properties: Vec::new(),
        certificates: certs,
    })
}

fn outcome_category_idx(outcome: ArmOutcome) -> usize {
    match outcome {
        ArmOutcome::Specialized(_) => 0,
        ArmOutcome::PartialWildcard(_) => 1,
        ArmOutcome::FullWildcard(_) | ArmOutcome::Default => 2,
        ArmOutcome::Uncovered => 3,
    }
}

/// Emits exact rational `ForwardAbsorptionCert` certificates for every `IrReactionTable`
/// audited by `jaquay blindspots` (categories: `[specialized, partial_wildcard, default_or_full_wildcard, uncovered]`).
pub fn emit_blindspots_certificates(
    prog: &CompiledProgram,
    cfg: BlindspotConfig,
) -> Result<CertificateBundle, String> {
    let opts = CheckOptions {
        max_states: cfg.max_states,
        use_symmetry: false,
        use_por: false,
    };
    let graph = StateGraph::explore_with_options(prog, opts);
    ensure_complete_sound_graph(&graph, "blindspots", cfg.max_states)?;
    let n = graph.states.len();
    let mdp = ExactMdp::from_graph(prog, &graph)?;
    let dtmc = mdp.induce_dtmc(cfg.policy)?;
    let mut certs = Vec::new();
    let cat_labels = vec![
        "specialized".to_string(),
        "partial_wildcard".to_string(),
        "default_or_full_wildcard".to_string(),
        "uncovered".to_string(),
    ];
    let m = cat_labels.len();
    let init_w = mdp
        .uniform_init_weight()
        .map_err(|_| "empty initial states in blindspots certificate emission".to_string())?;

    for table in &prog.reaction_tables {
        let is_ambient = table
            .node_id
            .is_some_and(|nid| prog.nodes[nid as usize].ambient);
        let mut alpha = vec![Rat::ZERO; n];
        let mut alpha_abs = vec![Rat::ZERO; m];
        let mut q_edges: Vec<Vec<RatEdge>> = vec![Vec::new(); n];
        let mut r_edges: Vec<Vec<RatEdge>> = vec![Vec::new(); n];

        if is_ambient {
            let nid = table.node_id.unwrap();
            let mut abs_cat: Vec<Option<usize>> = vec![None; n];
            for (sid, st) in graph.states.iter().enumerate() {
                if !ambient_node_matches_state(prog, nid, st) {
                    continue;
                }
                if let Some((raw, _)) = eval_table_tuple(prog, st, table) {
                    abs_cat[sid] = Some(outcome_category_idx(classify_tuple_outcome(table, &raw)));
                }
            }
            for &r in dtmc.init_states() {
                if let Some(c) = abs_cat[r] {
                    alpha_abs[c] = alpha_abs[c].checked_add(init_w)?;
                } else {
                    alpha[r] = alpha[r].checked_add(init_w)?;
                }
            }
            for s in 0..n {
                if abs_cat[s].is_some() {
                    continue;
                }
                if let Some(act) = dtmc.state_actions(s).first() {
                    let mut r_agg: BTreeMap<usize, Rat> = BTreeMap::new();
                    for e in &act.transitions {
                        if let Some(c) = abs_cat[e.target] {
                            let entry = r_agg.entry(c).or_insert(Rat::ZERO);
                            *entry = entry.checked_add(e.prob)?;
                        } else {
                            q_edges[s].push(*e);
                        }
                    }
                    r_edges[s] = r_agg
                        .into_iter()
                        .map(|(target, prob)| RatEdge { target, prob })
                        .collect();
                }
            }
        } else {
            // Edge-absorbing reaction table (dialogue node or action).
            let mut state_cat: HashMap<usize, usize> = HashMap::new();
            type ActionMatcher = Box<dyn Fn(usize, &PlayerActionKey) -> bool>;
            let match_action: ActionMatcher =
                if let Some(nid) = table.node_id {
                    let (on_enter, on_choices) = dialogue_table_trigger_points(prog, nid, table.id);
                    for (sid, st) in graph.states.iter().enumerate() {
                        let triggers = graph.edges[sid].iter().any(|(lbl, _)| match lbl {
                            TransitionLabel::EnterDialogue { node_id, .. } => {
                                on_enter && *node_id == nid
                            }
                            TransitionLabel::ChooseDialogue {
                                node_id,
                                choice_idx,
                                ..
                            } => *node_id == nid && on_choices.contains(choice_idx),
                            _ => false,
                        });
                        if triggers
                            && let Some((raw, _)) = eval_table_tuple(prog, st, table)
                        {
                            state_cat.insert(
                                sid,
                                outcome_category_idx(classify_tuple_outcome(table, &raw)),
                            );
                        }
                    }
                    Box::new(move |_sid, key| match key {
                        PlayerActionKey::EnterDialogue { node_id } => on_enter && *node_id == nid,
                        PlayerActionKey::ChooseDialogue {
                            node_id,
                            choice_idx,
                        } => *node_id == nid && on_choices.contains(choice_idx),
                        _ => false,
                    })
                } else {
                    let owning_aid = find_owning_action_id(prog, table);
                    for (sid, st) in graph.states.iter().enumerate() {
                        let triggers = graph.edges[sid].iter().any(|(lbl, _)| {
                            matches!(lbl, TransitionLabel::Action { action_id, .. } if Some(*action_id) == owning_aid)
                        });
                        if triggers
                            && let Some((raw, _)) = eval_table_tuple(prog, st, table)
                        {
                            state_cat.insert(
                                sid,
                                outcome_category_idx(classify_tuple_outcome(table, &raw)),
                            );
                        }
                    }
                    Box::new(move |_sid, key| {
                        matches!(key, PlayerActionKey::Action { action_id, .. } if Some(*action_id) == owning_aid)
                    })
                };

            for &r in mdp.init_states() {
                alpha[r] = alpha[r].checked_add(init_w)?;
            }
            for s in 0..n {
                let chosen = mdp.policy_action_weights(s, cfg.policy)?;
                let mut r_agg: BTreeMap<usize, Rat> = BTreeMap::new();
                let mut q_agg: BTreeMap<usize, Rat> = BTreeMap::new();
                for (act, w_act) in chosen {
                    if match_action(s, &act.key)
                        && let Some(&cat) = state_cat.get(&s)
                    {
                        let mut p_sum = Rat::ZERO;
                        for e in &act.transitions {
                            p_sum = p_sum.checked_add(e.prob)?;
                        }
                        let contrib = w_act.checked_mul(p_sum)?;
                        let entry = r_agg.entry(cat).or_insert(Rat::ZERO);
                        *entry = entry.checked_add(contrib)?;
                    } else {
                        for e in &act.transitions {
                            let contrib = w_act.checked_mul(e.prob)?;
                            let entry = q_agg.entry(e.target).or_insert(Rat::ZERO);
                            *entry = entry.checked_add(contrib)?;
                        }
                    }
                }
                r_edges[s] = r_agg
                    .into_iter()
                    .filter(|(_, p)| p.is_pos())
                    .map(|(target, prob)| RatEdge { target, prob })
                    .collect();
                q_edges[s] = q_agg
                    .into_iter()
                    .filter(|(_, p)| p.is_pos())
                    .map(|(target, prob)| RatEdge { target, prob })
                    .collect();
            }
        }

        // Prune `Prob0` states (states unable to reach any positive `r_edge`) so forward occupation
        // converges rapidly and cleanly — note that dropping transitions into `Prob0` preserves
        // exact sub-stochasticity (`∑ Q + ∑ R <= 1`) AND exact absorption probabilities!
        let mut rev: Vec<Vec<usize>> = vec![Vec::new(); n];
        let mut active = vec![false; n];
        let mut q = VecDeque::new();
        for s in 0..n {
            if r_edges[s].iter().any(|e| e.prob.is_pos()) {
                active[s] = true;
                q.push_back(s);
            }
            for e in &q_edges[s] {
                if e.prob.is_pos() {
                    rev[e.target].push(s);
                }
            }
        }
        while let Some(u) = q.pop_front() {
            for &p in &rev[u] {
                if !active[p] {
                    active[p] = true;
                    q.push_back(p);
                }
            }
        }
        for s in 0..n {
            if !active[s] {
                alpha[s] = Rat::ZERO;
                q_edges[s].clear();
                r_edges[s].clear();
            } else {
                q_edges[s].retain(|e| active[e.target]);
            }
        }

        certs.push(Certificate::ForwardAbsorption(
            build_forward_absorption_cert(
                format!("blindspots_table:{}", table.name),
                cat_labels.clone(),
                alpha,
                alpha_abs,
                q_edges,
                r_edges,
                cfg.epsilon,
                cfg.max_iters,
            )?,
        ));
    }

    Ok(CertificateBundle {
        schema_version: 1,
        source_command: "blindspots".into(),
        states_explored: n,
        assumptions: prog.assumptions.clone(),
        omitted_properties: Vec::new(),
        certificates: certs,
    })
}

