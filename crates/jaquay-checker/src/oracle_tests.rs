//! Differential oracle tests: the production fixed-point CTL evaluator, the Emerson-Lei /
//! Tarjan fair-SCC search (WF + SF), and the until/weak-until checker are compared against
//! independent brute-force *path / edge-subset enumeration* reference semantics on random
//! finite transition graphs.
//!
//! Conventions (shared with production): terminal states (no successors) stutter forever.

use super::*;
use crate::ctl::eval_ctl_set_with;
use crate::ltl::{UntilViolation, find_fair_cycle_or_stutter, reachable_within, until_violation};
use jaquay_ir::{IrCtlFormula, IrExpr, TransitionLabel, Value, WorldState};
use jaquay_lang::{FairnessClause, FairnessKind};
use proptest::prelude::*;
use std::collections::{HashMap, HashSet};

// ---------------------------------------------------------------------------
// Random graph fixtures
// ---------------------------------------------------------------------------

#[derive(Debug, Clone)]
struct RandGraph {
    n: usize,
    /// (from, to, action id)
    edges: Vec<(usize, usize, u16)>,
    p: Vec<bool>,
    q: Vec<bool>,
}

fn label_for(edge_idx: usize, action: u16) -> TransitionLabel {
    TransitionLabel::Action {
        action_id: action,
        branch: Some(format!("e{edge_idx}")),
        args: Vec::new(),
        picks: Vec::new(),
    }
}

fn build_graph(g: &RandGraph) -> StateGraph {
    let states: Vec<WorldState> = (0..g.n)
        .map(|i| WorldState {
            vars: jaquay_ir::StateVars::from_vec(vec![Value::Int(i as i64)]),
            visited_nodes: jaquay_ir::BitSet256::EMPTY,
            once_choices: jaquay_ir::BitSet256::EMPTY,
            dialogue: None,
            visit_counts: Vec::new(),
            check_locks: Vec::new(),
        })
        .collect();
    let mut edges = vec![Vec::new(); g.n];
    let mut preds = vec![Vec::new(); g.n];
    for (k, &(u, v, a)) in g.edges.iter().enumerate() {
        edges[u].push((label_for(k, a), v));
        preds[v].push(u);
    }
    StateGraph {
        states,
        state_ids: HashMap::new(),
        edges,
        preds,
        parent: vec![None; g.n],
        parent_perms: vec![Vec::new(); g.n],
        runtime_violations: Vec::new(),
        truncated: false,
        num_roots: 1,
    }
}

/// Graphs without terminal states (every node has a successor) and with `p[0] == true`, so
/// fairness verdicts are decided by cycles alone (no trivially-fair terminal stutter).
fn total_graph_strategy(max_n: usize, extra_edges: usize) -> impl Strategy<Value = RandGraph> {
    (2usize..=max_n).prop_flat_map(move |n| {
        (
            Just(n),
            prop::collection::vec((0..n, 0u16..2), n),
            prop::collection::vec((0..n, 0..n, 0u16..2), 0..=extra_edges),
            prop::collection::vec(any::<bool>(), n),
        )
            .prop_map(|(n, mandatory, extra, mut p)| {
                let mut edges: Vec<(usize, usize, u16)> = mandatory
                    .into_iter()
                    .enumerate()
                    .map(|(u, (v, a))| (u, v, a))
                    .collect();
                edges.extend(extra);
                p[0] = true;
                RandGraph {
                    n,
                    edges,
                    q: vec![false; n],
                    p,
                }
            })
    })
}

fn graph_strategy(max_n: usize, max_edges: usize) -> impl Strategy<Value = RandGraph> {
    (1usize..=max_n).prop_flat_map(move |n| {
        (
            Just(n),
            prop::collection::vec((0..n, 0..n, 0u16..3), 0..=max_edges),
            prop::collection::vec(any::<bool>(), n),
            prop::collection::vec(any::<bool>(), n),
        )
            .prop_map(|(n, edges, p, q)| RandGraph { n, edges, p, q })
    })
}

fn fairness_strategy() -> impl Strategy<Value = Vec<FairnessClause>> {
    prop::collection::vec((any::<bool>(), 0u16..3), 0..=3).prop_map(|v| {
        v.into_iter()
            .map(|(strong, a)| FairnessClause {
                kind: if strong {
                    FairnessKind::Strong
                } else {
                    FairnessKind::Weak
                },
                action_selector: format!("a{a}"),
            })
            .collect()
    })
}

fn test_matcher(l: &TransitionLabel, sel: &str) -> bool {
    matches!(l, TransitionLabel::Action { action_id, .. } if format!("a{action_id}") == sel)
}

// ---------------------------------------------------------------------------
// Brute-force reference semantics
// ---------------------------------------------------------------------------

/// Total successor relation: distinct successors, terminal states get a stutter self-loop.
fn total_succ(g: &RandGraph) -> Vec<Vec<usize>> {
    let mut s: Vec<Vec<usize>> = vec![Vec::new(); g.n];
    for &(u, v, _) in &g.edges {
        if !s[u].contains(&v) {
            s[u].push(v);
        }
    }
    for (i, row) in s.iter_mut().enumerate() {
        if row.is_empty() {
            row.push(i);
        }
    }
    s
}

/// Visits every path of exactly `len` edges from `s`; `f` returns `true` to stop early.
fn any_path(succ: &[Vec<usize>], s: usize, len: usize, f: &mut dyn FnMut(&[usize]) -> bool) -> bool {
    fn go(
        succ: &[Vec<usize>],
        path: &mut Vec<usize>,
        len: usize,
        f: &mut dyn FnMut(&[usize]) -> bool,
    ) -> bool {
        if path.len() == len + 1 {
            return f(path);
        }
        let last = *path.last().unwrap();
        for &t in &succ[last] {
            path.push(t);
            if go(succ, path, len, f) {
                return true;
            }
            path.pop();
        }
        false
    }
    let mut path = vec![s];
    go(succ, &mut path, len, f)
}

#[allow(clippy::enum_variant_names)]
#[derive(Debug, Clone)]
enum F {
    P,
    Q,
    Not(Box<F>),
    And(Box<F>, Box<F>),
    Or(Box<F>, Box<F>),
    Implies(Box<F>, Box<F>),
    EF(Box<F>),
    AF(Box<F>),
    EG(Box<F>),
    AG(Box<F>),
    EU(Box<F>, Box<F>),
    AU(Box<F>, Box<F>),
}

fn formula_strategy() -> impl Strategy<Value = F> {
    let leaf = prop_oneof![Just(F::P), Just(F::Q)];
    leaf.prop_recursive(3, 12, 2, |inner| {
        prop_oneof![
            inner.clone().prop_map(|a| F::Not(Box::new(a))),
            (inner.clone(), inner.clone()).prop_map(|(a, b)| F::And(Box::new(a), Box::new(b))),
            (inner.clone(), inner.clone()).prop_map(|(a, b)| F::Or(Box::new(a), Box::new(b))),
            (inner.clone(), inner.clone()).prop_map(|(a, b)| F::Implies(Box::new(a), Box::new(b))),
            inner.clone().prop_map(|a| F::EF(Box::new(a))),
            inner.clone().prop_map(|a| F::AF(Box::new(a))),
            inner.clone().prop_map(|a| F::EG(Box::new(a))),
            inner.clone().prop_map(|a| F::AG(Box::new(a))),
            (inner.clone(), inner.clone()).prop_map(|(a, b)| F::EU(Box::new(a), Box::new(b))),
            (inner.clone(), inner).prop_map(|(a, b)| F::AU(Box::new(a), Box::new(b))),
        ]
    })
}

fn to_ir(f: &F) -> IrCtlFormula {
    let b = |x: &F| Box::new(to_ir(x));
    match f {
        F::P => IrCtlFormula::Atom(IrExpr::Var(0)),
        F::Q => IrCtlFormula::Atom(IrExpr::Var(1)),
        F::Not(a) => IrCtlFormula::Not(b(a)),
        F::And(x, y) => IrCtlFormula::And(b(x), b(y)),
        F::Or(x, y) => IrCtlFormula::Or(b(x), b(y)),
        F::Implies(x, y) => IrCtlFormula::Implies(b(x), b(y)),
        F::EF(a) => IrCtlFormula::EF(b(a)),
        F::AF(a) => IrCtlFormula::AF(b(a)),
        F::EG(a) => IrCtlFormula::EG(b(a)),
        F::AG(a) => IrCtlFormula::AG(b(a)),
        F::EU(x, y) => IrCtlFormula::EU(b(x), b(y)),
        F::AU(x, y) => IrCtlFormula::AU(b(x), b(y)),
    }
}

/// `exists i <= len: psi(path[i]) && forall j < i: phi(path[j])`
fn until_witness(path: &[usize], phi: &[bool], psi: &[bool]) -> bool {
    for &s in path {
        if psi[s] {
            return true;
        }
        if !phi[s] {
            return false;
        }
    }
    false
}

/// Reference CTL semantics by explicit path enumeration over the total relation.
/// With `n` states, any infinite path is determined (for these operators) by its first
/// `n + 1` states (pigeonhole => a repeated state => a pumpable cycle).
fn oracle_ctl(g: &RandGraph, succ: &[Vec<usize>], f: &F) -> Vec<bool> {
    let n = g.n;
    let all = |pred: &dyn Fn(usize) -> bool| -> Vec<bool> { (0..n).map(pred).collect() };
    match f {
        F::P => g.p.clone(),
        F::Q => g.q.clone(),
        F::Not(a) => oracle_ctl(g, succ, a).into_iter().map(|b| !b).collect(),
        F::And(x, y) => {
            let (a, b) = (oracle_ctl(g, succ, x), oracle_ctl(g, succ, y));
            all(&|i| a[i] && b[i])
        }
        F::Or(x, y) => {
            let (a, b) = (oracle_ctl(g, succ, x), oracle_ctl(g, succ, y));
            all(&|i| a[i] || b[i])
        }
        F::Implies(x, y) => {
            let (a, b) = (oracle_ctl(g, succ, x), oracle_ctl(g, succ, y));
            all(&|i| !a[i] || b[i])
        }
        F::EF(a) => {
            let t = vec![true; n];
            let psi = oracle_ctl(g, succ, a);
            all(&|s| any_path(succ, s, n, &mut |p| until_witness(p, &t, &psi)))
        }
        F::EU(x, y) => {
            let (phi, psi) = (oracle_ctl(g, succ, x), oracle_ctl(g, succ, y));
            all(&|s| any_path(succ, s, n, &mut |p| until_witness(p, &phi, &psi)))
        }
        F::AU(x, y) => {
            let (phi, psi) = (oracle_ctl(g, succ, x), oracle_ctl(g, succ, y));
            all(&|s| !any_path(succ, s, n, &mut |p| !until_witness(p, &phi, &psi)))
        }
        F::AF(a) => {
            let t = vec![true; n];
            let psi = oracle_ctl(g, succ, a);
            all(&|s| !any_path(succ, s, n, &mut |p| !until_witness(p, &t, &psi)))
        }
        F::EG(a) => {
            let phi = oracle_ctl(g, succ, a);
            all(&|s| any_path(succ, s, n, &mut |p| p.iter().all(|&x| phi[x])))
        }
        F::AG(a) => {
            let phi = oracle_ctl(g, succ, a);
            all(&|s| !any_path(succ, s, n, &mut |p| p.iter().any(|&x| !phi[x])))
        }
    }
}

fn enabled_in(g: &RandGraph, s: usize, a: u16) -> bool {
    g.edges.iter().any(|&(u, _, b)| u == s && b == a)
}

/// Reference: does a fair infinite run exist from state 0 that stays inside `region` forever?
/// Enumerates every terminal stutter state and every strongly connected edge subset.
fn oracle_fair_run_exists(g: &RandGraph, region: &[bool], fairness: &[FairnessClause]) -> bool {
    if !region[0] {
        return false;
    }
    // Reachability from 0 inside region (simple DFS).
    let mut reach = vec![false; g.n];
    let mut stack = vec![0usize];
    reach[0] = true;
    while let Some(u) = stack.pop() {
        for &(a, b, _) in &g.edges {
            if a == u && region[b] && !reach[b] {
                reach[b] = true;
                stack.push(b);
            }
        }
    }
    let terminal = |s: usize| !g.edges.iter().any(|&(u, _, _)| u == s);
    if (0..g.n).any(|s| reach[s] && terminal(s)) {
        return true;
    }
    let inner: Vec<usize> = (0..g.edges.len())
        .filter(|&k| region[g.edges[k].0] && region[g.edges[k].1])
        .collect();
    let m = inner.len();
    for mask in 1u32..(1u32 << m) {
        let chosen: Vec<(usize, usize, u16)> = (0..m)
            .filter(|i| mask & (1 << i) != 0)
            .map(|i| g.edges[inner[i]])
            .collect();
        let mut verts: Vec<usize> = chosen.iter().flat_map(|&(u, v, _)| [u, v]).collect();
        verts.sort_unstable();
        verts.dedup();
        if !reach[verts[0]] {
            continue;
        }
        // Strong connectivity of (verts, chosen): every vertex reaches every other.
        let reaches = |from: usize| {
            let mut seen = HashSet::from([from]);
            let mut st = vec![from];
            while let Some(u) = st.pop() {
                for &(a, b, _) in &chosen {
                    if a == u && seen.insert(b) {
                        st.push(b);
                    }
                }
            }
            seen
        };
        let r0 = reaches(verts[0]);
        if !verts.iter().all(|v| r0.contains(v)) {
            continue;
        }
        if !verts.iter().all(|&v| reaches(v).contains(&verts[0])) {
            continue;
        }
        let fair = fairness.iter().all(|fc| {
            let a: u16 = fc.action_selector[1..].parse().unwrap();
            let taken = chosen.iter().any(|&(_, _, b)| b == a);
            taken
                || match fc.kind {
                    FairnessKind::Weak => verts.iter().any(|&v| !enabled_in(g, v, a)),
                    FairnessKind::Strong => verts.iter().all(|&v| !enabled_in(g, v, a)),
                }
        });
        if fair {
            return true;
        }
    }
    false
}

/// Follows labels (unique per edge) from `from`, returning visited states (incl. `from`).
fn walk(graph: &StateGraph, from: usize, labels: &[TransitionLabel]) -> Option<Vec<usize>> {
    let mut cur = from;
    let mut seen = vec![cur];
    for l in labels {
        cur = graph.edges[cur].iter().find(|(x, _)| x == l)?.1;
        seen.push(cur);
    }
    Some(seen)
}

/// Validates that a lasso returned by production is a genuine fair run inside `region`.
fn assert_genuine_fair_lasso(
    g: &RandGraph,
    graph: &StateGraph,
    region: &[bool],
    fairness: &[FairnessClause],
    entry: usize,
    cycle: &[TransitionLabel],
) -> Result<(), TestCaseError> {
    prop_assert!(region[entry], "lasso entry outside region");
    if cycle.is_empty() {
        prop_assert!(graph.edges[entry].is_empty(), "empty cycle must be a terminal stutter");
        return Ok(());
    }
    let states = walk(graph, entry, cycle).ok_or_else(|| TestCaseError::fail("cycle not a walk"))?;
    prop_assert_eq!(*states.last().unwrap(), entry, "cycle must close at entry");
    prop_assert!(states.iter().all(|&s| region[s]), "cycle leaves region");
    let taken: HashSet<u16> = cycle
        .iter()
        .map(|l| match l {
            TransitionLabel::Action { action_id, .. } => *action_id,
            _ => u16::MAX,
        })
        .collect();
    for fc in fairness {
        let a: u16 = fc.action_selector[1..].parse().unwrap();
        let ok = taken.contains(&a)
            || match fc.kind {
                FairnessKind::Weak => states.iter().any(|&v| !enabled_in(g, v, a)),
                FairnessKind::Strong => states.iter().all(|&v| !enabled_in(g, v, a)),
            };
        prop_assert!(ok, "returned cycle violates {:?}", fc);
    }
    Ok(())
}

// ---------------------------------------------------------------------------
// Properties
// ---------------------------------------------------------------------------

proptest! {
    #![proptest_config(ProptestConfig::with_cases(768))]

    /// eval_ctl_set (EF, AG, AF, EG, EU, AU + boolean structure) == path-enumeration oracle.
    #[test]
    fn ctl_fixpoints_match_path_enumeration_oracle(
        g in graph_strategy(5, 10),
        f in formula_strategy(),
    ) {
        let graph = build_graph(&g);
        let succ = total_succ(&g);
        let atom = |e: &IrExpr, sid: usize| match e {
            IrExpr::Var(0) => g.p[sid],
            IrExpr::Var(1) => g.q[sid],
            other => panic!("unexpected atom {other:?}"),
        };
        let got = eval_ctl_set_with(&graph, &to_ir(&f), &atom);
        let want = oracle_ctl(&g, &succ, &f);
        prop_assert_eq!(got, want, "formula {:?} on graph {:?}", f, g);
    }

    /// Tarjan/Emerson-Lei fair-SCC search (WF + SF) == edge-subset enumeration oracle,
    /// and every returned lasso is a genuine fair run.
    #[test]
    fn fair_cycle_search_matches_edge_subset_oracle(
        g in graph_strategy(5, 9),
        fairness in fairness_strategy(),
    ) {
        let graph = build_graph(&g);
        let region = g.p.clone();
        let want = oracle_fair_run_exists(&g, &region, &fairness);
        let allowed = if region[0] { reachable_within(&graph, &[0], &region) } else { HashSet::new() };
        let got = find_fair_cycle_or_stutter(&test_matcher, &graph, &allowed, &fairness);
        prop_assert_eq!(got.is_some(), want, "graph {:?} fairness {:?}", g, fairness);
        if let Some((entry, cycle)) = got {
            prop_assert!(allowed.contains(&entry));
            assert_genuine_fair_lasso(&g, &graph, &region, &fairness, entry, &cycle)?;
        }
    }

    /// Same differential check on terminal-free graphs with a 2-letter action alphabet, where
    /// WF and SF verdicts genuinely diverge (enabled-infinitely-often vs. continuously).
    #[test]
    fn fair_cycle_search_matches_oracle_on_terminal_free_graphs(
        g in total_graph_strategy(5, 5),
        fairness in prop::collection::vec((any::<bool>(), 0u16..2), 1..=2).prop_map(|v| {
            v.into_iter().map(|(strong, a)| FairnessClause {
                kind: if strong { FairnessKind::Strong } else { FairnessKind::Weak },
                action_selector: format!("a{a}"),
            }).collect::<Vec<_>>()
        }),
    ) {
        let graph = build_graph(&g);
        let region = g.p.clone();
        let want = oracle_fair_run_exists(&g, &region, &fairness);
        let allowed = reachable_within(&graph, &[0], &region);
        let got = find_fair_cycle_or_stutter(&test_matcher, &graph, &allowed, &fairness);
        prop_assert_eq!(got.is_some(), want, "graph {:?} fairness {:?}", g, fairness);
        if let Some((entry, cycle)) = got {
            assert_genuine_fair_lasso(&g, &graph, &region, &fairness, entry, &cycle)?;
        }
    }

    /// Strong fairness is strictly more restrictive: any SF-fair run is WF-fair.
    #[test]
    fn strong_fair_run_implies_weak_fair_run(
        g in graph_strategy(5, 9),
        actions in prop::collection::vec(0u16..3, 1..=3),
    ) {
        let graph = build_graph(&g);
        let region = vec![true; g.n];
        let allowed = reachable_within(&graph, &[0], &region);
        let mk = |kind: FairnessKind| -> Vec<FairnessClause> {
            actions.iter().map(|a| FairnessClause { kind: kind.clone(), action_selector: format!("a{a}") }).collect()
        };
        let sf = find_fair_cycle_or_stutter(&test_matcher, &graph, &allowed, &mk(FairnessKind::Strong));
        let wf = find_fair_cycle_or_stutter(&test_matcher, &graph, &allowed, &mk(FairnessKind::Weak));
        prop_assert!(sf.is_none() || wf.is_some(), "SF-fair run exists but no WF-fair run: {:?}", g);
    }

    /// `P until Q` / `P weak_until Q` from state 0 == reference semantics, with genuine witnesses.
    #[test]
    fn until_and_weak_until_match_oracle(
        g in graph_strategy(5, 9),
        fairness in fairness_strategy(),
        strong in any::<bool>(),
    ) {
        let graph = build_graph(&g);
        let got = until_violation(&graph, strong, &g.p, &g.q, &test_matcher, &fairness);
        let region: Vec<bool> = (0..g.n).map(|i| g.p[i] && !g.q[i]).collect();
        // Reference prefix violation: a path inside P∧¬Q reaching ¬P∧¬Q.
        let succ_real: Vec<Vec<usize>> = (0..g.n)
            .map(|u| g.edges.iter().filter(|e| e.0 == u).map(|e| e.1).collect())
            .collect();
        let prefix_bad = !g.q[0] && {
            let mut seen = vec![false; g.n];
            let mut st = vec![0usize];
            seen[0] = true;
            let mut bad = !region[0];
            while let Some(u) = st.pop() {
                if bad || !region[u] { continue; }
                for &v in &succ_real[u] {
                    if !region[v] && !g.q[v] { bad = true; }
                    if region[v] && !seen[v] { seen[v] = true; st.push(v); }
                }
            }
            bad
        };
        let live_bad = strong && !g.q[0] && oracle_fair_run_exists(&g, &region, &fairness);
        prop_assert_eq!(got.is_some(), prefix_bad || live_bad, "strong={} graph {:?} fairness {:?}", strong, g, fairness);
        match got {
            Some(UntilViolation::Prefix(labels)) => {
                prop_assert!(prefix_bad);
                let states = walk(&graph, 0, &labels).ok_or_else(|| TestCaseError::fail("prefix not a walk"))?;
                let (last, before) = states.split_last().unwrap();
                prop_assert!(before.iter().all(|&s| region[s]));
                prop_assert!(!g.p[*last] && !g.q[*last]);
            }
            Some(UntilViolation::Lasso(stem, entry, cycle)) => {
                prop_assert!(strong && !prefix_bad);
                let states = walk(&graph, 0, &stem).ok_or_else(|| TestCaseError::fail("stem not a walk"))?;
                prop_assert_eq!(*states.last().unwrap(), entry);
                prop_assert!(states.iter().all(|&s| region[s]));
                assert_genuine_fair_lasso(&g, &graph, &region, &fairness, entry, &cycle)?;
            }
            None => {}
        }
    }
}

/// Adversarial hand-built probe: the classic WF/SF discriminator as a raw graph.
#[test]
fn wf_vs_sf_discriminator_raw_graph() {
    // 0 --a0--> 1 --a0--> 0 (toggle);  1 --a1--> 2 (finish, enabled only in 1); 2 terminal.
    let g = RandGraph {
        n: 3,
        edges: vec![(0, 1, 0), (1, 0, 0), (1, 2, 1)],
        p: vec![true, true, false],
        q: vec![false, false, true],
    };
    let graph = build_graph(&g);
    let region = vec![true, true, false];
    let allowed = reachable_within(&graph, &[0], &region);
    let wf = vec![FairnessClause {
        kind: FairnessKind::Weak,
        action_selector: "a1".into(),
    }];
    let sf = vec![FairnessClause {
        kind: FairnessKind::Strong,
        action_selector: "a1".into(),
    }];
    assert!(find_fair_cycle_or_stutter(&test_matcher, &graph, &allowed, &[]).is_some());
    assert!(find_fair_cycle_or_stutter(&test_matcher, &graph, &allowed, &wf).is_some());
    assert!(find_fair_cycle_or_stutter(&test_matcher, &graph, &allowed, &sf).is_none());
    assert!(oracle_fair_run_exists(&g, &region, &wf));
    assert!(!oracle_fair_run_exists(&g, &region, &sf));
}
