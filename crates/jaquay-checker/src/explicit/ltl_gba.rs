//! Pure-Rust zero-dependency Gerth–Peled–Vardi–Wolper (GPVW) Generalized Büchi Automaton (GBA)
//! model checker for arbitrary nested LTL formulas with Weak & Strong Fairness (`WF`/`SF`).
//!
//! Also provides an independent fixed-point lasso evaluator `eval_ltl_on_lasso` (zero shared logic
//! with GPVW) used as a non-circular counterexample oracle (Hard-Core Invariant I-Q4).

use crate::StateGraph;
use jaquay_ir::{CompiledProgram, IrExpr, IrLtlFormula, TransitionLabel, WorldState};
use jaquay_lang::{FairnessClause, FairnessKind};
use std::collections::{BTreeSet, HashMap, VecDeque};

/// Fail-closed cap on GPVW tableau states before reporting `BoundedUnknown`.
const MAX_GBA_NODES: usize = 1024;
/// Fail-closed cap on reachable product `(StateGraph × GBA)` states.
const MAX_PRODUCT_STATES: usize = 250_000;

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
enum NnfNode {
    True,
    False,
    PosAtom(usize),
    NegAtom(usize),
    And(usize, usize),
    Or(usize, usize),
    Next(usize),
    Until(usize, usize),
    Release(usize, usize),
}

struct NnfArena {
    atoms: Vec<IrExpr>,
    nodes: Vec<NnfNode>,
    intern: HashMap<NnfNode, usize>,
}

impl NnfArena {
    fn new() -> Self {
        Self {
            atoms: Vec::new(),
            nodes: Vec::new(),
            intern: HashMap::new(),
        }
    }

    fn intern(&mut self, node: NnfNode) -> usize {
        if let Some(&id) = self.intern.get(&node) {
            return id;
        }
        let id = self.nodes.len();
        self.nodes.push(node.clone());
        self.intern.insert(node, id);
        id
    }

    fn atom_id(&mut self, expr: &IrExpr) -> usize {
        if let Some(pos) = self.atoms.iter().position(|e| e == expr) {
            return pos;
        }
        let id = self.atoms.len();
        self.atoms.push(expr.clone());
        id
    }

    fn lower(&mut self, f: &IrLtlFormula, neg: bool) -> usize {
        match f {
            IrLtlFormula::Atom(e) => {
                let a = self.atom_id(e);
                if neg {
                    self.intern(NnfNode::NegAtom(a))
                } else {
                    self.intern(NnfNode::PosAtom(a))
                }
            }
            IrLtlFormula::Not(a) => self.lower(a, !neg),
            IrLtlFormula::And(a, b) => {
                let la = self.lower(a, neg);
                let lb = self.lower(b, neg);
                if neg {
                    self.mk_or(la, lb)
                } else {
                    self.mk_and(la, lb)
                }
            }
            IrLtlFormula::Or(a, b) => {
                let la = self.lower(a, neg);
                let lb = self.lower(b, neg);
                if neg {
                    self.mk_and(la, lb)
                } else {
                    self.mk_or(la, lb)
                }
            }
            IrLtlFormula::Implies(a, b) => {
                if !neg {
                    let na = self.lower(a, true);
                    let pb = self.lower(b, false);
                    self.mk_or(na, pb)
                } else {
                    let pa = self.lower(a, false);
                    let nb = self.lower(b, true);
                    self.mk_and(pa, nb)
                }
            }
            IrLtlFormula::Iff(a, b) => {
                let pa = self.lower(a, false);
                let na = self.lower(a, true);
                let pb = self.lower(b, false);
                let nb = self.lower(b, true);
                if !neg {
                    let both_t = self.mk_and(pa, pb);
                    let both_f = self.mk_and(na, nb);
                    self.mk_or(both_t, both_f)
                } else {
                    let tf = self.mk_and(pa, nb);
                    let ft = self.mk_and(na, pb);
                    self.mk_or(tf, ft)
                }
            }
            IrLtlFormula::Next(a) => {
                let la = self.lower(a, neg);
                self.intern(NnfNode::Next(la))
            }
            IrLtlFormula::Always(a) => {
                let la = self.lower(a, neg);
                if !neg {
                    let f_id = self.intern(NnfNode::False);
                    self.intern(NnfNode::Release(f_id, la))
                } else {
                    let t_id = self.intern(NnfNode::True);
                    self.intern(NnfNode::Until(t_id, la))
                }
            }
            IrLtlFormula::Eventually(a) => {
                let la = self.lower(a, neg);
                if !neg {
                    let t_id = self.intern(NnfNode::True);
                    self.intern(NnfNode::Until(t_id, la))
                } else {
                    let f_id = self.intern(NnfNode::False);
                    self.intern(NnfNode::Release(f_id, la))
                }
            }
            IrLtlFormula::Until(a, b) => {
                let la = self.lower(a, neg);
                let lb = self.lower(b, neg);
                if !neg {
                    self.intern(NnfNode::Until(la, lb))
                } else {
                    self.intern(NnfNode::Release(la, lb))
                }
            }
            IrLtlFormula::Release(a, b) => {
                let la = self.lower(a, neg);
                let lb = self.lower(b, neg);
                if !neg {
                    self.intern(NnfNode::Release(la, lb))
                } else {
                    self.intern(NnfNode::Until(la, lb))
                }
            }
            IrLtlFormula::WeakUntil(a, b) => {
                // a W b === b R (a | b);  !(a W b) === !b U (!a & !b)
                let la = self.lower(a, neg);
                let lb = self.lower(b, neg);
                if !neg {
                    let a_or_b = self.mk_or(la, lb);
                    self.intern(NnfNode::Release(lb, a_or_b))
                } else {
                    let na_and_nb = self.mk_and(la, lb);
                    self.intern(NnfNode::Until(lb, na_and_nb))
                }
            }
            IrLtlFormula::LeadsTo(a, b) => {
                // a ~> b === G (!a | F b);  !(a ~> b) === F (a & G !b)
                if !neg {
                    let na = self.lower(a, true);
                    let pb = self.lower(b, false);
                    let t_id = self.intern(NnfNode::True);
                    let fb = self.intern(NnfNode::Until(t_id, pb));
                    let body = self.mk_or(na, fb);
                    let f_id = self.intern(NnfNode::False);
                    self.intern(NnfNode::Release(f_id, body))
                } else {
                    let pa = self.lower(a, false);
                    let nb = self.lower(b, true);
                    let f_id = self.intern(NnfNode::False);
                    let g_nb = self.intern(NnfNode::Release(f_id, nb));
                    let body = self.mk_and(pa, g_nb);
                    let t_id = self.intern(NnfNode::True);
                    self.intern(NnfNode::Until(t_id, body))
                }
            }
        }
    }

    fn mk_and(&mut self, a: usize, b: usize) -> usize {
        if a == b {
            return a;
        }
        match (&self.nodes[a], &self.nodes[b]) {
            (NnfNode::False, _) | (_, NnfNode::False) => self.intern(NnfNode::False),
            (NnfNode::True, _) => b,
            (_, NnfNode::True) => a,
            _ => {
                let (x, y) = if a < b { (a, b) } else { (b, a) };
                self.intern(NnfNode::And(x, y))
            }
        }
    }

    fn mk_or(&mut self, a: usize, b: usize) -> usize {
        if a == b {
            return a;
        }
        match (&self.nodes[a], &self.nodes[b]) {
            (NnfNode::True, _) | (_, NnfNode::True) => self.intern(NnfNode::True),
            (NnfNode::False, _) => b,
            (_, NnfNode::False) => a,
            _ => {
                let (x, y) = if a < b { (a, b) } else { (b, a) };
                self.intern(NnfNode::Or(x, y))
            }
        }
    }
}

struct GbaState {
    incoming: BTreeSet<usize>,
    old: BTreeSet<usize>,
}

struct Gba {
    is_init: Vec<bool>,
    succ: Vec<Vec<usize>>,
    pos_atoms: Vec<Vec<usize>>,
    neg_atoms: Vec<Vec<usize>>,
    /// Each acceptance set `acc_sets[k][q]` is true iff GBA state `q` satisfies acceptance condition `k`.
    acc_sets: Vec<Vec<bool>>,
}

const INIT_SENTINEL: usize = usize::MAX;

fn build_gba(arena: &NnfArena, root: usize) -> Result<Gba, String> {
    let mut states: Vec<GbaState> = Vec::new();
    let mut by_key: HashMap<(BTreeSet<usize>, BTreeSet<usize>), usize> = HashMap::new();

    // Iterative worklist for GPVW tableau expansion (avoids stack overflow on deep formulas).
    let mut init_curr = BTreeSet::new();
    init_curr.insert(root);
    let mut init_inc = BTreeSet::new();
    init_inc.insert(INIT_SENTINEL);

    type TableauFrame = (
        BTreeSet<usize>,
        BTreeSet<usize>,
        BTreeSet<usize>,
        BTreeSet<usize>,
    );
    let mut stack: Vec<TableauFrame> =
        vec![(init_curr, BTreeSet::new(), BTreeSet::new(), init_inc)];

    'outer: while let Some((mut curr, mut old, mut next, incoming)) = stack.pop() {
        while let Some(f) = curr.pop_first() {
            if old.contains(&f) {
                continue;
            }
            match arena.nodes[f] {
                NnfNode::False => {
                    continue 'outer;
                }
                NnfNode::True => {
                    old.insert(f);
                }
                NnfNode::PosAtom(a) => {
                    if let Some(&neg_id) = arena.intern.get(&NnfNode::NegAtom(a))
                        && old.contains(&neg_id)
                    {
                        continue 'outer;
                    }
                    old.insert(f);
                }
                NnfNode::NegAtom(a) => {
                    if let Some(&pos_id) = arena.intern.get(&NnfNode::PosAtom(a))
                        && old.contains(&pos_id)
                    {
                        continue 'outer;
                    }
                    old.insert(f);
                }
                NnfNode::And(a, b) => {
                    old.insert(f);
                    if !old.contains(&a) {
                        curr.insert(a);
                    }
                    if !old.contains(&b) {
                        curr.insert(b);
                    }
                }
                NnfNode::Next(a) => {
                    old.insert(f);
                    next.insert(a);
                }
                NnfNode::Or(a, b) => {
                    old.insert(f);
                    let mut c1 = curr.clone();
                    if !old.contains(&a) {
                        c1.insert(a);
                    }
                    let mut c2 = curr;
                    if !old.contains(&b) {
                        c2.insert(b);
                    }
                    stack.push((c2, old.clone(), next.clone(), incoming.clone()));
                    stack.push((c1, old, next, incoming));
                    continue 'outer;
                }
                NnfNode::Until(a, b) => {
                    old.insert(f);
                    // Branch 1: fulfill `b` now
                    let mut c1 = curr.clone();
                    if !old.contains(&b) {
                        c1.insert(b);
                    }
                    // Branch 2: keep `a` now and defer `a U b` to `next`
                    let mut c2 = curr;
                    if !old.contains(&a) {
                        c2.insert(a);
                    }
                    let mut n2 = next.clone();
                    n2.insert(f);
                    stack.push((c2, old.clone(), n2, incoming.clone()));
                    stack.push((c1, old, next, incoming));
                    continue 'outer;
                }
                NnfNode::Release(a, b) => {
                    old.insert(f);
                    // Branch 1: release now (`a` and `b`)
                    let mut c1 = curr.clone();
                    if !old.contains(&a) {
                        c1.insert(a);
                    }
                    if !old.contains(&b) {
                        c1.insert(b);
                    }
                    // Branch 2: keep `b` now and defer `a R b` to `next`
                    let mut c2 = curr;
                    if !old.contains(&b) {
                        c2.insert(b);
                    }
                    let mut n2 = next.clone();
                    n2.insert(f);
                    stack.push((c2, old.clone(), n2, incoming.clone()));
                    stack.push((c1, old, next, incoming));
                    continue 'outer;
                }
            }
        }

        let key = (old.clone(), next.clone());
        if let Some(&existing) = by_key.get(&key) {
            states[existing].incoming.extend(incoming);
        } else {
            if states.len() >= MAX_GBA_NODES {
                return Err(format!(
                    "LTL automaton exceeded GBA node limit ({MAX_GBA_NODES})"
                ));
            }
            let new_id = states.len();
            let succ_curr = next.clone();
            states.push(GbaState {
                incoming,
                old,
            });
            by_key.insert(key, new_id);
            let mut next_inc = BTreeSet::new();
            next_inc.insert(new_id);
            stack.push((succ_curr, BTreeSet::new(), BTreeSet::new(), next_inc));
        }
    }

    let n = states.len();
    let mut is_init = vec![false; n];
    let mut succ = vec![Vec::new(); n];
    let mut pos_atoms = vec![Vec::new(); n];
    let mut neg_atoms = vec![Vec::new(); n];

    for (qid, st) in states.iter().enumerate() {
        for &inc in &st.incoming {
            if inc == INIT_SENTINEL {
                is_init[qid] = true;
            } else {
                succ[inc].push(qid);
            }
        }
        for &fid in &st.old {
            match arena.nodes[fid] {
                NnfNode::PosAtom(a) => pos_atoms[qid].push(a),
                NnfNode::NegAtom(a) => neg_atoms[qid].push(a),
                _ => {}
            }
        }
    }
    for s in &mut succ {
        s.sort_unstable();
        s.dedup();
    }

    // One Generalized Büchi acceptance set per `Until(a, b)` subformula in the NNF arena.
    let mut acc_sets = Vec::new();
    for (uid, node) in arena.nodes.iter().enumerate() {
        if let NnfNode::Until(_, b_id) = *node {
            let mut acc = vec![false; n];
            for (qid, st) in states.iter().enumerate() {
                if !st.old.contains(&uid) || st.old.contains(&b_id) {
                    acc[qid] = true;
                }
            }
            acc_sets.push(acc);
        }
    }

    Ok(Gba {
        is_init,
        succ,
        pos_atoms,
        neg_atoms,
        acc_sets,
    })
}

/// Outcome of GPVW-GBA LTL model checking.
pub enum GbaCheckResult {
    /// No fair accepting counterexample lasso exists -> formula holds on all fair runs!
    Pass,
    /// Found a fair accepting counterexample lasso: `(root_sid, entry_sid, stem_labels, cycle_labels)`.
    Counterexample {
        root_sid: usize,
        entry_sid: usize,
        stem_labels: Vec<TransitionLabel>,
        cycle_labels: Vec<TransitionLabel>,
    },
    /// Automaton or synchronous product exceeded fail-closed cap -> report `BoundedUnknown`.
    Bounded(String),
}

/// Checks an arbitrary nested `IrLtlFormula` over `graph` under `fairness` using the GPVW-GBA
/// synchronous product + iterative Tarjan/Emerson-Lei Fair-SCC pruning.
pub fn check_ltl_formula_gba(
    prog: &CompiledProgram,
    graph: &StateGraph,
    formula: &IrLtlFormula,
    fairness: &[FairnessClause],
    mut eval_atom: impl FnMut(&IrExpr) -> Vec<bool>,
) -> GbaCheckResult {
    let mut arena = NnfArena::new();
    let neg_root = arena.lower(formula, true);
    let gba = match build_gba(&arena, neg_root) {
        Ok(g) => g,
        Err(reason) => return GbaCheckResult::Bounded(reason),
    };
    if gba.is_init.iter().all(|&b| !b) {
        return GbaCheckResult::Pass;
    }

    let atom_vals: Vec<Vec<bool>> = arena.atoms.iter().map(&mut eval_atom).collect();
    let matches_gba = |sid: usize, qid: usize| -> bool {
        gba.pos_atoms[qid].iter().all(|&a| atom_vals[a][sid])
            && gba.neg_atoms[qid].iter().all(|&a| !atom_vals[a][sid])
    };

    // Precompute fairness action matching on `graph`
    let num_f = fairness.len();
    let mut fair_enabled: Vec<Vec<bool>> = vec![vec![false; graph.states.len()]; num_f];
    let mut fair_edge_matches: Vec<Vec<Vec<bool>>> = (0..num_f)
        .map(|_| {
            graph
                .edges
                .iter()
                .map(|outs| vec![false; outs.len()])
                .collect()
        })
        .collect();
    for (fi, fc) in fairness.iter().enumerate() {
        for (sid, outs) in graph.edges.iter().enumerate() {
            for (ei, (lbl, _)) in outs.iter().enumerate() {
                if label_matches_selector(prog, lbl, &fc.action_selector) {
                    fair_enabled[fi][sid] = true;
                    fair_edge_matches[fi][sid][ei] = true;
                }
            }
        }
    }

    // Build reachable synchronous product `(sid, qid)` via BFS for shortest stem extraction.
    let mut prod_nodes: Vec<(usize, usize)> = Vec::new();
    let mut prod_id: HashMap<(usize, usize), usize> = HashMap::new();
    let mut prod_edges: Vec<Vec<(Option<usize>, usize)>> = Vec::new(); // (edge_idx_in_graph_or_None_stutter, next_pid)
    let mut prod_parent: Vec<Option<(usize, Option<usize>)>> = Vec::new();
    let mut q: VecDeque<usize> = VecDeque::new();

    for r in 0..graph.num_roots {
        for qid in 0..gba.is_init.len() {
            if gba.is_init[qid] && matches_gba(r, qid) {
                let pid = prod_nodes.len();
                prod_nodes.push((r, qid));
                prod_id.insert((r, qid), pid);
                prod_edges.push(Vec::new());
                prod_parent.push(None);
                q.push_back(pid);
            }
        }
    }

    while let Some(pid) = q.pop_front() {
        let (sid, qid) = prod_nodes[pid];
        let kripke_steps: Vec<(Option<usize>, usize)> = if graph.edges[sid].is_empty() {
            vec![(None, sid)] // terminal state stutters on itself
        } else {
            graph.edges[sid]
                .iter()
                .enumerate()
                .map(|(ei, &(_, next_s))| (Some(ei), next_s))
                .collect()
        };

        for &(edge_opt, next_s) in &kripke_steps {
            for &next_q in &gba.succ[qid] {
                if !matches_gba(next_s, next_q) {
                    continue;
                }
                let next_pid = match prod_id.get(&(next_s, next_q)) {
                    Some(&id) => id,
                    None => {
                        if prod_nodes.len() >= MAX_PRODUCT_STATES {
                            return GbaCheckResult::Bounded(format!(
                                "LTL product graph exceeded {MAX_PRODUCT_STATES} states"
                            ));
                        }
                        let id = prod_nodes.len();
                        prod_nodes.push((next_s, next_q));
                        prod_id.insert((next_s, next_q), id);
                        prod_edges.push(Vec::new());
                        prod_parent.push(Some((pid, edge_opt)));
                        q.push_back(id);
                        id
                    }
                };
                prod_edges[pid].push((edge_opt, next_pid));
            }
        }
    }

    let n_prod = prod_nodes.len();
    if n_prod == 0 {
        return GbaCheckResult::Pass;
    }

    // Iterative Emerson-Lei + Tarjan Fair Accepting SCC search.
    let mut alive = vec![true; n_prod];
    loop {
        let sccs = tarjan_sccs(&prod_edges, &alive);
        let mut pruned_any = false;

        for comp in sccs {
            let mut in_comp = vec![false; n_prod];
            for &p in &comp {
                in_comp[p] = true;
            }
            let has_internal_edge = comp
                .iter()
                .any(|&u| prod_edges[u].iter().any(|&(_, v)| in_comp[v]));
            if !has_internal_edge {
                continue;
            }

            // 1. Check GBA generalized Büchi acceptance sets
            let gba_ok = gba
                .acc_sets
                .iter()
                .all(|acc| comp.iter().any(|&p| acc[prod_nodes[p].1]));
            if !gba_ok {
                continue;
            }

            // 2. Check Weak Fairness (`WF`)
            let mut wf_ok = true;
            let mut active_fair_clauses: Vec<usize> = Vec::new();
            let mut extra_visit_nodes: Vec<usize> = Vec::new();
            for (fi, fc) in fairness.iter().enumerate() {
                if fc.kind != FairnessKind::Weak {
                    continue;
                }
                let enabled_everywhere = comp.iter().all(|&p| fair_enabled[fi][prod_nodes[p].0]);
                if enabled_everywhere {
                    let has_edge = comp.iter().any(|&u| {
                        let us = prod_nodes[u].0;
                        prod_edges[u].iter().any(|&(e_opt, v)| {
                            in_comp[v] && e_opt.is_some_and(|ei| fair_edge_matches[fi][us][ei])
                        })
                    });
                    if !has_edge {
                        wf_ok = false;
                        break;
                    }
                    active_fair_clauses.push(fi);
                } else if let Some(&dis_p) =
                    comp.iter().find(|&&p| !fair_enabled[fi][prod_nodes[p].0])
                {
                    extra_visit_nodes.push(dis_p);
                }
            }
            if !wf_ok {
                continue;
            }

            // 3. Check Strong Fairness (`SF`) — prune offending enabled states if missing edge
            let mut sf_pruned_this = false;
            for (fi, fc) in fairness.iter().enumerate() {
                if fc.kind != FairnessKind::Strong {
                    continue;
                }
                let enabled_somewhere = comp.iter().any(|&p| fair_enabled[fi][prod_nodes[p].0]);
                if enabled_somewhere {
                    let has_edge = comp.iter().any(|&u| {
                        let us = prod_nodes[u].0;
                        prod_edges[u].iter().any(|&(e_opt, v)| {
                            in_comp[v] && e_opt.is_some_and(|ei| fair_edge_matches[fi][us][ei])
                        })
                    });
                    if !has_edge {
                        for &p in &comp {
                            if fair_enabled[fi][prod_nodes[p].0] {
                                alive[p] = false;
                            }
                        }
                        sf_pruned_this = true;
                        pruned_any = true;
                        break;
                    }
                    active_fair_clauses.push(fi);
                }
            }
            if sf_pruned_this {
                continue;
            }

            // Found a valid fair accepting SCC! Extract shortest stem + witnessing fair accepting cycle.
            let anchor = comp[0];
            let (root_pid, stem_labels) = extract_product_stem(graph, &prod_nodes, &prod_parent, anchor);
            let cycle_labels = extract_product_cycle(
                graph,
                &prod_nodes,
                &prod_edges,
                &comp,
                &in_comp,
                anchor,
                &gba.acc_sets,
                &extra_visit_nodes,
                &active_fair_clauses,
                &fair_edge_matches,
            );
            return GbaCheckResult::Counterexample {
                root_sid: prod_nodes[root_pid].0,
                entry_sid: prod_nodes[anchor].0,
                stem_labels,
                cycle_labels,
            };
        }

        if !pruned_any {
            return GbaCheckResult::Pass;
        }
    }
}

fn label_matches_selector(prog: &CompiledProgram, lbl: &TransitionLabel, sel: &str) -> bool {
    if prog.format_label_core(lbl) == sel {
        return true;
    }
    if let TransitionLabel::Action {
        action_id, branch, ..
    } = lbl
    {
        let act = &prog.actions[*action_id as usize];
        if act.name == sel {
            return true;
        }
        if let Some(b) = branch
            && format!("{}::{b}", act.name) == sel
        {
            return true;
        }
    }
    false
}

fn tarjan_sccs(edges: &[Vec<(Option<usize>, usize)>], alive: &[bool]) -> Vec<Vec<usize>> {
    let n = edges.len();
    let mut index = vec![usize::MAX; n];
    let mut low = vec![0usize; n];
    let mut on_stack = vec![false; n];
    let mut stack = Vec::new();
    let mut next_idx = 0usize;
    let mut out = Vec::new();

    for root in 0..n {
        if !alive[root] || index[root] != usize::MAX {
            continue;
        }
        let mut call: Vec<(usize, usize)> = vec![(root, 0)];
        index[root] = next_idx;
        low[root] = next_idx;
        next_idx += 1;
        stack.push(root);
        on_stack[root] = true;

        while let Some(&mut (v, ref mut ei)) = call.last_mut() {
            if *ei < edges[v].len() {
                let w = edges[v][*ei].1;
                *ei += 1;
                if !alive[w] {
                    continue;
                }
                if index[w] == usize::MAX {
                    index[w] = next_idx;
                    low[w] = next_idx;
                    next_idx += 1;
                    stack.push(w);
                    on_stack[w] = true;
                    call.push((w, 0));
                } else if on_stack[w] {
                    low[v] = low[v].min(index[w]);
                }
            } else {
                call.pop();
                if let Some(&(parent, _)) = call.last() {
                    low[parent] = low[parent].min(low[v]);
                }
                if low[v] == index[v] {
                    let mut comp = Vec::new();
                    while let Some(w) = stack.pop() {
                        on_stack[w] = false;
                        comp.push(w);
                        if w == v {
                            break;
                        }
                    }
                    out.push(comp);
                }
            }
        }
    }
    out
}

fn extract_product_stem(
    graph: &StateGraph,
    prod_nodes: &[(usize, usize)],
    prod_parent: &[Option<(usize, Option<usize>)>],
    target: usize,
) -> (usize, Vec<TransitionLabel>) {
    let mut rev = Vec::new();
    let mut cur = target;
    while let Some((p, edge_opt)) = prod_parent[cur] {
        if let Some(ei) = edge_opt {
            let ps = prod_nodes[p].0;
            rev.push(graph.edges[ps][ei].0.clone());
        }
        cur = p;
    }
    rev.reverse();
    (cur, rev)
}

#[allow(clippy::too_many_arguments)]
fn extract_product_cycle(
    graph: &StateGraph,
    prod_nodes: &[(usize, usize)],
    prod_edges: &[Vec<(Option<usize>, usize)>],
    comp: &[usize],
    in_comp: &[bool],
    anchor: usize,
    acc_sets: &[Vec<bool>],
    extra_visit_nodes: &[usize],
    active_fair_clauses: &[usize],
    fair_edge_matches: &[Vec<Vec<bool>>],
) -> Vec<TransitionLabel> {
    let mut cur = anchor;
    let mut labels = Vec::new();
    let mut step_count = 0usize;

    let bfs_in_comp = |start: usize, goal: usize, require_nonempty: bool| -> Vec<(usize, Option<usize>)> {
        let mut parent: HashMap<usize, (usize, Option<usize>)> = HashMap::new();
        let mut q = VecDeque::new();
        if !require_nonempty && start == goal {
            return Vec::new();
        }
        q.push_back(start);
        while let Some(u) = q.pop_front() {
            for &(e_opt, v) in &prod_edges[u] {
                if !in_comp[v] {
                    continue;
                }
                if v == goal {
                    let mut path = vec![(u, e_opt)];
                    let mut back = u;
                    while back != start {
                        if let Some(&(pu, pe)) = parent.get(&back) {
                            path.push((pu, pe));
                            back = pu;
                        } else {
                            break;
                        }
                    }
                    path.reverse();
                    return path;
                }
                if v != start && !parent.contains_key(&v) {
                    parent.insert(v, (u, e_opt));
                    q.push_back(v);
                }
            }
        }
        Vec::new()
    };

    let push_path = |path: &[(usize, Option<usize>)],
                     labels: &mut Vec<TransitionLabel>,
                     step_count: &mut usize| {
        for &(u, e_opt) in path {
            *step_count += 1;
            if let Some(ei) = e_opt {
                labels.push(graph.edges[prod_nodes[u].0][ei].0.clone());
            }
        }
    };

    // 1. Visit at least one node in every GBA acceptance set
    for acc in acc_sets {
        if let Some(&target) = comp.iter().find(|&&p| acc[prod_nodes[p].1]) {
            let p = bfs_in_comp(cur, target, false);
            push_path(&p, &mut labels, &mut step_count);
            cur = target;
        }
    }

    // 1b. Visit any weak-fairness disabled witness nodes
    for &target in extra_visit_nodes {
        let p = bfs_in_comp(cur, target, false);
        push_path(&p, &mut labels, &mut step_count);
        cur = target;
    }

    // 2. Traverse at least one matching edge for every active WF/SF fairness clause
    for &fi in active_fair_clauses {
        'find_edge: for &u in comp {
            let us = prod_nodes[u].0;
            for &(e_opt, v) in &prod_edges[u] {
                if in_comp[v] && e_opt.is_some_and(|ei| fair_edge_matches[fi][us][ei]) {
                    let p = bfs_in_comp(cur, u, false);
                    push_path(&p, &mut labels, &mut step_count);
                    step_count += 1;
                    labels.push(graph.edges[us][e_opt.unwrap()].0.clone());
                    cur = v;
                    break 'find_edge;
                }
            }
        }
    }

    // 3. Return to anchor (ensuring a non-empty cycle of >= 1 step)
    let back = bfs_in_comp(cur, anchor, step_count == 0);
    push_path(&back, &mut labels, &mut step_count);
    labels
}

/// Independent brute-force fixed-point LTL evaluator over a concrete periodic lasso `(stem, cycle)`.
///
/// Shares ZERO code with GPVW-GBA; serves as a non-circular counterexample oracle (Hard-Core I-Q4).
/// `stem` is the list of concrete states `[s_0, ..., s_{L-1}]` leading into `cycle`, and `cycle`
/// is the repeating non-empty loop `[c_0, ..., c_{K-1}]` (for a terminal stutter state, pass
/// `cycle = &[last_stem_state]`).
pub fn eval_ltl_on_lasso(
    prog: &CompiledProgram,
    stem: &[WorldState],
    cycle: &[WorldState],
    formula: &IrLtlFormula,
) -> bool {
    assert!(!cycle.is_empty(), "lasso cycle must be non-empty");
    let stem_len = stem.len();
    let total = stem_len + cycle.len();
    let mut all_states: Vec<&WorldState> = Vec::with_capacity(total);
    all_states.extend(stem.iter());
    all_states.extend(cycle.iter());
    let next_pos = |i: usize| if i + 1 < total { i + 1 } else { stem_len };

    fn eval_rec(
        prog: &CompiledProgram,
        states: &[&WorldState],
        next_pos: &dyn Fn(usize) -> usize,
        f: &IrLtlFormula,
    ) -> Vec<bool> {
        let m = states.len();
        match f {
            IrLtlFormula::Atom(e) => states
                .iter()
                .map(|st| jaquay_ir::eval_bool(e, jaquay_ir::EvalCtx::new(prog, st)).unwrap_or(false))
                .collect(),
            IrLtlFormula::Not(a) => eval_rec(prog, states, next_pos, a)
                .into_iter()
                .map(|b| !b)
                .collect(),
            IrLtlFormula::And(a, b) => {
                let va = eval_rec(prog, states, next_pos, a);
                let vb = eval_rec(prog, states, next_pos, b);
                (0..m).map(|i| va[i] && vb[i]).collect()
            }
            IrLtlFormula::Or(a, b) => {
                let va = eval_rec(prog, states, next_pos, a);
                let vb = eval_rec(prog, states, next_pos, b);
                (0..m).map(|i| va[i] || vb[i]).collect()
            }
            IrLtlFormula::Implies(a, b) => {
                let va = eval_rec(prog, states, next_pos, a);
                let vb = eval_rec(prog, states, next_pos, b);
                (0..m).map(|i| !va[i] || vb[i]).collect()
            }
            IrLtlFormula::Iff(a, b) => {
                let va = eval_rec(prog, states, next_pos, a);
                let vb = eval_rec(prog, states, next_pos, b);
                (0..m).map(|i| va[i] == vb[i]).collect()
            }
            IrLtlFormula::Next(a) => {
                let va = eval_rec(prog, states, next_pos, a);
                (0..m).map(|i| va[next_pos(i)]).collect()
            }
            IrLtlFormula::Always(a) => {
                let va = eval_rec(prog, states, next_pos, a);
                let mut cur = vec![true; m];
                loop {
                    let nxt: Vec<bool> = (0..m).map(|i| va[i] && cur[next_pos(i)]).collect();
                    if nxt == cur {
                        return cur;
                    }
                    cur = nxt;
                }
            }
            IrLtlFormula::Eventually(a) => {
                let va = eval_rec(prog, states, next_pos, a);
                let mut cur = va.clone();
                loop {
                    let nxt: Vec<bool> = (0..m).map(|i| va[i] || cur[next_pos(i)]).collect();
                    if nxt == cur {
                        return cur;
                    }
                    cur = nxt;
                }
            }
            IrLtlFormula::Until(a, b) => {
                let va = eval_rec(prog, states, next_pos, a);
                let vb = eval_rec(prog, states, next_pos, b);
                let mut cur = vb.clone();
                loop {
                    let nxt: Vec<bool> =
                        (0..m).map(|i| vb[i] || (va[i] && cur[next_pos(i)])).collect();
                    if nxt == cur {
                        return cur;
                    }
                    cur = nxt;
                }
            }
            IrLtlFormula::WeakUntil(a, b) => {
                let va = eval_rec(prog, states, next_pos, a);
                let vb = eval_rec(prog, states, next_pos, b);
                let mut cur = vec![true; m];
                loop {
                    let nxt: Vec<bool> =
                        (0..m).map(|i| vb[i] || (va[i] && cur[next_pos(i)])).collect();
                    if nxt == cur {
                        return cur;
                    }
                    cur = nxt;
                }
            }
            IrLtlFormula::Release(a, b) => {
                let va = eval_rec(prog, states, next_pos, a);
                let vb = eval_rec(prog, states, next_pos, b);
                let mut cur = vec![true; m];
                loop {
                    let nxt: Vec<bool> =
                        (0..m).map(|i| vb[i] && (va[i] || cur[next_pos(i)])).collect();
                    if nxt == cur {
                        return cur;
                    }
                    cur = nxt;
                }
            }
            IrLtlFormula::LeadsTo(a, b) => {
                let va = eval_rec(prog, states, next_pos, a);
                let vb = eval_rec(prog, states, next_pos, b);
                let mut ev_b = vb.clone();
                loop {
                    let nxt: Vec<bool> = (0..m).map(|i| vb[i] || ev_b[next_pos(i)]).collect();
                    if nxt == ev_b {
                        break;
                    }
                    ev_b = nxt;
                }
                let imp: Vec<bool> = (0..m).map(|i| !va[i] || ev_b[i]).collect();
                let mut cur = vec![true; m];
                loop {
                    let nxt: Vec<bool> = (0..m).map(|i| imp[i] && cur[next_pos(i)]).collect();
                    if nxt == cur {
                        return cur;
                    }
                    cur = nxt;
                }
            }
        }
    }

    eval_rec(prog, &all_states, &next_pos, formula)[0]
}
