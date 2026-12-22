//! Executable Lean 4 Reference Differential Oracle Suite (Issue #20).
//!
//! Directly cross-checks `jaquay-checker` (`ctl.rs`, `bdd/ctl.rs`, `ltl.rs`, `ltl_gba.rs`,
//! `compose.rs`, `symmetry.rs`, `por.rs`, `slice.rs`, `stats.rs`, `blindspots.rs`) and
//! `jaquay-kernel` against the compiled Lean 4 reference oracle (`jaquay-lean-oracle`) built
//! from `proofs/metatheory/JaquayMetatheory/Oracle.lean` (28 machine-proved bridge theorems,
//! 0 `sorryAx`, 0 custom axioms).
//!
//! Focuses specifically on the areas where `jaquay-checker` could falsely claim it verified a
//! property: deadlock stuttering across all 12 CTL operators + symbolic ROBBD parity, `WF`/`SF`
//! fair-SCC false passes & spurious lassos, intra-zone softlocks in `compose.rs`, symmetry
//! bisimulation lifting `hLift`, unverified POR/slice reductions, bit-vector boundaries, exact
//! rational DTMC probability bracketing / `Prob0` zeros, and non-vacuity mutation probes.

use jaquay_checker::{
    BlindspotConfig, CheckConfig, CheckOptions, PolicyKind, StateGraph, StatsConfig,
    SymbolicConfig, Verdict, analyze_program_stats, audit_blindspots, check_all_slices,
    check_program, check_program_symbolic, check_program_with_options, check_zones,
    eval_ctl_on_graph, find_fair_cycle_on_graph, symmetry,
};
use jaquay_ir::{
    BitSet256, CompiledProgram, EvalCtx, IrCtlFormula, IrExpr, StateVars, TransitionLabel, Value,
    WorldState, compile_program, eval_bool,
};
use jaquay_lang::{FairnessClause, FairnessKind, parse_program};
use serde_json::{Value as JsonVal, json};
use std::collections::{HashMap, HashSet, VecDeque};
use std::path::PathBuf;
use std::process::Command;
use std::sync::OnceLock;

// ---------------------------------------------------------------------------
// Lean Oracle Binary Discovery & Batch Execution
// ---------------------------------------------------------------------------

fn repo_root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("../..")
        .canonicalize()
        .expect("resolve repo root")
}

fn oracle_binary() -> Option<PathBuf> {
    static BIN: OnceLock<Option<PathBuf>> = OnceLock::new();
    BIN.get_or_init(|| {
        let root = repo_root();
        let meta_dir = root.join("proofs/metatheory");
        let bin = meta_dir.join(".lake/build/bin/jaquay-lean-oracle");
        if bin.is_file() {
            return Some(bin);
        }
        // Try building via `lake` if available on PATH.
        let lake_ok = Command::new("lake")
            .arg("-d")
            .arg(&meta_dir)
            .arg("build")
            .arg("jaquay-lean-oracle")
            .status()
            .map(|s| s.success())
            .unwrap_or(false);
        if lake_ok && bin.is_file() {
            return Some(bin);
        }
        if std::env::var("JAQUAY_REQUIRE_LEAN_ORACLE").as_deref() == Ok("1") {
            panic!(
                "JAQUAY_REQUIRE_LEAN_ORACLE=1 is set, but `jaquay-lean-oracle` could not be found or built at {}",
                bin.display()
            );
        }
        eprintln!(
            "SKIPPED lean_reference_oracle: `jaquay-lean-oracle` not built and `lake` unavailable (set JAQUAY_REQUIRE_LEAN_ORACLE=1 to fail closed)"
        );
        None
    })
    .clone()
}

fn run_lean_batch_raw(queries: &[JsonVal]) -> Option<(bool, JsonVal)> {
    let bin = oracle_binary()?;
    let payload = json!({ "queries": queries }).to_string().into_bytes();
    let (status, stdout_bytes, stderr_bytes) =
        jaquay_checker::cert::run_lean_oracle_batch(&bin, payload, 20).unwrap_or_else(|e| {
            panic!(
                "jaquay-lean-oracle failed on batch of {} queries: {e}",
                queries.len()
            )
        });
    let stdout = String::from_utf8_lossy(&stdout_bytes);
    let stderr = String::from_utf8_lossy(&stderr_bytes);
    let parsed: JsonVal = serde_json::from_str(stdout.trim()).unwrap_or_else(|e| {
        panic!(
            "jaquay-lean-oracle produced invalid JSON ({e})\nexit={:?}\nstdout={stdout}\nstderr={stderr}",
            status.code()
        )
    });
    Some((status.success(), parsed))
}

fn run_lean_batch(queries: &[JsonVal]) -> Option<Vec<JsonVal>> {
    let (ok, parsed) = run_lean_batch_raw(queries)?;
    assert!(
        ok && parsed["ok"].as_bool() == Some(true),
        "jaquay-lean-oracle failed unexpectedly: {parsed}"
    );
    Some(
        parsed["results"]
            .as_array()
            .expect("results array")
            .clone(),
    )
}

fn compile_src(src: &str) -> CompiledProgram {
    let ast = parse_program(src).expect("parse .jaq");
    compile_program(&ast).expect("compile .jaq")
}

// ---------------------------------------------------------------------------
// Deterministic PRNG & Graph Builders (Zero External Dependencies)
// ---------------------------------------------------------------------------

struct Rng(u64);

impl Rng {
    fn new(seed: u64) -> Self {
        Self(seed ^ 0x9E37_79B9_7F4A_7C15)
    }
    fn next_u64(&mut self) -> u64 {
        let mut x = self.0;
        x ^= x << 13;
        x ^= x >> 7;
        x ^= x << 17;
        self.0 = x;
        x
    }
    fn usize(&mut self, bound: usize) -> usize {
        (self.next_u64() as usize) % bound
    }
    fn bool(&mut self, num: u64, den: u64) -> bool {
        (self.next_u64() % den) < num
    }
}

fn make_action_label(edge_idx: usize, action: u16) -> TransitionLabel {
    TransitionLabel::Action {
        action_id: action,
        branch: Some(format!("e{edge_idx}")),
        args: Vec::new(),
        picks: Vec::new(),
    }
}

fn build_synthetic_graph(n: usize, num_roots: usize, raw_edges: &[(usize, usize, u16)]) -> StateGraph {
    let states: Vec<WorldState> = (0..n)
        .map(|i| WorldState {
            vars: StateVars::from_vec(vec![Value::Int(i as i64)]),
            visited_nodes: BitSet256::EMPTY,
            once_choices: BitSet256::EMPTY,
            dialogue: None,
            visit_counts: Vec::new(),
            check_locks: Vec::new(),
        })
        .collect();
    let mut edges = vec![Vec::new(); n];
    let mut preds = vec![Vec::new(); n];
    for (k, &(u, v, a)) in raw_edges.iter().enumerate() {
        edges[u].push((make_action_label(k, a), v));
        preds[v].push(u);
    }
    StateGraph {
        states,
        state_ids: HashMap::new(),
        edges,
        preds,
        parent: vec![None; n],
        parent_perms: vec![Vec::new(); n],
        runtime_violations: Vec::new(),
        truncated: false,
        num_roots,
    }
}

fn ctl_to_lean_json(f: &IrCtlFormula) -> JsonVal {
    match f {
        IrCtlFormula::Atom(IrExpr::Var(id)) => json!({ "op": "atom", "id": *id }),
        IrCtlFormula::Not(a) => json!({ "op": "not", "a": ctl_to_lean_json(a) }),
        IrCtlFormula::And(a, b) => {
            json!({ "op": "and", "a": ctl_to_lean_json(a), "b": ctl_to_lean_json(b) })
        }
        IrCtlFormula::Or(a, b) => {
            json!({ "op": "or", "a": ctl_to_lean_json(a), "b": ctl_to_lean_json(b) })
        }
        IrCtlFormula::Implies(a, b) => {
            json!({ "op": "implies", "a": ctl_to_lean_json(a), "b": ctl_to_lean_json(b) })
        }
        IrCtlFormula::EX(a) => json!({ "op": "ex", "a": ctl_to_lean_json(a) }),
        IrCtlFormula::AX(a) => json!({ "op": "ax", "a": ctl_to_lean_json(a) }),
        IrCtlFormula::EF(a) => json!({ "op": "ef", "a": ctl_to_lean_json(a) }),
        IrCtlFormula::AG(a) => json!({ "op": "ag", "a": ctl_to_lean_json(a) }),
        IrCtlFormula::AF(a) => json!({ "op": "af", "a": ctl_to_lean_json(a) }),
        IrCtlFormula::EG(a) => json!({ "op": "eg", "a": ctl_to_lean_json(a) }),
        IrCtlFormula::EU(a, b) => {
            json!({ "op": "eu", "a": ctl_to_lean_json(a), "b": ctl_to_lean_json(b) })
        }
        IrCtlFormula::AU(a, b) => {
            json!({ "op": "au", "a": ctl_to_lean_json(a), "b": ctl_to_lean_json(b) })
        }
        IrCtlFormula::EW(a, b) => {
            json!({ "op": "ew", "a": ctl_to_lean_json(a), "b": ctl_to_lean_json(b) })
        }
        IrCtlFormula::AW(a, b) => {
            json!({ "op": "aw", "a": ctl_to_lean_json(a), "b": ctl_to_lean_json(b) })
        }
        IrCtlFormula::ER(a, b) => {
            json!({ "op": "er", "a": ctl_to_lean_json(a), "b": ctl_to_lean_json(b) })
        }
        IrCtlFormula::AR(a, b) => {
            json!({ "op": "ar", "a": ctl_to_lean_json(a), "b": ctl_to_lean_json(b) })
        }
        other => panic!("unexpected IrCtlFormula atom in synthetic converter: {other:?}"),
    }
}

fn export_graph_ctl_query(
    prog: &CompiledProgram,
    graph: &StateGraph,
    formula: &IrCtlFormula,
) -> JsonVal {
    fn collect_atoms(f: &IrCtlFormula, atoms: &mut Vec<IrExpr>) -> JsonVal {
        match f {
            IrCtlFormula::Atom(e) => {
                let id = match atoms.iter().position(|x| x == e) {
                    Some(i) => i,
                    None => {
                        let i = atoms.len();
                        atoms.push(e.clone());
                        i
                    }
                };
                json!({ "op": "atom", "id": id })
            }
            IrCtlFormula::Not(a) => json!({ "op": "not", "a": collect_atoms(a, atoms) }),
            IrCtlFormula::And(a, b) => {
                json!({ "op": "and", "a": collect_atoms(a, atoms), "b": collect_atoms(b, atoms) })
            }
            IrCtlFormula::Or(a, b) => {
                json!({ "op": "or", "a": collect_atoms(a, atoms), "b": collect_atoms(b, atoms) })
            }
            IrCtlFormula::Implies(a, b) => {
                json!({ "op": "implies", "a": collect_atoms(a, atoms), "b": collect_atoms(b, atoms) })
            }
            IrCtlFormula::EX(a) => json!({ "op": "ex", "a": collect_atoms(a, atoms) }),
            IrCtlFormula::AX(a) => json!({ "op": "ax", "a": collect_atoms(a, atoms) }),
            IrCtlFormula::EF(a) => json!({ "op": "ef", "a": collect_atoms(a, atoms) }),
            IrCtlFormula::AG(a) => json!({ "op": "ag", "a": collect_atoms(a, atoms) }),
            IrCtlFormula::AF(a) => json!({ "op": "af", "a": collect_atoms(a, atoms) }),
            IrCtlFormula::EG(a) => json!({ "op": "eg", "a": collect_atoms(a, atoms) }),
            IrCtlFormula::EU(a, b) => {
                json!({ "op": "eu", "a": collect_atoms(a, atoms), "b": collect_atoms(b, atoms) })
            }
            IrCtlFormula::AU(a, b) => {
                json!({ "op": "au", "a": collect_atoms(a, atoms), "b": collect_atoms(b, atoms) })
            }
            IrCtlFormula::EW(a, b) => {
                json!({ "op": "ew", "a": collect_atoms(a, atoms), "b": collect_atoms(b, atoms) })
            }
            IrCtlFormula::AW(a, b) => {
                json!({ "op": "aw", "a": collect_atoms(a, atoms), "b": collect_atoms(b, atoms) })
            }
            IrCtlFormula::ER(a, b) => {
                json!({ "op": "er", "a": collect_atoms(a, atoms), "b": collect_atoms(b, atoms) })
            }
            IrCtlFormula::AR(a, b) => {
                json!({ "op": "ar", "a": collect_atoms(a, atoms), "b": collect_atoms(b, atoms) })
            }
        }
    }

    let n = graph.states.len();
    let init: Vec<bool> = (0..n).map(|i| i < graph.num_roots).collect();
    let mut edges = Vec::new();
    for (u, outs) in graph.edges.iter().enumerate() {
        for &(_, v) in outs {
            edges.push(json!([u, v]));
        }
    }
    let mut atom_exprs = Vec::new();
    let f_json = collect_atoms(formula, &mut atom_exprs);
    let atoms_vals: Vec<Vec<bool>> = atom_exprs
        .iter()
        .map(|e| {
            graph
                .states
                .iter()
                .map(|st| eval_bool(e, EvalCtx::new(prog, st)).unwrap_or(false))
                .collect()
        })
        .collect();
    json!({
        "kind": "ctl",
        "n": n,
        "init": init,
        "edges": edges,
        "atoms": atoms_vals,
        "formula": f_json
    })
}

fn json_bool_vec(v: &JsonVal) -> Vec<bool> {
    v.as_array()
        .expect("bool array")
        .iter()
        .map(|b| b.as_bool().expect("bool"))
        .collect()
}

// ===========================================================================
// ORACLE 1: All 12 CTL Operators + Deadlock Stuttering + 3-Way ROBBD Parity
// ===========================================================================

#[test]
fn oracle_1_all_12_ctl_operators_explicit_and_symbolic_parity() {
    let p = || Box::new(IrCtlFormula::Atom(IrExpr::Var(0)));
    let q = || Box::new(IrCtlFormula::Atom(IrExpr::Var(1)));

    // Every single one of the 12 CTL temporal operators + nested combinations!
    let formulas: Vec<(&str, IrCtlFormula)> = vec![
        ("EX p", IrCtlFormula::EX(p())),
        ("AX p", IrCtlFormula::AX(p())),
        ("EF p", IrCtlFormula::EF(p())),
        ("AG p", IrCtlFormula::AG(p())),
        ("AF p", IrCtlFormula::AF(p())),
        ("EG p", IrCtlFormula::EG(p())),
        ("E[p U q]", IrCtlFormula::EU(p(), q())),
        ("A[p U q]", IrCtlFormula::AU(p(), q())),
        ("E[p W q]", IrCtlFormula::EW(p(), q())),
        ("A[p W q]", IrCtlFormula::AW(p(), q())),
        ("E[p R q]", IrCtlFormula::ER(p(), q())),
        ("A[p R q]", IrCtlFormula::AR(p(), q())),
        (
            "AG (p => EF q)",
            IrCtlFormula::AG(Box::new(IrCtlFormula::Implies(
                p(),
                Box::new(IrCtlFormula::EF(q())),
            ))),
        ),
        (
            "AX (EX q)",
            IrCtlFormula::AX(Box::new(IrCtlFormula::EX(q()))),
        ),
        (
            "AF (EG p)",
            IrCtlFormula::AF(Box::new(IrCtlFormula::EG(p()))),
        ),
        (
            "E[AX p W EG q]",
            IrCtlFormula::EW(
                Box::new(IrCtlFormula::AX(p())),
                Box::new(IrCtlFormula::EG(q())),
            ),
        ),
        (
            "A[EX p R AF q]",
            IrCtlFormula::AR(
                Box::new(IrCtlFormula::EX(p())),
                Box::new(IrCtlFormula::AF(q())),
            ),
        ),
    ];

    // Part A: 60 adversarial + random graphs (including deadlocks, self-loops, multi-roots, cycles)
    let mut rng = Rng::new(0xC71_0EAC_1E20);
    let mut queries = Vec::new();
    let mut rust_expected: Vec<(String, Vec<bool>)> = Vec::new();

    for gi in 0..60usize {
        let n = 2 + (gi % 7); // 2..=8 states
        let num_roots = 1 + (gi % 2).min(n - 1);
        let mut raw_edges = Vec::new();
        for u in 0..n {
            // Deliberately force deadlocks on ~30% of states to stress terminal stuttering!
            if gi % 3 == 0 && u == n - 1 {
                continue;
            }
            for v in 0..n {
                if rng.bool(2, 7) {
                    raw_edges.push((u, v, (rng.usize(3)) as u16));
                }
            }
        }
        let p_vec: Vec<bool> = (0..n).map(|_| rng.bool(1, 2)).collect();
        let q_vec: Vec<bool> = (0..n).map(|_| rng.bool(1, 2)).collect();
        let graph = build_synthetic_graph(n, num_roots, &raw_edges);
        let init: Vec<bool> = (0..n).map(|i| i < num_roots).collect();
        let edges_json: Vec<JsonVal> = raw_edges.iter().map(|&(u, v, _)| json!([u, v])).collect();

        for (fname, form) in &formulas {
            let rust_sat = eval_ctl_on_graph(&graph, form, &|e, sid| match e {
                IrExpr::Var(0) => p_vec[sid],
                IrExpr::Var(1) => q_vec[sid],
                _ => unreachable!(),
            });
            queries.push(json!({
                "kind": "ctl",
                "n": n,
                "init": init,
                "edges": edges_json,
                "atoms": [p_vec, q_vec],
                "formula": ctl_to_lean_json(form)
            }));
            rust_expected.push((format!("graph#{gi} (n={n}) {fname}"), rust_sat));
        }
    }

    // Part B: Real `.jaq` program exercising ALL 12 CTL operators + deadlocks -> 3-way parity:
    // Lean Oracle == Explicit `ctl.rs` == Symbolic ROBBD `bdd/ctl.rs`!
    let ctl_jaq = r#"
region Start, LoopA, LoopB, DeadEnd, Goal;
state {
    loc: region = Start;
    ready: bool = false;
    done: bool = false;
}
navmap {
    edge Start -> LoopA when true;
    edge Start -> DeadEnd when true;
    edge LoopA -> LoopB when true;
    edge LoopB -> LoopA when !done;
    edge LoopB -> Goal when ready;
}
action Prepare() {
    requires at(LoopA) && !ready;
    modifies ready;
    ready = true;
}
action Finish() {
    requires at(Goal) && !done;
    modifies done;
    done = true;
}
// Mix of PASS and FAIL properties covering ALL 12 CTL operators + terminal stuttering!
ctl CtlEX_Pass: EX (at(LoopA));
ctl CtlAX_Fail: AX (at(LoopA));
ctl CtlEF_Pass: EF (done);
ctl CtlAG_Fail: AG (!at(DeadEnd));
ctl CtlAF_Fail: AF (done);
ctl CtlEG_Pass: EG (!done);
ctl CtlEU_Pass: E [!at(DeadEnd) U done];
ctl CtlAU_Fail: A [!at(DeadEnd) U done];
ctl CtlEW_Pass: E [!done W at(DeadEnd)];
ctl CtlAW_Pass: A [!at(Goal) W ready];
ctl CtlAW_Fail: A [at(Start) W done];
ctl CtlER_Pass: E [ready R !done];
ctl CtlAR_Pass: A [ready R !at(Goal)];
ctl CtlAR_Fail: A [done R !at(DeadEnd)];
no_softlock SoftlockCheck: AG (!done => EF done);
"#;
    let prog = compile_src(ctl_jaq);
    let graph = StateGraph::explore(&prog, CheckConfig { max_states: 1000 });
    assert!(!graph.truncated);
    let exp_rep = check_program(&prog, CheckConfig { max_states: 1000 });
    let sym_rep = check_program_symbolic(&prog, SymbolicConfig::default())
        .expect("symbolic ROBBD check should succeed on ctl_jaq");

    let base_len = queries.len();
    let mut jaq_prop_names = Vec::new();
    for prop in &prog.properties {
        match prop {
            jaquay_ir::IrProperty::Ctl { name, formula }
            | jaquay_ir::IrProperty::NoSoftlock { name, formula } => {
                queries.push(export_graph_ctl_query(&prog, &graph, formula));
                jaq_prop_names.push(name.clone());
            }
            _ => {}
        }
    }

    let Some(results) = run_lean_batch(&queries) else {
        return;
    };
    assert_eq!(results.len(), queries.len());

    // Verify all 1,020 synthetic graph × CTL operator evaluations bit-for-bit!
    for (i, (label, rust_sat)) in rust_expected.iter().enumerate() {
        let lean_sat = json_bool_vec(&results[i]["sat"]);
        assert_eq!(
            &lean_sat, rust_sat,
            "CTL DIVERGENCE between Lean Oracle and Rust ctl.rs on {label}!"
        );
    }

    // Verify 3-way parity (Lean == Explicit == Symbolic ROBBD) on real `.jaq`!
    for (offset, pname) in jaq_prop_names.iter().enumerate() {
        let lean_res = &results[base_len + offset];
        let lean_pass = lean_res
            .get("holds_init")
            .or_else(|| lean_res.get("holds"))
            .and_then(|b| b.as_bool())
            .expect("lean boolean verdict");
        let exp_p = exp_rep
            .properties
            .iter()
            .find(|p| p.name == *pname)
            .unwrap_or_else(|| panic!("missing explicit prop {pname}"));
        let sym_p = sym_rep
            .properties
            .iter()
            .find(|p| p.name == *pname)
            .unwrap_or_else(|| panic!("missing symbolic prop {pname}"));
        let exp_pass = exp_p.verdict == Verdict::Pass;
        let sym_pass = sym_p.verdict == Verdict::Pass;
        assert_eq!(
            lean_pass, exp_pass,
            "Lean vs Explicit CTL mismatch on '{pname}': lean={lean_pass}, explicit={exp_pass}"
        );
        assert_eq!(
            lean_pass, sym_pass,
            "Lean vs Symbolic ROBBD CTL mismatch on '{pname}': lean={lean_pass}, symbolic={sym_pass}"
        );
    }
}

// ===========================================================================
// ORACLE 2: Fairness (`WF`/`SF`), Lasso Soundness, & GBA False-Pass Hunting
// ===========================================================================

/// Reconstructs a concrete `(stem, cycle)` or `(stem, end_state)` from a `StateGraph` + Rust's
/// `find_fair_cycle_on_graph` output so Lean can verify the exact counterexample trace!
fn trace_path_in_mask(
    graph: &StateGraph,
    starts: &[usize],
    allowed: &HashSet<usize>,
    target: usize,
) -> Option<(usize, Vec<(usize, u16)>)> {
    let mut parent: HashMap<usize, Option<(usize, u16)>> = HashMap::new();
    let mut q = VecDeque::new();
    for &s in starts {
        if allowed.contains(&s) && !parent.contains_key(&s) {
            parent.insert(s, None);
            q.push_back(s);
        }
    }
    while let Some(u) = q.pop_front() {
        if u == target {
            let mut steps = Vec::new();
            let mut cur = u;
            while let Some(Some((p, act))) = parent.get(&cur) {
                steps.push((*p, *act));
                cur = *p;
            }
            steps.reverse();
            return Some((cur, steps));
        }
        for (lbl, v) in &graph.edges[u] {
            if allowed.contains(v) && !parent.contains_key(v) {
                let act = match lbl {
                    TransitionLabel::Action { action_id, .. } => *action_id,
                    _ => 0,
                };
                parent.insert(*v, Some((u, act)));
                q.push_back(*v);
            }
        }
    }
    None
}

fn follow_labels_in_graph(
    graph: &StateGraph,
    start: usize,
    labels: &[TransitionLabel],
) -> Vec<(usize, u16)> {
    let mut cur = start;
    let mut out = Vec::with_capacity(labels.len());
    for lbl in labels {
        let act = match lbl {
            TransitionLabel::Action { action_id, .. } => *action_id,
            _ => 0,
        };
        let &(_, next) = graph.edges[cur]
            .iter()
            .find(|(l, _)| l == lbl)
            .expect("label must match an outgoing edge");
        out.push((cur, act));
        cur = next;
    }
    assert_eq!(cur, start, "extracted cycle must close back to entry");
    out
}

#[test]
fn oracle_2_fairness_wf_sf_lassos_and_gba_false_pass_hunt() {
    let mut queries = Vec::new();
    let mut expected_fair_verdicts: Vec<(String, bool)> = Vec::new();
    let mut lasso_check_indices: Vec<(String, usize)> = Vec::new();

    // Part A: 40 synthetic LTSs (including WF-vs-SF separation & deadlock-under-SF gadgets)
    let mut rng = Rng::new(0xFA1E_5500_2026);
    let matcher = |l: &TransitionLabel, sel: &str| {
        matches!(l, TransitionLabel::Action { action_id, .. } if format!("a{action_id}") == sel)
    };

    for gi in 0..40usize {
        let (n, raw_edges, q_vec, fairness) = if gi == 0 {
            // Classic WF-vs-SF gadget under WF(a1): 0 --a0--> 1, 1 --a0--> 0, 0 --a1--> 2 (goal).
            // `a1` is enabled at 0, disabled at 1 -> WF(a1) ALLOWS the 0<->1 cycle -> eventually fails!
            (
                3,
                vec![(0, 1, 0), (1, 0, 0), (0, 2, 1), (2, 2, 0)],
                vec![false, false, true],
                vec![FairnessClause {
                    kind: FairnessKind::Weak,
                    action_selector: "a1".into(),
                }],
            )
        } else if gi == 1 {
            // Same gadget under SF(a1): `a1` enabled infinitely often on 0<->1 -> SF FORBIDS cycle -> PASSES!
            (
                3,
                vec![(0, 1, 0), (1, 0, 0), (0, 2, 1), (2, 2, 0)],
                vec![false, false, true],
                vec![FairnessClause {
                    kind: FairnessKind::Strong,
                    action_selector: "a1".into(),
                }],
            )
        } else if gi == 2 {
            // Deadlock under SF(a0): 0 --a0--> 1 (deadlock), 0 --a1--> 2 (goal). Deadlock is trivially fair -> FAILS!
            (
                3,
                vec![(0, 1, 0), (0, 2, 1)],
                vec![false, false, true],
                vec![FairnessClause {
                    kind: FairnessKind::Strong,
                    action_selector: "a0".into(),
                }],
            )
        } else {
            let n = 3 + (gi % 5);
            let mut edges = Vec::new();
            for u in 0..n {
                for v in 0..n {
                    if rng.bool(2, 7) {
                        edges.push((u, v, rng.usize(3) as u16));
                    }
                }
            }
            let mut q = vec![false; n];
            q[n - 1] = true;
            let num_f = 1 + (gi % 2);
            let mut fc = Vec::new();
            for _ in 0..num_f {
                fc.push(FairnessClause {
                    kind: if rng.bool(1, 2) {
                        FairnessKind::Strong
                    } else {
                        FairnessKind::Weak
                    },
                    action_selector: format!("a{}", rng.usize(3)),
                });
            }
            (n, edges, q, fc)
        };

        let graph = build_synthetic_graph(n, 1, &raw_edges);
        let mut init = vec![false; n];
        init[0] = true;

        // Compute reachable ¬Q subset from root 0 (mirrors `ltl.rs::Eventually`)
        let mut allowed = HashSet::new();
        if !q_vec[0] {
            let mut bfs = VecDeque::new();
            allowed.insert(0);
            bfs.push_back(0);
            while let Some(u) = bfs.pop_front() {
                for &(_, v) in &graph.edges[u] {
                    if !q_vec[v] && allowed.insert(v) {
                        bfs.push_back(v);
                    }
                }
            }
        }
        let rust_ce = find_fair_cycle_on_graph(&graph, &allowed, &fairness, &matcher);
        let rust_holds = rust_ce.is_none();

        let edges_json: Vec<JsonVal> = raw_edges
            .iter()
            .map(|&(u, v, a)| json!([u, a, v]))
            .collect();
        let fair_json: Vec<JsonVal> = fairness
            .iter()
            .map(|fc| {
                let act: u16 = fc.action_selector[1..].parse().unwrap();
                json!({
                    "kind": if fc.kind == FairnessKind::Weak { "weak" } else { "strong" },
                    "acts": [act]
                })
            })
            .collect();

        queries.push(json!({
            "kind": "fair_ltl",
            "n": n,
            "init": init,
            "edges": edges_json,
            "fairness": fair_json,
            "prop": "eventually",
            "q": q_vec
        }));
        expected_fair_verdicts.push((format!("lts#{gi} eventually"), rust_holds));

        // Whenever Rust emits a counterexample, ALSO submit the exact lasso or deadlock stem to
        // Lean's proved refutation validator (`checkFairLassoEventually_sound` / `checkDeadlockStemEventually_sound`)!
        if let Some((entry, cycle_labels)) = rust_ce {
            let (_, stem_steps) = trace_path_in_mask(&graph, &[0], &allowed, entry)
                .expect("stem to counterexample entry");
            let stem_json: Vec<JsonVal> = stem_steps.iter().map(|&(s, a)| json!([s, a])).collect();
            let q_idx = queries.len();
            if cycle_labels.is_empty() {
                queries.push(json!({
                    "kind": "deadlock_stem",
                    "n": n,
                    "init": init,
                    "edges": edges_json,
                    "q": q_vec,
                    "stem": stem_json,
                    "end_state": entry
                }));
            } else {
                let cyc_steps = follow_labels_in_graph(&graph, entry, &cycle_labels);
                let cyc_json: Vec<JsonVal> = cyc_steps.iter().map(|&(s, a)| json!([s, a])).collect();
                queries.push(json!({
                    "kind": "fair_lasso",
                    "n": n,
                    "init": init,
                    "edges": edges_json,
                    "fairness": fair_json,
                    "prop": "eventually",
                    "q": q_vec,
                    "stem": stem_json,
                    "cycle": cyc_json
                }));
            }
            lasso_check_indices.push((format!("lts#{gi} counterexample"), q_idx));
        }
    }

    // Part B: Real `.jaq` programs through `check_program` exercising BOTH `ltl.rs` AND `ltl_gba.rs`
    // (`eventually`, `leads_to`, `[]<>`, `<>[]` under `weak_fair` and `strong_fair`)!
    let ltl_jaq = r#"
region R;
state {
    loc: region = R;
    phase: int[0..2] = 0;
}
action Toggle() {
    requires phase < 2;
    modifies phase;
    phase = 1 - phase;
}
action Escape() {
    requires phase == 0;
    modifies phase;
    phase = 2;
}
action StayDone() {
    requires phase == 2;
    modifies phase;
    phase = 2;
}
// Under WF(Escape): Escape is disabled at phase==1, so 0<->1 cycle is WF-fair -> ALL 3 FAIL!
temporal WfEv: weak_fair(Escape) => eventually (phase == 2);
temporal WfLeads: weak_fair(Escape) => ((phase == 0) ~> (phase == 2));
temporal WfRec: weak_fair(Escape) => []<>(phase == 2);
// Under SF(Escape): Escape is enabled infinitely often on 0<->1, so SF forbids cycle -> ALL 4 PASS!
temporal SfEv: strong_fair(Escape) => eventually (phase == 2);
temporal SfLeads: strong_fair(Escape) => ((phase == 0) ~> (phase == 2));
temporal SfRec: strong_fair(Escape) => []<>(phase == 2);
temporal SfPers: strong_fair(Escape) => <>[](phase == 2);
// Persistence under WF fails (cycle visits phase==0 and phase==1 forever):
temporal WfPers: weak_fair(Escape) => <>[](phase == 2);
"#;
    let prog = compile_src(ltl_jaq);
    let graph = StateGraph::explore(&prog, CheckConfig { max_states: 1000 });
    let rep = check_program(&prog, CheckConfig { max_states: 1000 });

    let n = graph.states.len();
    let init: Vec<bool> = (0..n).map(|i| i < graph.num_roots).collect();
    let mut edges_json = Vec::new();
    for (u, outs) in graph.edges.iter().enumerate() {
        for (lbl, v) in outs {
            let aid = match lbl {
                TransitionLabel::Action { action_id, .. } => *action_id,
                _ => 999,
            };
            edges_json.push(json!([u, aid, *v]));
        }
    }
    let escape_aid = prog
        .actions
        .iter()
        .position(|a| a.name == "Escape")
        .expect("Escape action");
    let phase0: Vec<bool> = graph
        .states
        .iter()
        .map(|s| s.vars[1] == Value::Int(0))
        .collect();
    let phase2: Vec<bool> = graph
        .states
        .iter()
        .map(|s| s.vars[1] == Value::Int(2))
        .collect();

    let jaq_cases = [
        ("WfEv", "weak", "eventually"),
        ("WfLeads", "weak", "leads_to"),
        ("WfRec", "weak", "always_eventually"),
        ("WfPers", "weak", "eventually_always"),
        ("SfEv", "strong", "eventually"),
        ("SfLeads", "strong", "leads_to"),
        ("SfRec", "strong", "always_eventually"),
        ("SfPers", "strong", "eventually_always"),
    ];
    let mut jaq_check_indices = Vec::new();
    for (pname, fkind, prop_kind) in jaq_cases {
        let rust_pass = rep
            .properties
            .iter()
            .find(|p| p.name == pname)
            .unwrap()
            .verdict
            == Verdict::Pass;
        let q_idx = queries.len();
        queries.push(json!({
            "kind": "fair_ltl",
            "n": n,
            "init": init,
            "edges": edges_json,
            "fairness": [{ "kind": fkind, "acts": [escape_aid] }],
            "prop": prop_kind,
            "p": phase0,
            "q": phase2
        }));
        jaq_check_indices.push((pname, q_idx, rust_pass));
    }

    let Some(results) = run_lean_batch(&queries) else {
        return;
    };

    // Assert every synthetic fair_ltl verdict matches Lean (zero false passes!)
    let mut fair_cursor = 0usize;
    for (qi, q) in queries.iter().enumerate() {
        if q["kind"] == "fair_ltl" && fair_cursor < expected_fair_verdicts.len() {
            let (ref label, rust_holds) = expected_fair_verdicts[fair_cursor];
            let lean_holds = results[qi]["holds"].as_bool().unwrap();
            assert_eq!(
                lean_holds, rust_holds,
                "FAIR-LTL DIVERGENCE on {label}: lean={lean_holds}, rust={rust_holds}"
            );
            fair_cursor += 1;
        }
    }
    // Assert every Rust counterexample lasso/deadlock stem is Lean-certified valid!
    for (label, qi) in &lasso_check_indices {
        assert_eq!(
            results[*qi]["valid_refutation"].as_bool(),
            Some(true),
            "SPURIOUS COUNTEREXAMPLE rejected by Lean on {label}: {}",
            results[*qi]
        );
    }
    // Assert real `.jaq` (`ltl.rs` + `ltl_gba.rs`) matches Lean on all 8 WF/SF cases!
    for (pname, qi, rust_pass) in jaq_check_indices {
        let lean_holds = results[qi]["holds"].as_bool().unwrap();
        assert_eq!(
            lean_holds, rust_pass,
            "Real .jaq LTL/GBA mismatch on '{pname}': lean={lean_holds}, rust={rust_pass}"
        );
    }
}

// ===========================================================================
// ORACLE 3: Compositional Assume-Guarantee Zone Stitching vs. Monolithic Stitch
// ===========================================================================

#[test]
fn oracle_3_compositional_zones_monolithic_stitch_parity() {
    // Case 1: Valid 2-zone chain (`Z1 -> Z2`)
    // Case 2: Broken exit-to-entry handoff (`ActA -> ActB` missing gold)
    // Case 3: Intra-zone softlock (`Act1_Trap -> Act2_Goal`, violating `hExitA`!)
    let z1_ok = compile_src(
        r#"
zone Z1 {
    exports { key };
    assumes_on_entry: true;
    exit_when: key;
    guarantees_on_exit: key;
    transitions_to: Z2;
}
region Hall;
state { loc: region = Hall; key: bool = false; }
action FindKey() { requires !key; modifies key; key = true; }
"#,
    );
    let z2_ok = compile_src(
        r#"
zone Z2 {
    imports { key };
    assumes_on_entry: key;
    exit_when: won;
    guarantees_on_exit: won;
}
region Vault;
state { loc: region = Vault; key: bool = true; won: bool = false; }
action Unlock() { requires key && !won; modifies won; won = true; }
no_softlock AlwaysWin: AG (!won => EF won);
"#,
    );
    let z1_trap = compile_src(
        r#"
zone Act1_Trap {
    exports { key };
    assumes_on_entry: true;
    exit_when: key;
    guarantees_on_exit: key;
    transitions_to: Z2;
}
region Hall;
state { loc: region = Hall; key: bool = false; trapped: bool = false; }
action FindKey() { requires !key && !trapped; modifies key; key = true; }
action TrapSelf() { requires !key && !trapped; modifies trapped; trapped = true; }
"#,
    );

    let rep_ok = check_zones(&[z1_ok.clone(), z2_ok.clone()], CheckConfig { max_states: 1000 });
    let rep_trap = check_zones(&[z1_trap.clone(), z2_ok.clone()], CheckConfig { max_states: 1000 });

    // Export exact 2-zone finite transition systems + bridge maps to Lean `composition` oracle!
    let build_comp_query = |a: &CompiledProgram, b: &CompiledProgram, break_link: bool| -> JsonVal {
        let ga = StateGraph::explore(a, CheckConfig { max_states: 1000 });
        // Explore B from ALL scalar values of `key ∈ {false, true}` so we can observe both valid & invalid links!
        let mut b_roots = Vec::new();
        let key_vid_b = b.vars.iter().position(|v| v.name == "key").unwrap();
        let won_vid_b = b.vars.iter().position(|v| v.name == "won").unwrap();
        for kv in [false, true] {
            let mut st = b.initial_state();
            st.vars[key_vid_b] = Value::Bool(kv);
            b_roots.push(st);
        }
        // Build combined reachable graph for B from both roots (init2 marks ONLY `assumes_on_entry: key == true`)
        let mut gb_states = Vec::new();
        let mut gb_ids = HashMap::new();
        let mut gb_edges = Vec::new();
        let mut bq = VecDeque::new();
        for r in b_roots {
            if !gb_ids.contains_key(&r) {
                let id = gb_states.len();
                gb_ids.insert(r.clone(), id);
                gb_states.push(r);
                gb_edges.push(Vec::new());
                bq.push_back(id);
            }
        }
        while let Some(u) = bq.pop_front() {
            for step in jaquay_ir::step_all_enabled(b, &gb_states[u]) {
                if step.violation.is_some() {
                    continue;
                }
                let v = match gb_ids.get(&step.next_state) {
                    Some(&id) => id,
                    None => {
                        let id = gb_states.len();
                        gb_ids.insert(step.next_state.clone(), id);
                        gb_states.push(step.next_state);
                        gb_edges.push(Vec::new());
                        bq.push_back(id);
                        id
                    }
                };
                gb_edges[u].push(v);
            }
        }

        let n1 = ga.states.len();
        let init1: Vec<bool> = (0..n1).map(|i| i < ga.num_roots).collect();
        let edges1: Vec<JsonVal> = ga
            .edges
            .iter()
            .enumerate()
            .flat_map(|(u, outs)| outs.iter().map(move |&(_, v)| json!([u, v])))
            .collect();
        let key_vid_a = a.vars.iter().position(|v| v.name == "key").unwrap();
        let exit1: Vec<bool> = ga
            .states
            .iter()
            .map(|s| s.vars[key_vid_a] == Value::Bool(true))
            .collect();
        let inv1 = vec![true; n1];

        let n2 = gb_states.len();
        let init2: Vec<bool> = gb_states
            .iter()
            .map(|s| s.vars[key_vid_b] == Value::Bool(true) && s.vars[won_vid_b] == Value::Bool(false))
            .collect();
        let edges2: Vec<JsonVal> = gb_edges
            .iter()
            .enumerate()
            .flat_map(|(u, outs)| outs.iter().map(move |&v| json!([u, v])))
            .collect();
        let ended2: Vec<bool> = gb_states
            .iter()
            .map(|s| s.vars[won_vid_b] == Value::Bool(true))
            .collect();
        let goal2 = ended2.clone();
        let inv2 = vec![true; n2];

        let bridge: Vec<usize> = ga
            .states
            .iter()
            .map(|s| {
                let mut dst = b.initial_state();
                let kv = if break_link {
                    Value::Bool(false)
                } else {
                    s.vars[key_vid_a]
                };
                dst.vars[key_vid_b] = kv;
                gb_ids[&dst]
            })
            .collect();

        json!({
            "kind": "composition",
            "n1": n1,
            "init1": init1,
            "edges1": edges1,
            "exit1": exit1,
            "inv1": inv1,
            "n2": n2,
            "init2": init2,
            "edges2": edges2,
            "ended2": ended2,
            "goal2": goal2,
            "inv2": inv2,
            "bridge": bridge
        })
    };

    let queries = vec![
        build_comp_query(&z1_ok, &z2_ok, false),
        build_comp_query(&z1_ok, &z2_ok, true),
        build_comp_query(&z1_trap, &z2_ok, false),
    ];
    let Some(res) = run_lean_batch(&queries) else {
        return;
    };

    // Case 1: valid chain passes both Rust `check_zones` AND Lean compositional + monolithic stitch!
    assert!(rep_ok.overall_pass);
    assert_eq!(res[0]["comp_safety"].as_bool(), Some(true));
    assert_eq!(res[0]["comp_no_softlock"].as_bool(), Some(true));
    assert_eq!(res[0]["mono_safety"].as_bool(), Some(true));
    assert_eq!(res[0]["mono_no_softlock"].as_bool(), Some(true));

    // Case 2: broken link fails Lean `link_ok` and `comp_no_softlock`!
    assert_eq!(res[1]["link_ok"].as_bool(), Some(false));
    assert_eq!(res[1]["comp_no_softlock"].as_bool(), Some(false));
    assert_eq!(res[1]["mono_no_softlock"].as_bool(), Some(false));

    // Case 3: intra-zone softlock fails BOTH Rust `check_zones` (fixed `hExitA`!) AND Lean!
    assert!(!rep_trap.overall_pass);
    assert!(!rep_trap.zones[0].all_states_can_exit);
    assert_eq!(res[2]["all_reach1_can_exit"].as_bool(), Some(false));
    assert_eq!(res[2]["comp_no_softlock"].as_bool(), Some(false));
    assert_eq!(res[2]["mono_no_softlock"].as_bool(), Some(false));
}

// ===========================================================================
// ORACLE 4: Symmetry Quotient Bisimulation (`hLift` + `hInv`) Certification
// ===========================================================================

#[test]
fn oracle_4_symmetry_quotient_bisimulation_hlift_certification() {
    // Real `.jaq` with `symmetric enum` using `set<E>`, `map<E, int[0..2]>`, and `list<E, 2>`!
    let sym_jaq = r#"
symmetric enum Relic { A, B, C }
region Shrine;
state {
    loc: region = Shrine;
    pool: set<Relic> = {A, B, C};
    taken: set<Relic> = {};
    charge: map<Relic, int[0..2]> = { _: 0 };
    order: list<Relic, 2> = [];
    done: bool = false;
}
action DrawRelic() {
    requires !is_empty(pool) && len(order) < 2 && !done;
    modifies pool, taken, charge, order;
    sample r from pool {
        taken = taken union {r};
        charge[r] = 1;
        order = append(order, r);
    }
}
action Finish() {
    requires len(order) == 2 && !done;
    modifies done;
    done = true;
}
invariant DisjointPool: is_empty(pool intersect taken) && (card(pool) + card(taken) == 3);
no_softlock AlwaysFinish: AG (!done => EF done);
"#;
    let prog = compile_src(sym_jaq);

    // 1. Explore FULL CONCRETE graph (no symmetry) and SYMMETRY-REDUCED graph
    let concrete = StateGraph::explore_with_options(
        &prog,
        CheckOptions {
            max_states: 5000,
            use_symmetry: false,
            use_por: false,
        },
    );
    let reduced = StateGraph::explore_with_options(
        &prog,
        CheckOptions {
            max_states: 5000,
            use_symmetry: true,
            use_por: false,
        },
    );
    assert!(!concrete.truncated && !reduced.truncated);
    assert!(
        reduced.states.len() < concrete.states.len(),
        "symmetry reduction must actually shrink states ({} vs {})",
        reduced.states.len(),
        concrete.states.len()
    );

    // 2. Build exact `canon : Fin n -> Fin n` induced by Rust's `symmetry::canonicalize_state`!
    let n = concrete.states.len();
    let canon: Vec<usize> = concrete
        .states
        .iter()
        .map(|st| {
            let (c_st, _) = symmetry::canonicalize_state(&prog, st);
            *concrete
                .state_ids
                .get(&c_st)
                .expect("canonical representative must be a reachable concrete state")
        })
        .collect();

    let init: Vec<bool> = (0..n).map(|i| i < concrete.num_roots).collect();
    let edges: Vec<JsonVal> = concrete
        .edges
        .iter()
        .enumerate()
        .flat_map(|(u, outs)| outs.iter().map(move |&(_, v)| json!([u, v])))
        .collect();

    let inv_expr = match &prog.properties[0] {
        jaquay_ir::IrProperty::Invariant { expr, .. } => expr,
        _ => unreachable!(),
    };
    let done_vid = prog.vars.iter().position(|v| v.name == "done").unwrap();
    let pred: Vec<bool> = concrete
        .states
        .iter()
        .map(|s| eval_bool(inv_expr, EvalCtx::new(&prog, s)).unwrap_or(false))
        .collect();
    let ended: Vec<bool> = concrete
        .states
        .iter()
        .map(|s| s.vars[done_vid] == Value::Bool(true))
        .collect();
    let goal = ended.clone();

    let Some(res) = run_lean_batch(&[json!({
        "kind": "quotient_bisim",
        "n": n,
        "init": init,
        "edges": edges,
        "canon": canon,
        "pred": pred,
        "ended": ended,
        "goal": goal
    })]) else {
        return;
    };

    // Lean certifies `hLift` (exact bisimulation!) AND predicate invariance on Rust's `canonicalize_state`!
    assert_eq!(
        res[0]["lift_ok"].as_bool(),
        Some(true),
        "SYMMETRY BUG: Rust canonicalize_state violated Reduction.lean hLift! {}",
        res[0]
    );
    assert_eq!(res[0]["pred_inv"].as_bool(), Some(true));
    assert_eq!(res[0]["ended_inv"].as_bool(), Some(true));
    assert_eq!(res[0]["goal_inv"].as_bool(), Some(true));
    assert_eq!(res[0]["concrete_safe"], res[0]["quotient_safe"]);
    assert_eq!(res[0]["concrete_no_softlock"], res[0]["quotient_no_softlock"]);

    // Also confirm Rust reports match Lean
    let rep_conc = check_program_with_options(
        &prog,
        CheckOptions {
            max_states: 5000,
            use_symmetry: false,
            use_por: false,
        },
    );
    let rep_sym = check_program_with_options(
        &prog,
        CheckOptions {
            max_states: 5000,
            use_symmetry: true,
            use_por: false,
        },
    );
    assert!(rep_conc.overall_pass && rep_sym.overall_pass);
    assert_eq!(res[0]["concrete_safe"].as_bool(), Some(true));

    // 3. Multi-symmetric-enum program (two independent symmetric enums + dialogue entry_vars):
    //    certify `hLift` in Lean's `quotient_bisim` as well!
    let multi_sym_jaq = r#"
symmetric enum Gem { G1, G2 }
symmetric enum Seal { S1, S2 }
region Vault;
state {
    loc: region = Vault;
    gems: set<Gem> = {G1, G2};
    seals: set<Seal> = {S1, S2};
    gem_power: map<Gem, int[0..1]> = { _: 0 };
    opened: bool = false;
}
action PlaceGem() {
    requires !is_empty(gems) && !opened;
    modifies gems, gem_power;
    sample g from gems {
        gem_power[g] = 1;
    }
}
action BreakSeal() {
    requires !is_empty(seals) && !opened;
    modifies seals;
    sample s from seals {}
}
title: UnlockVault
location: Vault
requires: is_empty(gems) && is_empty(seals) && !opened
modifies: opened
---
-> Open the vault
    <<set opened = true>>
===
invariant GemsMatchPower: card(gems) + (count g in Gem :: gem_power[g] == 1) == 2;
no_softlock AlwaysOpenable: AG (!opened => EF opened);
"#;
    let mprog = compile_src(multi_sym_jaq);
    let mconc = StateGraph::explore_with_options(
        &mprog,
        CheckOptions {
            max_states: 5000,
            use_symmetry: false,
            use_por: false,
        },
    );
    let mred = StateGraph::explore_with_options(
        &mprog,
        CheckOptions {
            max_states: 5000,
            use_symmetry: true,
            use_por: false,
        },
    );
    assert!(!mconc.truncated && !mred.truncated);
    assert!(mred.states.len() < mconc.states.len());
    let mn = mconc.states.len();
    let mcanon: Vec<usize> = mconc
        .states
        .iter()
        .map(|st| {
            let (c_st, _) = symmetry::canonicalize_state(&mprog, st);
            *mconc.state_ids.get(&c_st).expect("canonical state reachable")
        })
        .collect();
    let minit: Vec<bool> = (0..mn).map(|i| i < mconc.num_roots).collect();
    let medges: Vec<JsonVal> = mconc
        .edges
        .iter()
        .enumerate()
        .flat_map(|(u, outs)| outs.iter().map(move |&(_, v)| json!([u, v])))
        .collect();
    let minv_expr = match &mprog.properties[0] {
        jaquay_ir::IrProperty::Invariant { expr, .. } => expr,
        _ => unreachable!(),
    };
    let mopen_vid = mprog.vars.iter().position(|v| v.name == "opened").unwrap();
    let mpred: Vec<bool> = mconc
        .states
        .iter()
        .map(|s| eval_bool(minv_expr, EvalCtx::new(&mprog, s)).unwrap_or(false))
        .collect();
    let mended: Vec<bool> = mconc
        .states
        .iter()
        .map(|s| s.vars[mopen_vid] == Value::Bool(true))
        .collect();
    let Some(mres) = run_lean_batch(&[json!({
        "kind": "quotient_bisim",
        "n": mn,
        "init": minit,
        "edges": medges,
        "canon": mcanon,
        "pred": mpred,
        "ended": mended,
        "goal": mended
    })]) else {
        return;
    };
    assert_eq!(mres[0]["lift_ok"].as_bool(), Some(true));
    assert_eq!(mres[0]["pred_inv"].as_bool(), Some(true));
    assert_eq!(mres[0]["ended_inv"].as_bool(), Some(true));
    assert_eq!(mres[0]["goal_inv"].as_bool(), Some(true));
    assert_eq!(mres[0]["concrete_safe"].as_bool(), Some(true));
    assert_eq!(mres[0]["quotient_safe"].as_bool(), Some(true));
    assert_eq!(mres[0]["concrete_no_softlock"].as_bool(), Some(true));
    assert_eq!(mres[0]["quotient_no_softlock"].as_bool(), Some(true));
    assert_eq!(res[0]["concrete_no_softlock"].as_bool(), Some(true));
}

// ===========================================================================
// ORACLE 5: Unverified Reductions (`por.rs` & `slice.rs`) vs. Lean Oracle
// ===========================================================================

#[test]
fn oracle_5_por_and_slice_verdict_preservation_against_lean() {
    // Program with 2 independent local switches (`a`, `b`) + an irrelevant counter (`noise`)
    // AND both a passing invariant and a failing `no_softlock` / `EX` property!
    let por_slice_jaq = r#"
region R;
state {
    loc: region = R;
    a: bool = false;
    b: bool = false;
    c: bool = false;
    noise: int[0..2] = 0;
    done: bool = false;
}
action FlipA() { requires !a && !done; modifies a; a = true; }
action FlipB() { requires !b && !done; modifies b; b = true; }
action FlipC() { requires !c && !done; modifies c; c = true; }
action TickNoise() { requires noise < 2; modifies noise; noise += 1; }
action Complete() { requires a && b && c && !done; modifies done; done = true; }

slice CoreSlice {
    abstract noise;
}

invariant SafeDone: done => (a && b && c);
no_softlock CanComplete: AG (!done => EF done);
"#;
    let prog = compile_src(por_slice_jaq);

    let full_graph = StateGraph::explore_with_options(
        &prog,
        CheckOptions {
            max_states: 5000,
            use_symmetry: false,
            use_por: false,
        },
    );
    let por_graph = StateGraph::explore_with_options(
        &prog,
        CheckOptions {
            max_states: 5000,
            use_symmetry: false,
            use_por: true,
        },
    );
    assert!(!full_graph.truncated && !por_graph.truncated);
    assert!(
        por_graph.states.len() <= full_graph.states.len(),
        "POR graph ({}) should not exceed full graph ({})",
        por_graph.states.len(),
        full_graph.states.len()
    );

    let to_ns_query = |g: &StateGraph| -> JsonVal {
        let n = g.states.len();
        let init: Vec<bool> = (0..n).map(|i| i < g.num_roots).collect();
        let edges: Vec<JsonVal> = g
            .edges
            .iter()
            .enumerate()
            .flat_map(|(u, outs)| outs.iter().map(move |&(_, v)| json!([u, v])))
            .collect();
        let done_vid = prog.vars.iter().position(|v| v.name == "done").unwrap();
        let ended: Vec<bool> = g
            .states
            .iter()
            .map(|s| s.vars[done_vid] == Value::Bool(true))
            .collect();
        json!({
            "kind": "no_softlock",
            "n": n,
            "init": init,
            "edges": edges,
            "ended": ended,
            "goal": ended
        })
    };

    let Some(res) = run_lean_batch(&[to_ns_query(&full_graph), to_ns_query(&por_graph)]) else {
        return;
    };
    let lean_full = res[0]["holds"].as_bool().unwrap();
    let lean_por = res[1]["holds"].as_bool().unwrap();
    assert_eq!(
        lean_full, lean_por,
        "POR broke NoSoftlock verdict against Lean Oracle!"
    );
    assert!(lean_full);

    let rep_por = check_program_with_options(
        &prog,
        CheckOptions {
            max_states: 5000,
            use_symmetry: false,
            use_por: true,
        },
    );
    assert!(rep_por.overall_pass);

    let slices = check_all_slices(
        &prog,
        CheckOptions {
            max_states: 5000,
            use_symmetry: false,
            use_por: false,
        },
    )
    .expect("slice check succeeds");
    assert_eq!(slices.len(), 1);
    assert!(slices[0].overall_pass);
}

// ===========================================================================
// ORACLE 6: Kernel BitVec Boundaries & Exact Rational DTMC Absorption Parity
// ===========================================================================

fn f64_to_rat_1e12(x: f64) -> (i64, u64) {
    const SCALE: u64 = 1_000_000_000_000;
    let num = (x * (SCALE as f64)).round() as i64;
    (num, SCALE)
}

#[test]
fn oracle_6_kernel_bitvec_and_exact_rational_dtmc_soundness() {
    use jaquay_kernel::v1;

    // Part A: Exhaustive boundary cases for `jaquay-kernel` vs. `Kernel.lean`
    let kernel_cases: Vec<(i64, i64, i64, i64, i64, u64, u64)> = vec![
        (i64::MIN, -10, 10, i64::MAX, 1, 0, 0x123),
        (i64::MAX, -10, 10, i64::MIN, -1, 1 | (0x42 << 4), 0x7FFF),
        (-5, -5, 5, i64::MIN, 1, 4 | (0x11 << 4), 0x55),
        (0, -100, 100, 42, 0, 0, 0),
        (i64::MAX - 1, 0, i64::MAX, -1, i64::MIN, 2 | (0x3 << 4) | (0x5 << 19), 0x7),
    ];

    let nav_adj: [u64; 4] = [0b0010, 0b0101, 0b1010, 0b0100]; // 0 <-> 1 <-> 2 <-> 3
    let mut queries = Vec::new();
    for &(cv, clo, chi, a, b, dstack, daddr) in &kernel_cases {
        queries.push(json!({
            "kind": "kernel_ops",
            "clamp": [cv, clo, chi],
            "add": [a, b],
            "sub": [a, b],
            "div": [a, b],
            "sat_add": [a, b, clo, chi],
            "sat_sub": [a, b, clo, chi],
            "detour_stack": dstack,
            "detour_addr": daddr,
            "nav_adj": nav_adj,
            "nav_start": 0b0001u64,
            "nav_steps": 3
        }));
    }

    // Part A2: Extended Issue #22 kernel primitives (`ret_addr`, `checked_mul`, `BitSet256`, `rat_u64_*`)
    type KernelExtCase = (u16, u16, u64, [i64; 4], [u64; 4], [u64; 4], [u64; 4], u32, [u64; 6]);
    let ext_cases: Vec<KernelExtCase> = vec![
        (
            255, 127, 0xFFFF_FFFF,
            [i64::MIN, -1, i64::MIN, i64::MAX],
            [0, 0, 0, 0], [1, 0, 0, 0], [0, 0, 0, 0], 256,
            [1, 3, 1, 2, 1, 3],
        ),
        (
            256, 0, 0x4285,
            [1_000_000, -1_000_000, -1_000_000_000_000, 1_000_000_000_000],
            [1, 1 << 3, 0, 1 << 63], [1, 1 << 3, 1 << 5, 1 << 63], [0, 0, 1 << 5, 0], 255,
            [1, 4, 1, 3, 1, 2],
        ),
        (
            42, 128, 0x7FFF,
            [i64::MAX, 2, -10, 10],
            [0xAA, 0, 0xFF, 0], [0x55, 0, 0xFF, 0], [0xFF, 0, 0, 0], 130,
            [1, 4, 3, 4, 1, 2],
        ),
        (
            0, 0, 0,
            [10, 20, 30, 10], // inverted lo > hi
            [0, 1 << 63, 0, 0], [0, 1 << 63, 0, 0], [0, 0, 0, 0], 127,
            [u64::MAX - 1, u64::MAX, u64::MAX, u64::MAX, 1, 1],
        ),
        (
            12, 99, 0x1234,
            [i64::MIN, 1, i64::MIN, i64::MAX],
            [0xF, 0, 0, 0], [0xF, 0, 1, 0], [0, 0, 0, 0], 64,
            [3, 4, 1, 4, 1, 2], // invalid lo > hi
        ),
        (
            7, 13, 0x038D,
            [-7, -9, 0, 100],
            [0, 0, 1, 0], [0, 0, 1, 0], [0, 0, 0, 0], 128,
            [1, 2, 1, 2, 1, 0], // zero denominator
        ),
    ];
    let ext_start = queries.len();
    for &(nid, sidx, raw_ret, mul, p, q, m, bs_idx, rat_iv) in &ext_cases {
        queries.push(json!({
            "kind": "kernel_extended",
            "node_id": nid,
            "stmt_idx": sidx,
            "raw_ret": raw_ret,
            "mul": mul,
            "bs_p": p,
            "bs_q": q,
            "bs_m": m,
            "bs_idx": bs_idx,
            "rat_iv": rat_iv
        }));
    }

    // Part B: Exact rational DTMC with a cycle (geometric series: p = 1/3 / (1 - 1/3) = 1/2!)
    // AND a `Prob0` unreachable branch (`unreachable_win`)!
    // Program:
    //   state 0 (step==0): 1 action `Roll` with 3 equal weighted branches (weight 1 each):
    //     - Retry -> stays at step==0 (prob 1/3)
    //     - Win   -> step==1 (prob 1/3)
    //     - Lose  -> step==2 (prob 1/3)
    //   Exact rational absorption probability of `Win` (`step==1`):
    //     x0 = (1/3)*x0 + (1/3)*1 + (1/3)*0  =>  (2/3)*x0 = 1/3  =>  x0 = 1/2!
    //   Exact rational absorption probability of `Impossible` (`step==3`): 0 (`Prob0`)!
    let dtmc_jaq = r#"
region R;
state {
    loc: region = R;
    outcome: int[0..3] = 0;
}
action Roll() {
    requires outcome == 0;
    modifies outcome;
    nondet {
        retry weight 1 => { outcome = 0; }
        win weight 1   => { outcome = 1; }
        lose weight 1  => { outcome = 2; }
    }
}
"#;
    let prog = compile_src(dtmc_jaq);
    let win_expr = IrExpr::Binary(
        jaquay_lang::BinaryOp::Eq,
        Box::new(IrExpr::Var(1)),
        Box::new(IrExpr::Const(Value::Int(1))),
    );
    let prob0_expr = IrExpr::Binary(
        jaquay_lang::BinaryOp::Eq,
        Box::new(IrExpr::Var(1)),
        Box::new(IrExpr::Const(Value::Int(3))),
    );
    let st_win = analyze_program_stats(
        &prog,
        StatsConfig {
            max_states: 1000,
            epsilon: 1e-10,
            max_iters: 100_000,
            policy: PolicyKind::Uniform,
        },
        Some(("outcome == 1", &win_expr)),
        None,
        &[],
    )
    .expect("stats win");
    let win_iv = st_win.target_summary.as_ref().unwrap().policy_prob;
    let (wlo_n, wlo_d) = f64_to_rat_1e12((win_iv.lo - 1e-11).max(0.0));
    let (whi_n, whi_d) = f64_to_rat_1e12((win_iv.hi + 1e-11).min(1.0));

    let st_zero = analyze_program_stats(
        &prog,
        StatsConfig {
            max_states: 1000,
            epsilon: 1e-10,
            max_iters: 100_000,
            policy: PolicyKind::Uniform,
        },
        Some(("outcome == 3", &prob0_expr)),
        None,
        &[],
    )
    .expect("stats prob0");
    let z_iv = st_zero.target_summary.as_ref().unwrap().policy_prob;
    let (zlo_n, zlo_d) = f64_to_rat_1e12(z_iv.lo);
    let (zhi_n, zhi_d) = f64_to_rat_1e12(z_iv.hi);

    // Also cross-check `audit_blindspots` on a Prob0 / exact-absorption program!
    let bs_rep = audit_blindspots(&prog, BlindspotConfig::default(), None, None).expect("blindspots");
    assert_eq!(bs_rep.states_explored, 3);

    // DTMC rows: state 0 -> [(0, 1/3), (1, 1/3), (2, 1/3)], states 1, 2, 3 terminal
    let dtmc_rows = json!([
        [[0, 1, 3], [1, 1, 3], [2, 1, 3]],
        [],
        [],
        []
    ]);
    let win_q_idx = queries.len();
    queries.push(json!({
        "kind": "dtmc_rat",
        "n": 4,
        "init": 0,
        "rows": dtmc_rows,
        "target": [false, true, false, false],
        "lo_num": wlo_n,
        "lo_den": wlo_d,
        "hi_num": whi_n,
        "hi_den": whi_d
    }));
    let zero_q_idx = queries.len();
    queries.push(json!({
        "kind": "dtmc_rat",
        "n": 4,
        "init": 0,
        "rows": dtmc_rows,
        "target": [false, false, false, true],
        "lo_num": zlo_n,
        "lo_den": zlo_d,
        "hi_num": zhi_n,
        "hi_den": zhi_d
    }));

    let Some(res) = run_lean_batch(&queries) else {
        return;
    };

    // Verify 100% exact parity on every `jaquay-kernel` boundary case!
    for (i, &(cv, clo, chi, a, b, dstack, daddr)) in kernel_cases.iter().enumerate() {
        let r = &res[i];
        assert_eq!(r["clamp"].as_i64(), Some(v1::clamp_i64(cv, clo, chi)));
        assert_eq!(r["add_safe"].as_bool(), Some(v1::checked_add_safe(a, b)));
        assert_eq!(r["sub_safe"].as_bool(), Some(v1::checked_sub_safe(a, b)));
        assert_eq!(r["div_safe"].as_bool(), Some(v1::checked_div_safe(a, b)));
        assert_eq!(
            r["sat_add"].as_i64(),
            Some(v1::sat_add_bounded(a, b, clo, chi))
        );
        assert_eq!(
            r["sat_sub"].as_i64(),
            Some(v1::sat_sub_bounded(a, b, clo, chi))
        );
        assert_eq!(r["detour_depth"].as_u64(), Some(v1::detour_depth(dstack)));
        assert_eq!(
            r["detour_pushed"].as_u64(),
            Some(v1::detour_push_packed(dstack, daddr))
        );
        assert_eq!(r["detour_top"].as_u64(), Some(v1::detour_top_packed(dstack)));
        assert_eq!(
            r["detour_popped"].as_u64(),
            Some(v1::detour_pop_packed(dstack))
        );
        // 3 steps of 0<->1<->2<->3 from 0b0001 reaches all 4 regions 0b1111 = 15
        assert_eq!(r["nav_reach"].as_u64(), Some(0b1111));
    }

    for (j, &(nid, sidx, raw_ret, mul, p, q, m, bs_idx, rat_iv)) in ext_cases.iter().enumerate() {
        let r = &res[ext_start + j];
        assert_eq!(r["ret_valid"].as_bool(), Some(v1::ret_addr_valid(nid, sidx)));
        assert_eq!(r["ret_enc"].as_u64(), Some(v1::encode_ret_addr_raw(nid, sidx)));
        assert_eq!(r["ret_dec_node"].as_u64(), Some(v1::decode_ret_addr_node(raw_ret) as u64));
        assert_eq!(r["ret_dec_stmt"].as_u64(), Some(v1::decode_ret_addr_stmt(raw_ret) as u64));
        assert_eq!(r["mul_safe"].as_bool(), Some(v1::checked_mul_safe(mul[0], mul[1])));
        assert_eq!(
            r["mul_in_bounds"].as_bool(),
            Some(v1::checked_mul_in_bounds(mul[0], mul[1], mul[2], mul[3]))
        );
        assert_eq!(
            r["add_in_bounds"].as_bool(),
            Some(v1::checked_add_in_bounds(mul[0], mul[1], mul[2], mul[3]))
        );
        assert_eq!(
            r["sub_in_bounds"].as_bool(),
            Some(v1::checked_sub_in_bounds(mul[0], mul[1], mul[2], mul[3]))
        );
        assert_eq!(r["bs_empty"].as_bool(), Some(v1::bitset256_is_empty(p[0], p[1], p[2], p[3])));
        assert_eq!(
            r["bs_contains"].as_bool(),
            Some(v1::bitset256_contains(p[0], p[1], p[2], p[3], bs_idx))
        );
        assert_eq!(
            r["bs_subset"].as_bool(),
            Some(v1::bitset256_subset(p[0], p[1], p[2], p[3], q[0], q[1], q[2], q[3]))
        );
        assert_eq!(
            r["bs_intersects"].as_bool(),
            Some(v1::bitset256_intersects(p[0], p[1], p[2], p[3], q[0], q[1], q[2], q[3]))
        );
        assert_eq!(
            r["bs_frame"].as_bool(),
            Some(v1::bitset256_frame_preserved(
                p[0], p[1], p[2], p[3], q[0], q[1], q[2], q[3], m[0], m[1], m[2], m[3]
            ))
        );
        assert_eq!(r["rat_in_unit"].as_bool(), Some(v1::rat_u64_in_unit(rat_iv[0], rat_iv[1])));
        assert_eq!(
            r["rat_le"].as_bool(),
            Some(v1::rat_u64_le(rat_iv[0], rat_iv[1], rat_iv[2], rat_iv[3]))
        );
        assert_eq!(
            r["rat_lt"].as_bool(),
            Some(v1::rat_u64_lt(rat_iv[0], rat_iv[1], rat_iv[2], rat_iv[3]))
        );
        assert_eq!(
            r["rat_eq"].as_bool(),
            Some(v1::rat_u64_eq(rat_iv[0], rat_iv[1], rat_iv[2], rat_iv[3]))
        );
        assert_eq!(
            r["rat_iv_valid"].as_bool(),
            Some(v1::rat_interval_valid_u64(rat_iv[0], rat_iv[1], rat_iv[2], rat_iv[3]))
        );
        assert_eq!(
            r["rat_ge_verdict"].as_u64(),
            Some(v1::rat_interval_ge_verdict_u64(
                rat_iv[0], rat_iv[1], rat_iv[2], rat_iv[3], rat_iv[4], rat_iv[5]
            ) as u64)
        );
        assert_eq!(
            r["rat_le_verdict"].as_u64(),
            Some(v1::rat_interval_le_verdict_u64(
                rat_iv[0], rat_iv[1], rat_iv[2], rat_iv[3], rat_iv[4], rat_iv[5]
            ) as u64)
        );
    }

    // Verify symbolic ROBBD signed `IntRange` arithmetic & clamping parity on negative bounds!
    let bv_jaq = r#"
region R;
state {
    loc: region = R;
    hp: int[-5..5] = -3;
}
action Heal() {
    requires hp < 5;
    modifies hp;
    hp +|= 4;
}
action Drain() {
    requires hp > -5;
    modifies hp;
    hp -|= 6;
}
invariant InRange: hp >= -5 && hp <= 5;
ctl CanReachMax: EF (hp == 5);
ctl CanReachMin: EF (hp == -5);
"#;
    let bv_prog = compile_src(bv_jaq);
    let bv_exp = check_program(&bv_prog, CheckConfig { max_states: 1000 });
    let bv_sym = check_program_symbolic(&bv_prog, SymbolicConfig::default())
        .expect("symbolic ROBBD check on negative IntRange");
    assert!(bv_exp.overall_pass && bv_sym.overall_pass);
    assert_eq!(bv_sym.reachable_states_exact, Some(bv_exp.states_explored as u128));

    // Verify Lean exact rational DTMC certificate & bracketing!
    let w = &res[win_q_idx];
    assert_eq!(w["cert_ok"].as_bool(), Some(true), "Lean checkDtmcCert failed: {w}");
    assert_eq!(w["exact_num"].as_i64(), Some(1));
    assert_eq!(w["exact_den"].as_u64(), Some(2));
    assert_eq!(w["interval_brackets"].as_bool(), Some(true));

    let z = &res[zero_q_idx];
    assert_eq!(z["cert_ok"].as_bool(), Some(true), "Lean Prob0 cert failed: {z}");
    assert_eq!(z["prob0"].as_bool(), Some(true));
    assert_eq!(z["exact_num"].as_i64(), Some(0));
    assert_eq!(z["interval_brackets"].as_bool(), Some(true));
    assert_eq!(z["zero_exact_ok"].as_bool(), Some(true));
}

// ===========================================================================
// ORACLE 7: Non-Vacuity / Mutation Falsification Suite (9 Corrupted Probes!)
// ===========================================================================

#[test]
fn oracle_7_mutation_non_vacuity_falsification_suite() {
    // M1: Deadlock state 1 with p=false, q=false; AX p at state 1 MUST be false (terminal stutters on itself),
    //     and EG !q at state 1 MUST be true (terminal stutters forever in !q).
    let m1_ax = json!({
        "kind": "ctl",
        "n": 2,
        "init": [true, false],
        "edges": [[0, 1]],
        "atoms": [[true, false]],
        "formula": { "op": "ax", "a": { "op": "atom", "id": 0 } }
    });
    // M2: Unfair lasso violating WF (action 1 enabled at EVERY cycle state 0 & 1, never taken in cycle!)
    let m2_wf_bad = json!({
        "kind": "fair_lasso",
        "n": 3,
        "init": [true, false, false],
        "edges": [[0, 0, 1], [1, 0, 0], [0, 1, 2], [1, 1, 2]],
        "fairness": [{ "kind": "weak", "acts": [1] }],
        "prop": "eventually",
        "q": [false, false, true],
        "stem": [],
        "cycle": [[0, 0], [1, 0]]
    });
    // M3: Unfair lasso violating SF (action 1 enabled at state 0, disabled at state 1, never taken in cycle!)
    let m3_sf_bad = json!({
        "kind": "fair_lasso",
        "n": 3,
        "init": [true, false, false],
        "edges": [[0, 0, 1], [1, 0, 0], [0, 1, 2]],
        "fairness": [{ "kind": "strong", "acts": [1] }],
        "prop": "eventually",
        "q": [false, false, true],
        "stem": [],
        "cycle": [[0, 0], [1, 0]]
    });
    // M4: Unclosed lasso cycle (edge 1 -> 2 does NOT close back to entry 0!)
    let m4_unclosed = json!({
        "kind": "fair_lasso",
        "n": 3,
        "init": [true, false, false],
        "edges": [[0, 0, 1], [1, 0, 2]],
        "fairness": [],
        "prop": "eventually",
        "q": [false, false, false],
        "stem": [],
        "cycle": [[0, 0], [1, 0]]
    });
    // M5: Fake deadlock stem whose end_state (1) STILL has an outgoing edge 1 -> 2!
    let m5_fake_deadlock = json!({
        "kind": "deadlock_stem",
        "n": 3,
        "init": [true, false, false],
        "edges": [[0, 0, 1], [1, 0, 2]],
        "q": [false, false, true],
        "stem": [[0, 0]],
        "end_state": 1
    });
    // M6: Broken compositional zone (Zone A state 1 is a reachable dead-end that cannot reach exit state 0!)
    let m6_comp_softlock = json!({
        "kind": "composition",
        "n1": 2,
        "init1": [true, false],
        "edges1": [[0, 1]],
        "exit1": [true, false],
        "inv1": [true, true],
        "n2": 1,
        "init2": [true],
        "edges2": [],
        "ended2": [true],
        "goal2": [true],
        "inv2": [true],
        "bridge": [0, 0]
    });
    // M7: Non-bisimilar quotient map merging state 0 (has step to 2) with state 1 (deadlock!) -> violates hLift!
    let m7_bad_bisim = json!({
        "kind": "quotient_bisim",
        "n": 3,
        "init": [true, false, false],
        "edges": [[0, 2]],
        "canon": [0, 0, 2],
        "pred": [true, true, true],
        "ended": [false, false, true],
        "goal": [false, false, true]
    });
    // M8a: Corrupted probability interval missing exact `1/2` by `1e-9`!
    // M8b: Corrupted `Prob0` interval with inflated upper bound `1e-9` (like the old blindspots.rs bug!)
    let dtmc_rows = json!([
        [[0, 1, 3], [1, 1, 3], [2, 1, 3]],
        [],
        [],
        []
    ]);
    let m8a_bad_bracket = json!({
        "kind": "dtmc_rat",
        "n": 4,
        "init": 0,
        "rows": dtmc_rows,
        "target": [false, true, false, false],
        "lo_num": 500_000_001i64,
        "lo_den": 1_000_000_000u64,
        "hi_num": 500_000_002i64,
        "hi_den": 1_000_000_000u64
    });
    let m8b_bad_prob0 = json!({
        "kind": "dtmc_rat",
        "n": 4,
        "init": 0,
        "rows": dtmc_rows,
        "target": [false, false, false, true],
        "lo_num": 0,
        "lo_den": 1,
        "hi_num": 1,
        "hi_den": 1_000_000_000u64
    });

    let Some(res) = run_lean_batch(&[
        m1_ax,
        m2_wf_bad,
        m3_sf_bad,
        m4_unclosed,
        m5_fake_deadlock,
        m6_comp_softlock,
        m7_bad_bisim,
        m8a_bad_bracket,
        m8b_bad_prob0,
    ]) else {
        return;
    };

    // Assert Lean CAUGHT EVERY SINGLE MUTATION!
    // M1: AX p at state 0 is false (succ 1 has p=false), AX p at deadlock 1 is false (stutters on p=false)
    assert_eq!(json_bool_vec(&res[0]["sat"]), vec![false, false]);
    // M2: WF violation rejected
    assert_eq!(res[1]["valid_lasso"].as_bool(), Some(false));
    assert_eq!(res[1]["valid_refutation"].as_bool(), Some(false));
    // M3: SF violation rejected
    assert_eq!(res[2]["valid_lasso"].as_bool(), Some(false));
    assert_eq!(res[2]["valid_refutation"].as_bool(), Some(false));
    // M4: Unclosed cycle rejected
    assert_eq!(res[3]["valid_lasso"].as_bool(), Some(false));
    // M5: Fake deadlock stem rejected
    assert_eq!(res[4]["valid_refutation"].as_bool(), Some(false));
    // M6: Intra-zone softlock rejected
    assert_eq!(res[5]["all_reach1_can_exit"].as_bool(), Some(false));
    assert_eq!(res[5]["comp_no_softlock"].as_bool(), Some(false));
    assert_eq!(res[5]["mono_no_softlock"].as_bool(), Some(false));
    // M7: Broken quotient bisimulation rejected
    assert_eq!(res[6]["lift_ok"].as_bool(), Some(false));
    // M8a: Mis-bracketed rational interval rejected
    assert_eq!(res[7]["cert_ok"].as_bool(), Some(true));
    assert_eq!(res[7]["interval_brackets"].as_bool(), Some(false));
    // M8b: Inflated Prob0 upper bound rejected!
    assert_eq!(res[8]["cert_ok"].as_bool(), Some(true));
    assert_eq!(res[8]["prob0"].as_bool(), Some(true));
    assert_eq!(res[8]["zero_exact_ok"].as_bool(), Some(false));

    // M9: Fail-closed malformed input (out-of-bounds state index / zero denominator) -> non-zero exit & ok=false!
    let (ok_oob, parsed_oob) = run_lean_batch_raw(&[json!({
        "kind": "ctl",
        "n": 2,
        "init": [true, false],
        "edges": [[0, 99]],
        "atoms": [[true, false]],
        "formula": { "op": "atom", "id": 0 }
    })])
    .unwrap();
    assert!(!ok_oob && parsed_oob["ok"].as_bool() == Some(false));

    let (ok_zden, parsed_zden) = run_lean_batch_raw(&[json!({
        "kind": "dtmc_rat",
        "n": 1,
        "init": 0,
        "rows": [[]],
        "target": [true],
        "lo_num": 1,
        "lo_den": 0,
        "hi_num": 1,
        "hi_den": 1
    })])
    .unwrap();
    assert!(!ok_zden && parsed_zden["ok"].as_bool() == Some(false));
}
