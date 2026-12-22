//! Severe differential verification for Issue #3:
//! Symbolic ROBDD CTL support for pure-choice Yarn nodes (`<<detour>>`, `<<once>>`, `visited`,
//! `visit_count`, `at_node`, `in_dialogue`, `old(var)` in `ensures:`) and partial symbolic mode
//! alongside `temporal` LTL properties.

use jaquay_checker::{
    CheckConfig, StateGraph, SymbolicConfig, Verdict, check_program, check_program_symbolic,
};
use jaquay_ir::{DialogueInstr, IrExpr, compile_program};
use jaquay_lang::parse_program;
use std::collections::{BTreeSet, HashSet};
use std::path::PathBuf;

fn repo_root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .unwrap()
        .parent()
        .unwrap()
        .to_path_buf()
}

fn compile_file(rel: &str) -> jaquay_ir::CompiledProgram {
    let path = repo_root().join(rel);
    let src = std::fs::read_to_string(&path).expect("read example file");
    let ast = parse_program(&src).expect("parse ok");
    compile_program(&ast).expect("compile ok")
}

fn compile_str(src: &str) -> jaquay_ir::CompiledProgram {
    let ast = parse_program(src).expect("parse ok");
    compile_program(&ast).expect("compile ok")
}

/// Computes the exact number of distinct reachable states in explicit BFS modulo unobserved
/// `DialogueCursor.entry_vars` (variables never referenced by `old(var)` in any dialogue node or
/// `ensures:` contract — a sound bisimulation quotient used by ROBBD).
fn projected_explicit_state_count(prog: &jaquay_ir::CompiledProgram) -> usize {
    let mut old_vars = BTreeSet::new();
    let collect = |e: &IrExpr, out: &mut BTreeSet<u16>| {
        e.visit_preorder(|n| {
            if let IrExpr::OldVar(id) = n {
                out.insert(*id);
            }
        });
    };
    for node in &prog.nodes {
        if let Some(ens) = &node.ensures {
            collect(ens, &mut old_vars);
        }
        for instr in &node.instrs {
            match instr {
                DialogueInstr::Line { interpolations, .. } => {
                    for ie in interpolations {
                        collect(ie, &mut old_vars);
                    }
                }
                DialogueInstr::Set { expr, .. }
                | DialogueInstr::JumpIfFalse { cond: expr, .. }
                | DialogueInstr::Assert(expr)
                | DialogueInstr::Assume(expr) => collect(expr, &mut old_vars),
                DialogueInstr::SetIndex { key, expr, .. } => {
                    collect(key, &mut old_vars);
                    collect(expr, &mut old_vars);
                }
                DialogueInstr::DoActionWith { args, .. } => {
                    for a in args {
                        collect(a, &mut old_vars);
                    }
                }
                DialogueInstr::Choice { options } => {
                    for opt in options {
                        if let Some(c) = &opt.cond {
                            collect(c, &mut old_vars);
                        }
                    }
                }
                _ => {}
            }
        }
    }
    let old_list: Vec<u16> = old_vars.into_iter().collect();
    let graph = StateGraph::explore(prog, CheckConfig { max_states: 100_000 });
    assert!(!graph.truncated);
    let mut unique = HashSet::new();
    for st in &graph.states {
        let dlg_key = st.dialogue.as_ref().map(|d| {
            let obs: Vec<_> = old_list.iter().map(|&vid| d.entry_vars[vid as usize]).collect();
            (d.node_id, d.pc, d.detour_stack, d.entry_node, obs)
        });
        unique.insert((
            st.vars.clone(),
            st.visited_nodes,
            st.once_choices,
            st.visit_counts.clone(),
            dlg_key,
        ));
    }
    unique.len()
}

fn assert_symbolic_matches_explicit(rel: &str, expect_ltl_unsupported: usize) {
    let prog = compile_file(rel);
    let exp = check_program(&prog, CheckConfig { max_states: 100_000 });
    assert!(!exp.truncated, "{rel} explicit BFS must not truncate");

    let sym = check_program_symbolic(&prog, SymbolicConfig::default())
        .unwrap_or_else(|e| panic!("{rel} symbolic check failed unexpectedly: {e}"));

    let expected_projected = projected_explicit_state_count(&prog);
    assert_eq!(
        sym.reachable_states_exact,
        Some(expected_projected as u128),
        "{rel}: symbolic reachable state count must match bisimulation-projected explicit BFS bit-for-bit"
    );
    assert_eq!(
        sym.runtime_errors.is_empty(),
        exp.runtime_errors.is_empty(),
        "{rel}: runtime error detection mismatch"
    );

    let mut ltl_unsupported = 0usize;
    assert_eq!(sym.properties.len(), exp.properties.len());
    for (ep, sp) in exp.properties.iter().zip(sym.properties.iter()) {
        assert_eq!(ep.name, sp.name);
        if sp.verdict == Verdict::UnsupportedInSymbolic {
            assert_eq!(
                sp.kind, "temporal",
                "{rel}: only temporal LTL should be UnsupportedInSymbolic, got {}",
                sp.name
            );
            ltl_unsupported += 1;
            continue;
        }
        assert_eq!(
            sp.verdict, ep.verdict,
            "{rel}: symbolic verdict ({:?}) disagreed with explicit ({:?}) on '{}' ({})",
            sp.verdict, ep.verdict, ep.name, ep.kind
        );
        if sp.verdict == Verdict::Fail || (sp.kind == "reachable" && sp.verdict == Verdict::Pass) {
            assert!(
                sp.trace_replayed,
                "{rel}: trace for '{}' must replay cleanly via jaquay_ir::replay_trace_from: {sp:#?}",
                sp.name
            );
            assert!(!sp.trace.is_empty(), "{rel}: expected non-empty trace for '{}'", sp.name);
        }
    }
    assert_eq!(
        ltl_unsupported, expect_ltl_unsupported,
        "{rel}: unexpected count of UnsupportedInSymbolic LTL receipts"
    );
    if expect_ltl_unsupported > 0 {
        assert!(
            !sym.overall_pass,
            "{rel}: overall_pass must be false when LTL properties are unverified in symbolic mode"
        );
    }
}

#[test]
fn symbolic_matches_explicit_on_dungeon_with_detours_old_ensures_and_fair_ltl() {
    assert_symbolic_matches_explicit("examples/mini_jaquays/dungeon.jaq", 1);
}

#[test]
fn symbolic_catches_softlock_with_replayed_trace_on_dungeon_softlock_bug() {
    assert_symbolic_matches_explicit("examples/mini_jaquays/dungeon_softlock_bug.jaq", 0);
}

#[test]
fn symbolic_matches_explicit_on_clockwork_tower_nested_detours_and_ltl() {
    assert_symbolic_matches_explicit("examples/clockwork_tower/tower.jaq", 1);
}

#[test]
fn symbolic_catches_softlock_on_clockwork_tower_bug() {
    assert_symbolic_matches_explicit("examples/clockwork_tower/tower_softlock_bug.jaq", 1);
}

#[test]
fn symbolic_dialogue_handles_multi_turn_detour_visit_count_at_node_and_contract_errors() {
    // 1. Clean multi-turn dialogue with nested detour, visit_count, at_node, and old(gold) ensures.
    let clean = compile_str(
        r#"
        region Plaza;
        state {
            loc: region = Plaza;
            gold: int[0..10] = 5;
            reputation: int[0..3] = 0;
            quest_done: bool = false;
        }
        title: Broker
        location: Plaza
        requires: !quest_done
        ensures: gold <= old(gold)
        modifies: gold, reputation, quest_done
        ---
        Broker: Welcome back.
        -> Consult records <<if visit_count(ArchiveNote) < 2>>
            <<detour ArchiveNote>>
            Broker: Useful, wasn't it?
            -> Pay fee <<if gold >= 2>> <<once>>
                <<set gold -= 2>>
                <<set reputation += 1>>
            -> Decline
                Broker: Suit yourself.
        -> Direct bribe <<if gold >= 2 && reputation == 0>> <<once>>
            <<set gold -= 2>>
            <<set reputation += 1>>
        -> Close deal <<if reputation >= 1>>
            <<set quest_done = true>>
        -> Leave
            <<stop>>
        ===

        title: ArchiveNote
        modifies:
        ---
        Clerk: Filing verified.
        <<return>>
        ===

        invariant GoldNonNeg: gold >= 0 && gold <= 5;
        reachable CanPauseAtBroker: at_node(Broker);
        reachable CanVisitArchiveTwice: visit_count(ArchiveNote) == 2;
        no_softlock AlwaysWinnable: AG (!quest_done => EF quest_done);
        ctl InDialogueMatchesAtNode: AG (in_dialogue => at_node(Broker));
    "#,
    );
    let exp = check_program(&clean, CheckConfig::default());
    let sym = check_program_symbolic(&clean, SymbolicConfig::default()).expect("symbolic ok");
    assert_eq!(sym.reachable_states_exact, Some(exp.states_explored as u128));
    assert!(exp.overall_pass);
    assert!(sym.overall_pass);
    for (ep, sp) in exp.properties.iter().zip(sym.properties.iter()) {
        assert_eq!(sp.verdict, ep.verdict, "mismatch on {}", ep.name);
        if sp.kind == "reachable" {
            assert!(sp.trace_replayed);
        }
    }

    // 2. Buggy `ensures: gold <= old(gold)` violation across a Choice pause MUST be caught by ROBBD!
    let ensures_bug = compile_str(
        r#"
        region Plaza;
        state {
            loc: region = Plaza;
            gold: int[0..10] = 5;
        }
        title: ShadyMerchant
        location: Plaza
        ensures: gold <= old(gold)
        modifies: gold
        ---
        Merchant: Deal?
        -> Take bribe
            <<set gold += 1>>
        -> Refuse
            Merchant: Fine.
        ===
        invariant Ok: gold <= 10;
    "#,
    );
    let exp_b = check_program(&ensures_bug, CheckConfig::default());
    let sym_b = check_program_symbolic(&ensures_bug, SymbolicConfig::default()).expect("symbolic ok");
    assert!(!exp_b.runtime_errors.is_empty());
    assert!(
        !sym_b.runtime_errors.is_empty(),
        "ROBBD must catch `ensures: gold <= old(gold)` violation across Choice pause"
    );
    assert!(sym_b.runtime_errors[0].trace_replayed);
}

#[test]
fn dialogue_assume_prunes_false_branches_in_explicit_and_symbolic_and_never_panics_at_runtime() {
    // 1. State-dependent `<<assume>>` in dialogue prunes false branches identically in
    //    explicit BFS and symbolic ROBBD, and is tracked in CheckReport + CertificateBundle.
    let prog = compile_str(
        r#"
        region Plaza;
        state {
            loc: region = Plaza;
            x: int[0..2] = 0;
            bad_reached: bool = false;
            good_reached: bool = false;
        }
        action Bump() {
            requires x < 2;
            modifies x;
            x = x + 1;
        }
        title: Gate
        location: Plaza
        modifies: bad_reached, good_reached
        ---
        -> Check impossible branch
            <<assume x == 2>>
            <<set good_reached = true>>
            <<assume x == 0>>
            <<set bad_reached = true>>
        -> Take normal branch
            <<assume x >= 1>>
            <<set good_reached = true>>
        ===
        invariant BadBranchPruned: !bad_reached;
        reachable GoodBranchLive: good_reached;
    "#,
    );
    let exp = check_program(&prog, CheckConfig::default());
    let sym = check_program_symbolic(&prog, SymbolicConfig::default()).expect("symbolic ok");
    assert_eq!(sym.reachable_states_exact, Some(exp.states_explored as u128));
    assert!(exp.overall_pass, "explicit should pass: {exp:#?}");
    assert!(sym.overall_pass, "symbolic should pass: {sym:#?}");
    assert!(!exp.assumptions.is_empty());
    assert_eq!(exp.assumptions, sym.assumptions);
    for (ep, sp) in exp.properties.iter().zip(sym.properties.iter()) {
        assert_eq!(sp.verdict, ep.verdict, "mismatch on {}", ep.name);
    }
    let cert_bundle =
        jaquay_checker::emit_check_certificates(&prog, jaquay_checker::CheckOptions::default())
            .expect("emit check certs with dialogue assume");
    assert_eq!(cert_bundle.assumptions, prog.assumptions);

    // 2. Evaluation error inside `<<assume>>` (division by zero) raises a runtime violation
    //    in both explicit and symbolic engines rather than silently pruning.
    let div0_prog = compile_str(
        r#"
        region Plaza;
        state {
            loc: region = Plaza;
            d: int[0..1] = 0;
            flag: bool = false;
        }
        title: DivZeroAssume
        location: Plaza
        modifies: flag
        ---
        <<assume (1 / d) == 1>>
        <<set flag = true>>
        ===
        invariant Ok: !flag || flag;
    "#,
    );
    let exp_err = check_program(&div0_prog, CheckConfig::default());
    let sym_err =
        check_program_symbolic(&div0_prog, SymbolicConfig::default()).expect("symbolic ok");
    assert!(
        !exp_err.runtime_errors.is_empty(),
        "explicit must report div-by-zero inside dialogue <<assume>>"
    );
    assert!(
        !sym_err.runtime_errors.is_empty(),
        "symbolic ROBBD must report div-by-zero inside dialogue <<assume>>"
    );

    // 3. Direct runtime `advance_dialogue_to_pause` on a violated `<<assume>>` returns
    //    a RuntimeViolation instead of panicking on an empty branch vector.
    let pruned_prog = compile_str(
        r#"
        region Plaza;
        state {
            loc: region = Plaza;
            ok: bool = false;
        }
        title: PrunedDirect
        location: Plaza
        modifies: ok
        ---
        <<assume ok>>
        <<set ok = true>>
        ===
    "#,
    );
    let mut st = pruned_prog.initial_state();
    st.dialogue = Some(jaquay_ir::DialogueCursor {
        node_id: 0,
        pc: 0,
        detour_stack: 0,
        entry_node: 0,
        entry_vars: st.vars.clone(),
        entry_measure: None,
        saved_measures: Vec::new(),
    });
    let (_st2, _ev, _lines, viol) = jaquay_ir::advance_dialogue_to_pause(&pruned_prog, st);
    assert!(
        viol.is_some(),
        "advance_dialogue_to_pause must fail closed with RuntimeViolation when <<assume>> is false"
    );
}
