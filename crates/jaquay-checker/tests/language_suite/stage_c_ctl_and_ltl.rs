use jaquay_checker::ltl_gba::{GbaCheckResult, check_ltl_formula_gba, eval_ltl_on_lasso};
use jaquay_checker::{
    CheckConfig, CheckOptions, StateGraph, SymbolicConfig, Verdict, check_program,
    check_program_symbolic, check_program_with_options,
};
use jaquay_ir::{
    CompiledProgram, EvalCtx, IrLtlFormula, IrLtlProp, IrProperty, WorldState, compile_program,
    eval_bool, replay_trace_from,
};
use jaquay_lang::parse_program;
use proptest::prelude::*;

fn compile_src(src: &str) -> CompiledProgram {
    let ast = parse_program(src).expect("parse failed");
    compile_program(&ast).expect("compile failed")
}

/// Replay a GBA counterexample lasso via the independent kernel step semantics and verify
/// BOTH concrete trace validity AND that `eval_ltl_on_lasso` returns `false` (Hard-Core I-Q4).
fn assert_gba_lasso_refutes(
    prog: &CompiledProgram,
    root_state: &WorldState,
    stem_labels: &[jaquay_ir::TransitionLabel],
    cycle_labels: &[jaquay_ir::TransitionLabel],
    formula: &IrLtlFormula,
) {
    let mut full_labels = stem_labels.to_vec();
    full_labels.extend(cycle_labels.iter().cloned());
    // Verify full replay in one shot AND step-by-step to collect exact intermediate states.
    replay_trace_from(prog, root_state, &full_labels)
        .expect("GBA counterexample lasso must replay cleanly under kernel semantics");
    let mut states = Vec::with_capacity(1 + full_labels.len());
    let mut cur = root_state.clone();
    states.push(cur.clone());
    for lbl in &full_labels {
        let (next, viol) = replay_trace_from(prog, &cur, std::slice::from_ref(lbl))
            .expect("single lasso step must replay cleanly");
        assert!(viol.is_none(), "unexpected runtime violation on lasso step: {viol:?}");
        cur = next;
        states.push(cur.clone());
    }
    // `states` has length `1 + stem_labels.len() + cycle_labels.len()`:
    //   states[0..=stem_labels.len()] are the stem states ending at `entry`,
    //   states[stem_labels.len()..states.len() - 1] are the cycle states (wrapping back to entry).
    let entry_idx = stem_labels.len();
    let (stem_states, cycle_states) = if cycle_labels.is_empty() {
        // Terminal stutter: stem is states[0..entry_idx], cycle is [states[entry_idx]].
        (&states[..entry_idx], &states[entry_idx..=entry_idx])
    } else {
        assert_eq!(
            states[entry_idx],
            states[states.len() - 1],
            "GBA lasso cycle must close back to its entry state"
        );
        (&states[..entry_idx], &states[entry_idx..states.len() - 1])
    };
    let holds = eval_ltl_on_lasso(prog, stem_states, cycle_states, formula);
    assert!(
        !holds,
        "independent fixed-point lasso oracle MUST evaluate counterexample to false"
    );
}

#[test]
fn ctl_ex_ax_ew_aw_er_ar_match_between_explicit_and_symbolic() {
    let src = r#"
    state {
        s: int[0..3] = 0;
    }
    action Go1() { requires s == 0; modifies s; s = 1; }
    action Go2() { requires s == 0; modifies s; s = 2; }
    action To3() { requires s == 1; modifies s; s = 3; }
    action Loop2() { requires s == 2; modifies s; s = 2; }

    // From s=0: successors are {1, 2}.
    ctl ExOne: EX (s == 1);
    ctl ExTwo: EX (s == 2);
    ctl AxGtZero: AX (s > 0);
    ctl AxNotThree: AX (s != 3);
    ctl ExThreeFails: EX (s == 3);
    ctl AxOneFails: AX (s == 1);

    // Terminal state s=3 stutters on itself: AG((s == 3) => (EX (s == 3) && AX (s == 3))).
    ctl TerminalStutters: AG ((s == 3) => (EX (s == 3) && AX (s == 3)));

    // Weak until: from s=0, path 0->2->2->... keeps s != 3 forever (so EW(s != 3, s == 99) holds),
    // whereas AW(s < 3, s == 3) holds on all paths (either stays <3 forever via 2, or reaches 3 via 1).
    ctl EwHolds: E [ (s != 3) W (s == 3) ];
    ctl EwStaysForever: E [ (s != 3) W (s == 1 && s == 2) ];
    ctl AwHolds: A [ (s < 3) W (s == 3) ];
    ctl AwFails: A [ (s != 2) W (s == 3) ];

    // Release: A[p R q]: q holds up to and including first p, or forever.
    // On all paths from 0: s <= 2 holds until s == 1 releases it (at s==1, s<=2 holds, then s==3 is ok!).
    ctl ArHolds: A [ (s == 1) R (s <= 2) ];
    // Fails on path 0->1->3 because s==2 never held before s==3 violated s<=2.
    ctl ArFails: A [ (s == 2) R (s <= 2) ];
    // ER: there is a path (0->2->2->...) where s <= 2 holds forever!
    ctl ErHolds: E [ (s == 3) R (s <= 2) ];
    // ER fails: no path keeps s == 0 forever without s == 3 releasing it first.
    ctl ErFails: E [ (s == 3) R (s == 0) ];
    "#;

    let prog = compile_src(src);
    let exp = check_program(&prog, CheckConfig::default());
    let sym = check_program_symbolic(&prog, SymbolicConfig::default())
        .expect("symbolic ROBBD must support all Stage C CTL operators");

    let expected = [
        ("ExOne", true),
        ("ExTwo", true),
        ("AxGtZero", true),
        ("AxNotThree", true),
        ("ExThreeFails", false),
        ("AxOneFails", false),
        ("TerminalStutters", true),
        ("EwHolds", true),
        ("EwStaysForever", true),
        ("AwHolds", true),
        ("AwFails", false),
        ("ArHolds", true),
        ("ArFails", false),
        ("ErHolds", true),
        ("ErFails", false),
    ];

    for (name, want_pass) in expected {
        let ep = exp
            .properties
            .iter()
            .find(|p| p.name == name)
            .unwrap_or_else(|| panic!("missing explicit {name}"));
        let sp = sym
            .properties
            .iter()
            .find(|p| p.name == name)
            .unwrap_or_else(|| panic!("missing symbolic {name}"));
        let exp_pass = matches!(ep.verdict, Verdict::Pass);
        let sym_pass = matches!(sp.verdict, Verdict::Pass);
        assert_eq!(exp_pass, want_pass, "explicit mismatch on {name}: {ep:?}");
        assert_eq!(sym_pass, want_pass, "symbolic mismatch on {name}: {sp:?}");
    }
}

#[test]
fn nested_ltl_recurrence_persistence_next_release_and_fairness() {
    // Model with a loop 0 <-> 1 plus an optional exit to absorbing state 2, and a strong-fairness
    // toggle where `Serve` is only enabled at s == 1.
    let src = r#"
    state {
        s: int[0..2] = 0;
        served: bool = false;
    }
    action Tick() {
        requires s == 0;
        modifies s;
        s = 1;
    }
    action Tock() {
        requires s == 1;
        modifies s, served;
        s = 0;
        served = false;
    }
    action Serve() {
        requires s == 1 && !served;
        modifies served;
        served = true;
    }

    // Without fairness, []<> (s == 1) can fail? No, at s==0 only Tick is enabled, at s==1 Tock or Serve.
    // Wait: at s==1, Serve sets served=true, then Tock sets s=0. So s==1 IS visited infinitely often!
    temporal AlwaysEventuallyOne: []<> (s == 1);

    // Without SF(Serve), loop 0 -> 1 -> 0 never calls Serve -> []<> served FAILS.
    temporal RecurrenceServedNoFair: []<> served;

    // With WF(Serve), Serve is NOT continuously enabled (disabled at s==0!), so []<> served STILL FAILS!
    temporal RecurrenceServedWeakFair:
        weak_fair(Serve) =>
        always eventually served;

    // With SF(Serve), Serve is enabled infinitely often (whenever s==1), so []<> served PASSES!
    temporal RecurrenceServedStrongFair:
        strong_fair(Serve) =>
        always eventually served;

    // Persistence <>[] (s == 1) fails because Tock is always available at s == 1 (and Serve leaves s==1 once).
    temporal PersistenceOneFails: <>[] (s == 1);

    // Next-step properties: from s==0, next state MUST have s==1.
    temporal NextOneHolds: next (s == 1);
    temporal NextZeroFails: X (s == 0);
    temporal AlwaysZeroImpliesNextOne: always ((s == 0) => next (s == 1));

    // Release: (served) release (s < 2) holds because s < 2 is always true.
    temporal ReleaseHolds: served release (s < 2);
    // Nested implication + until: whenever s == 0, s <= 1 until s == 1.
    temporal NestedUntilHolds: always ((s == 0) => ((s <= 1) until (s == 1)));
    "#;

    let prog = compile_src(src);
    let rep = check_program(&prog, CheckConfig::default());
    let graph = StateGraph::explore(&prog, CheckConfig::default());

    let expected = [
        ("AlwaysEventuallyOne", true),
        ("RecurrenceServedNoFair", false),
        ("RecurrenceServedWeakFair", false),
        ("RecurrenceServedStrongFair", true),
        ("PersistenceOneFails", false),
        ("NextOneHolds", true),
        ("NextZeroFails", false),
        ("AlwaysZeroImpliesNextOne", true),
        ("ReleaseHolds", true),
        ("NestedUntilHolds", true),
    ];

    for (name, want_pass) in expected {
        let p = rep
            .properties
            .iter()
            .find(|r| r.name == name)
            .unwrap_or_else(|| panic!("missing property {name}"));
        assert_eq!(
            matches!(p.verdict, Verdict::Pass),
            want_pass,
            "property {name} mismatch: {p:?}"
        );
        if !want_pass {
            assert!(
                p.trace_replayed,
                "counterexample for {name} must replay cleanly under kernel semantics"
            );
            // Also independently run GBA and verify via `eval_ltl_on_lasso`!
            let prop_ir = prog
                .properties
                .iter()
                .find_map(|pr| match pr {
                    IrProperty::Temporal {
                        name: n,
                        fairness,
                        prop: IrLtlProp::Formula(f),
                    } if n == name => Some((fairness, f)),
                    _ => None,
                })
                .expect("expected nested IrLtlProp::Formula");
            let eval_atom = |e: &jaquay_ir::IrExpr| -> Vec<bool> {
                graph
                    .states
                    .iter()
                    .map(|st| eval_bool(e, EvalCtx::new(&prog, st)).unwrap_or(false))
                    .collect()
            };
            match check_ltl_formula_gba(&prog, &graph, prop_ir.1, prop_ir.0, eval_atom) {
                GbaCheckResult::Counterexample {
                    root_sid,
                    stem_labels,
                    cycle_labels,
                    ..
                } => {
                    assert_gba_lasso_refutes(
                        &prog,
                        &graph.states[root_sid],
                        &stem_labels,
                        &cycle_labels,
                        prop_ir.1,
                    );
                }
                _ => panic!("expected GBA counterexample for {name}"),
            }
        }
    }
}

#[test]
fn por_disables_reduction_for_next_step_ctl_and_ltl() {
    // Two independent actions: IncA (modifies a) and IncB (modifies b).
    // If POR reduced from (a=0, b=0) to only IncB, then `EX (a == 1)` or `next (b == 1)`
    // would produce WRONG answers! POR must detect EX/AX/Next and preserve exact verdicts.
    let src = r#"
    state {
        a: int[0..1] = 0;
        b: int[0..1] = 0;
    }
    action IncA() { requires a == 0; modifies a; a = 1; }
    action IncB() { requires b == 0; modifies b; b = 1; }

    ctl ExA: EX (a == 1);
    ctl ExB: EX (b == 1);
    ctl AxBFails: AX (b == 1);
    temporal NextBFails: next (b == 1);
    temporal NextAorB: next (a == 1 || b == 1);
    "#;

    let prog = compile_src(src);
    let full = check_program_with_options(
        &prog,
        CheckOptions {
            use_por: false,
            ..Default::default()
        },
    );
    let por = check_program_with_options(
        &prog,
        CheckOptions {
            use_por: true,
            ..Default::default()
        },
    );
    assert_eq!(full.properties.len(), por.properties.len());
    for (fp, pp) in full.properties.iter().zip(por.properties.iter()) {
        assert_eq!(
            fp.verdict, pp.verdict,
            "POR must match full BFS on next-step property {}",
            fp.name
        );
    }
    assert!(matches!(por.properties[0].verdict, Verdict::Pass));
    assert!(matches!(por.properties[1].verdict, Verdict::Pass));
    assert!(matches!(por.properties[2].verdict, Verdict::Fail));
    assert!(matches!(por.properties[3].verdict, Verdict::Fail));
    assert!(matches!(por.properties[4].verdict, Verdict::Pass));
}

#[test]
fn terminal_stutter_persistence_and_next_semantics() {
    // Absorbing terminal state s == 1: has no outgoing actions, so stutters forever.
    let src = r#"
    state {
        s: int[0..1] = 0;
    }
    action Finish() { requires s == 0; modifies s; s = 1; }

    temporal PersistsAtOne: <>[] (s == 1);
    temporal RecurrenceAtOne: []<> (s == 1);
    temporal NextOne: next (s == 1);
    temporal NextNextOne: next (next (s == 1));
    "#;
    let prog = compile_src(src);
    let rep = check_program(&prog, CheckConfig::default());
    assert!(rep.overall_pass, "terminal stutter properties should pass: {rep:?}");
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(48))]

    /// Differential oracle #1: Random 4-state transition graphs comparing explicit BFS vs symbolic
    /// ROBBD across ALL Stage C CTL operators (`EX`, `AX`, `EW`, `AW`, `ER`, `AR`) plus algebraic
    /// dualities (`AX p <=> !EX !p`, `AR(p,q) <=> !EU(!p,!q)`, `ER(p,q) <=> !AU(!p,!q)`).
    #[test]
    fn proptest_ctl_explicit_vs_symbolic_and_dualities(
        // 16-bit adjacency mask for a 4-state graph (states 0..3)
        adj_mask in 0u16..=u16::MAX,
        // 4-bit predicate masks for P and Q
        p_mask in 0u8..16u8,
        q_mask in 0u8..16u8,
        // 4-bit non-empty initial root mask (1..15)
        init_mask in 1u8..16u8,
    ) {
        let mut init_vals = Vec::new();
        for s in 0..4u8 {
            if (init_mask >> s) & 1 != 0 {
                init_vals.push(s.to_string());
            }
        }
        let init_expr = if init_vals.len() == 1 {
            init_vals[0].clone()
        } else {
            format!("one_of {{ {} }}", init_vals.join(", "))
        };

        let mut actions = String::new();
        for u in 0..4usize {
            for v in 0..4usize {
                let bit = u * 4 + v;
                if (adj_mask >> bit) & 1 != 0 {
                    actions.push_str(&format!(
                        "action E_{u}_{v}() {{ requires s == {u}; modifies s; s = {v}; }}\n"
                    ));
                }
            }
        }
        let pred_expr = |mask: u8| -> String {
            let parts: Vec<String> = (0..4u8)
                .filter(|&i| (mask >> i) & 1 != 0)
                .map(|i| format!("s == {i}"))
                .collect();
            if parts.is_empty() {
                "false".into()
            } else {
                format!("({})", parts.join(" || "))
            }
        };
        let p = pred_expr(p_mask);
        let q = pred_expr(q_mask);

        let src = format!(
            r#"
            state {{ s: int[0..3] = {init_expr}; }}
            {actions}
            ctl C_EX: EX {p};
            ctl C_AX: AX {p};
            ctl C_AX_DUAL: !(EX !{p});
            ctl C_EW: E [ {p} W {q} ];
            ctl C_AW: A [ {p} W {q} ];
            ctl C_ER: E [ {p} R {q} ];
            ctl C_AR: A [ {p} R {q} ];
            ctl C_AR_DUAL: !(E [ (!{p}) U (!{q}) ]);
            ctl C_ER_DUAL: !(A [ (!{p}) U (!{q}) ]);
            ctl C_AW_DUAL: !(E [ (!{q}) U ((!{p}) && (!{q})) ]);
            "#
        );

        let prog = compile_src(&src);
        let exp = check_program(&prog, CheckConfig::default());
        let sym = check_program_symbolic(&prog, SymbolicConfig::default())
            .expect("symbolic ROBBD should succeed on 4-state model");

        for (ep, sp) in exp.properties.iter().zip(sym.properties.iter()) {
            prop_assert_eq!(
                &ep.verdict,
                &sp.verdict,
                "explicit vs symbolic mismatch on {} (adj={:#06x}, p={}, q={}, init={})",
                ep.name,
                adj_mask,
                p_mask,
                q_mask,
                init_mask
            );
        }
        // Check algebraic dualities on single-root models (note: for multi-root `init`,
        // `forall r in init, AX p` == `forall r in init, !EX !p` holds pointwise too!).
        let verdict = |name: &str| {
            matches!(
                exp.properties.iter().find(|r| r.name == name).unwrap().verdict,
                Verdict::Pass
            )
        };
        prop_assert_eq!(verdict("C_AX"), verdict("C_AX_DUAL"));
        prop_assert_eq!(verdict("C_AR"), verdict("C_AR_DUAL"));
        prop_assert_eq!(verdict("C_ER"), verdict("C_ER_DUAL"));
        prop_assert_eq!(verdict("C_AW"), verdict("C_AW_DUAL"));
    }

    /// Differential oracle #2: Random 4-state graphs with optional WF/SF fairness & multi-root init:
    /// 1. Cross-checks GPVW-GBA directly against the existing flat Tarjan/BFS temporal checker on
    ///    `Always`, `Eventually`, `LeadsTo`, `Until`, and `WeakUntil` — verdicts must match 100%!
    /// 2. Checks nested LTL formulas (`[]<> Q`, `<>[] P`, `X Q`, `P R Q`, `[](P => (P U Q))`) and
    ///    asserts EVERY counterexample lasso both replays under kernel semantics AND evaluates to
    ///    `false` under the independent fixed-point `eval_ltl_on_lasso` oracle (Hard-Core I-Q4)!
    #[test]
    fn proptest_gba_matches_flat_checker_and_lasso_oracle(
        adj_mask in 0u16..=u16::MAX,
        p_mask in 0u8..16u8,
        q_mask in 0u8..16u8,
        init_mask in 1u8..16u8,
        fair_mode in 0u8..3u8, // 0 = none, 1 = weak_fair(E_0_1), 2 = strong_fair(E_0_1)
    ) {
        let mut init_vals = Vec::new();
        for s in 0..4u8 {
            if (init_mask >> s) & 1 != 0 {
                init_vals.push(s.to_string());
            }
        }
        let init_expr = if init_vals.len() == 1 {
            init_vals[0].clone()
        } else {
            format!("one_of {{ {} }}", init_vals.join(", "))
        };

        let mut actions = String::new();
        let mut has_e01 = false;
        for u in 0..4usize {
            for v in 0..4usize {
                let bit = u * 4 + v;
                if (adj_mask >> bit) & 1 != 0 {
                    if u == 0 && v == 1 {
                        has_e01 = true;
                    }
                    actions.push_str(&format!(
                        "action E_{u}_{v}() {{ requires s == {u}; modifies s; s = {v}; }}\n"
                    ));
                }
            }
        }
        let fair_str = match (fair_mode, has_e01) {
            (1, true) => "weak_fair(E_0_1) => ",
            (2, true) => "strong_fair(E_0_1) => ",
            _ => "",
        };
        let pred_expr = |mask: u8| -> String {
            let parts: Vec<String> = (0..4u8)
                .filter(|&i| (mask >> i) & 1 != 0)
                .map(|i| format!("s == {i}"))
                .collect();
            if parts.is_empty() {
                "false".into()
            } else {
                format!("({})", parts.join(" || "))
            }
        };
        let p = pred_expr(p_mask);
        let q = pred_expr(q_mask);

        let src = format!(
            r#"
            state {{ s: int[0..3] = {init_expr}; }}
            {actions}
            temporal FlatAlways: {fair_str}always {p};
            temporal FlatEventually: {fair_str}eventually {q};
            temporal FlatLeadsTo: {fair_str}{p} ~> {q};
            temporal FlatUntil: {fair_str}{p} until {q};
            temporal FlatWeakUntil: {fair_str}{p} weak_until {q};
            temporal NestedRecurrence: {fair_str}[]<> {q};
            temporal NestedPersistence: {fair_str}<>[] {p};
            temporal NestedNext: {fair_str}next {q};
            temporal NestedRelease: {fair_str}{p} release {q};
            temporal NestedAlwaysUntil: {fair_str}always ({p} => ({p} until {q}));
            "#
        );

        let prog = compile_src(&src);
        let rep = check_program(&prog, CheckConfig::default());
        let graph = StateGraph::explore(&prog, CheckConfig::default());

        let eval_atom = |e: &jaquay_ir::IrExpr| -> Vec<bool> {
            graph
                .states
                .iter()
                .map(|st| eval_bool(e, EvalCtx::new(&prog, st)).unwrap_or(false))
                .collect()
        };

        for pr in &prog.properties {
            let IrProperty::Temporal { name, fairness, prop } = pr else {
                continue;
            };
            let report_pass = matches!(
                rep.properties.iter().find(|r| &r.name == name).unwrap().verdict,
                Verdict::Pass
            );

            // Convert flat property into equivalent IrLtlFormula to cross-check GBA vs flat checker!
            let equiv_formula = match prop {
                IrLtlProp::Always(e) => IrLtlFormula::Always(Box::new(IrLtlFormula::Atom(e.clone()))),
                IrLtlProp::Eventually(e) => IrLtlFormula::Eventually(Box::new(IrLtlFormula::Atom(e.clone()))),
                IrLtlProp::LeadsTo(a, b) => IrLtlFormula::LeadsTo(
                    Box::new(IrLtlFormula::Atom(a.clone())),
                    Box::new(IrLtlFormula::Atom(b.clone())),
                ),
                IrLtlProp::Until(a, b) => IrLtlFormula::Until(
                    Box::new(IrLtlFormula::Atom(a.clone())),
                    Box::new(IrLtlFormula::Atom(b.clone())),
                ),
                IrLtlProp::WeakUntil(a, b) => IrLtlFormula::WeakUntil(
                    Box::new(IrLtlFormula::Atom(a.clone())),
                    Box::new(IrLtlFormula::Atom(b.clone())),
                ),
                IrLtlProp::Formula(f) => f.clone(),
            };

            match check_ltl_formula_gba(&prog, &graph, &equiv_formula, fairness, eval_atom) {
                GbaCheckResult::Pass => {
                    prop_assert!(
                        report_pass,
                        "GBA passed but checker failed on {name} (adj={:#06x}, p={}, q={}, init={}, fair={})",
                        adj_mask, p_mask, q_mask, init_mask, fair_mode
                    );
                }
                GbaCheckResult::Counterexample {
                    root_sid,
                    stem_labels,
                    cycle_labels,
                    ..
                } => {
                    prop_assert!(
                        !report_pass,
                        "GBA found counterexample but checker passed on {name} (adj={:#06x}, p={}, q={}, init={}, fair={})",
                        adj_mask, p_mask, q_mask, init_mask, fair_mode
                    );
                    assert_gba_lasso_refutes(
                        &prog,
                        &graph.states[root_sid],
                        &stem_labels,
                        &cycle_labels,
                        &equiv_formula,
                    );
                }
                GbaCheckResult::Bounded(reason) => {
                    prop_assert!(false, "4-state GBA should never hit cap: {reason}");
                }
            }
        }
    }
}
