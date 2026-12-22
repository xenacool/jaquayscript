use jaquay_checker::bdd::{BddManager, FALSE, TRUE};
use jaquay_checker::{
    CheckConfig, SymbolicConfig, SymbolicError, Verdict, check_program, check_program_symbolic,
};
use jaquay_ir::compile_program;
use jaquay_lang::parse_program;
use proptest::prelude::*;

fn compile(src: &str) -> jaquay_ir::CompiledProgram {
    let ast = parse_program(src).expect("parse");
    compile_program(&ast).expect("compile")
}

#[test]
fn robbd_boolean_algebra_and_sat_count_laws() {
    let mut mgr = BddManager::new(10_000);
    // Even curr variables 0, 2, 4 representing 3 state bits.
    let x = mgr.var(0).unwrap();
    let y = mgr.var(2).unwrap();
    let z = mgr.var(4).unwrap();

    // De Morgan: !(x & y) == (!x | !y)
    let x_and_y = mgr.and(x, y).unwrap();
    let lhs = mgr.not(x_and_y).unwrap();
    let nx = mgr.not(x).unwrap();
    let ny = mgr.not(y).unwrap();
    let rhs = mgr.or(nx, ny).unwrap();
    assert_eq!(lhs, rhs, "ROBBD canonicality: De Morgan must yield identical Bdd ID");

    // Absorption: x | (x & y) == x
    let xy = mgr.and(x, y).unwrap();
    assert_eq!(mgr.or(x, xy).unwrap(), x);

    // Exact sat_count over 3 state bits (8 total assignments)
    assert_eq!(mgr.sat_count_curr(FALSE, 3).1, Some(0));
    assert_eq!(mgr.sat_count_curr(TRUE, 3).1, Some(8));
    assert_eq!(mgr.sat_count_curr(x, 3).1, Some(4));
    assert_eq!(mgr.sat_count_curr(xy, 3).1, Some(2));
    let xyz = mgr.and(xy, z).unwrap();
    assert_eq!(mgr.sat_count_curr(xyz, 3).1, Some(1));

    // Existential quantification: exists {0}. (x & y) == y
    let cube_x = mgr.register_cube(&[0]);
    assert_eq!(mgr.exists(xy, cube_x).unwrap(), y);
    assert_eq!(mgr.and_exists(x, y, cube_x).unwrap(), y);
}

#[test]
fn symbolic_supports_dialogue_and_reports_honest_partial_ltl_receipt() {
    let dialogue_prog = compile(
        r#"
        region Hub;
        state { loc: region = Hub; done: bool = false; }
        title: Start
        location: Hub
        modifies: done
        ---
        Hero: Hello.
        <<set done = true>>
        ===
        invariant T: true;
        reachable Done: done;
        "#,
    );
    let rep = check_program_symbolic(&dialogue_prog, SymbolicConfig::default())
        .expect("pure-choice dialogue program verifies symbolically");
    assert!(rep.overall_pass);
    assert_eq!(rep.reachable_states_exact, Some(2));
    assert_eq!(rep.properties[0].verdict, Verdict::Pass);
    assert_eq!(rep.properties[1].verdict, Verdict::Pass);
    assert!(rep.properties[1].trace_replayed);

    let ltl_prog = compile(
        r#"
        state { x: int[0..2] = 0; }
        action Step() { requires x < 2; modifies x; x += 1; }
        invariant Bounded: x <= 2;
        temporal ReachesTwo: eventually (x == 2);
        "#,
    );
    let rep = check_program_symbolic(&ltl_prog, SymbolicConfig::default())
        .expect("partial symbolic mode succeeds and marks LTL UnsupportedInSymbolic");
    assert!(!rep.overall_pass, "overall_pass must fail closed when LTL is unsupported");
    assert_eq!(rep.properties[0].verdict, Verdict::Pass);
    assert_eq!(rep.properties[1].verdict, Verdict::UnsupportedInSymbolic);

    // Dialogue `decreases:` termination measures are now supported in ROBBD (Issue #10),
    // and still fail closed when exceeding `SymbolicConfig::max_int_bits`.
    let decreases_prog = compile(
        r#"
        region Hub;
        state { loc: region = Hub; n: int[0..3] = 2; }
        title: Loop
        location: Hub
        decreases: n
        modifies: n
        ---
        <<if n > 0>>
            <<set n -= 1>>
            <<jump Loop>>
        <<endif>>
        ===
        invariant Ok: n >= 0;
        "#,
    );
    let rep_dec = check_program_symbolic(&decreases_prog, SymbolicConfig::default())
        .expect("bounded dialogue `decreases:` now verifies in ROBBD");
    assert!(rep_dec.overall_pass);
    assert_eq!(rep_dec.reachable_states_exact, Some(2));

    let err = check_program_symbolic(
        &decreases_prog,
        SymbolicConfig {
            max_int_bits: 1,
            ..SymbolicConfig::default()
        },
    )
    .expect_err("integer range exceeding max_int_bits must still fail closed");
    assert!(matches!(err, SymbolicError::Unsupported(_)));
}

#[test]
fn symbolic_verifies_65536_state_16_lever_vault_without_explicit_enumeration() {
    // 16 independent levers (2^16 = 65,536 states) + locked vault door (131,072 potential states,
    // 65,537 reachable states!). Explicit `max_states: 1000` fails closed as BoundedUnknown, while
    // symbolic ROBBD proves safety + reachability + no_softlock exactly in milliseconds!
    let mut src = String::from(
        "enum Lever { L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, L10, L11, L12, L13, L14, L15 }\n",
    );
    src.push_str(
        r#"
        state {
            pulled: set<Lever> = {};
            vault_open: bool = false;
        }
        action Pull(l: Lever) {
            requires !(l in pulled) && !vault_open;
            modifies pulled;
            pulled = pulled union {l};
        }
        action OpenVault() {
            requires !vault_open && card(pulled) == 16;
            modifies vault_open;
            vault_open = true;
        }
        invariant VaultNeedsAll16: vault_open => card(pulled) == 16;
        reachable CanOpenVault: vault_open;
        no_softlock AlwaysCanOpen: AG (!vault_open => EF vault_open);
        "#,
    );
    let prog = compile(&src);
    // Explicit checker with small budget truncates (fail-closed)
    let explicit_small = check_program(&prog, CheckConfig { max_states: 1_000 });
    assert!(explicit_small.truncated);
    assert!(!explicit_small.overall_pass);

    // Symbolic ROBBD verifies all 65,537 reachable states exactly!
    let sym = check_program_symbolic(&prog, SymbolicConfig::default()).expect("symbolic passes");
    assert!(sym.overall_pass, "symbolic report: {sym:?}");
    assert_eq!(sym.reachable_states_exact, Some(65_537));
    assert_eq!(sym.reachability_diameter, 17);
    assert!(
        sym.bdd_nodes_allocated < 25_000,
        "expected compact ROBBD (<25k nodes), got {}",
        sym.bdd_nodes_allocated
    );
    let witness = sym
        .properties
        .iter()
        .find(|p| p.name == "CanOpenVault")
        .unwrap();
    assert_eq!(witness.verdict, Verdict::Pass);
    assert!(witness.trace_replayed, "witness must replay cleanly");
    assert_eq!(witness.trace.len(), 18, "init + 16 pulls + OpenVault");
}

#[test]
fn symbolic_extracts_replayed_counterexamples_for_all_failure_kinds() {
    // 1. Invariant violation + TransitionInvariant violation + Softlock + Deadlock + Runtime error
    let prog = compile(
        r#"
        enum Relic { Sun, Moon }
        region Start, Pit;
        state {
            loc: region = Start;
            bag: set<Relic> = {Sun, Moon};
            hp: int[0..4] = 2;
            won: bool = false;
        }
        navmap {
            edge Start -> Pit when true;
        }
        action DrawRelic() {
            requires at(Start) && !is_empty(bag);
            modifies bag, hp;
            sample r from bag {
                if r == Sun {
                    hp += 1;
                } else {
                    hp -= 1;
                }
            }
        }
        action Win() {
            requires at(Start) && hp >= 3 && !won;
            modifies won;
            won = true;
        }
        invariant HpAtLeastTwo: hp >= 2;
        transition_invariant HpNonDecreasing: hp' >= hp;
        deadlock_free NoDeadlock unless won;
        no_softlock NoSoftlock: AG (!won => EF won);
        "#,
    );

    let explicit = check_program(&prog, CheckConfig { max_states: 10_000 });
    let sym = check_program_symbolic(&prog, SymbolicConfig::default()).expect("symbolic");
    assert_eq!(sym.reachable_states_exact, Some(explicit.states_explored as u128));
    assert_eq!(sym.overall_pass, explicit.overall_pass);
    assert!(!sym.overall_pass);

    for (ep, sp) in explicit.properties.iter().zip(sym.properties.iter()) {
        assert_eq!(ep.name, sp.name);
        assert_eq!(ep.verdict, sp.verdict, "verdict mismatch on {}", ep.name);
        assert_eq!(sp.verdict, Verdict::Fail);
        assert!(
            sp.trace_replayed,
            "symbolic counterexample for {} failed replay_trace: {:?}",
            sp.name, sp.trace
        );
        assert!(sp.trace.len() >= 2, "counterexample trace should have >= 1 step");
    }
}

#[test]
fn symbolic_catches_runtime_bounds_and_assert_violations() {
    let prog = compile(
        r#"
        state { x: int[0..2] = 1; }
        action Overflow() {
            requires x == 2;
            modifies x;
            x += 2;
        }
        action Step() {
            requires x < 2;
            modifies x;
            x += 1;
        }
        invariant T: true;
        "#,
    );
    let explicit = check_program(&prog, CheckConfig { max_states: 1_000 });
    let sym = check_program_symbolic(&prog, SymbolicConfig::default()).expect("symbolic");
    assert!(!explicit.runtime_errors.is_empty());
    assert!(!sym.runtime_errors.is_empty());
    assert!(!sym.overall_pass);
    assert!(
        sym.runtime_errors[0].trace_replayed,
        "runtime error trace must replay cleanly: {:?}",
        sym.runtime_errors[0].trace
    );
}

#[test]
fn symbolic_matches_explicit_on_all_three_linked_act_examples() {
    for path in [
        "examples/linked_acts/act1_outskirts.jaq",
        "examples/linked_acts/act2_catacombs.jaq",
        "examples/linked_acts/act3_citadel.jaq",
    ] {
        let full = format!("{}/{path}", env!("CARGO_MANIFEST_DIR").replace("/crates/jaquay-checker", ""));
        let src = std::fs::read_to_string(&full).expect("read example");
        let prog = compile(&src);
        let explicit = check_program(&prog, CheckConfig { max_states: 50_000 });
        let sym = check_program_symbolic(&prog, SymbolicConfig::default()).expect("symbolic");
        assert_eq!(
            sym.reachable_states_exact,
            Some(explicit.states_explored as u128),
            "reachable state count mismatch on {path}"
        );
        assert_eq!(sym.overall_pass, explicit.overall_pass, "overall_pass mismatch on {path}");
        for (ep, sp) in explicit.properties.iter().zip(sym.properties.iter()) {
            assert_eq!(ep.verdict, sp.verdict, "property {} mismatch on {path}", ep.name);
        }
    }
}

// --- Differential Proptest Oracle (Hard-Core Invariant I-R1): Symbolic ROBBD === Explicit BFS ---

proptest! {
    #![proptest_config(ProptestConfig::with_cases(64))]

    #[test]
    fn differential_oracle_symbolic_matches_explicit_across_random_models(
        init_hp in 1i64..=3,
        use_trap_edge in any::<bool>(),
        use_sample_penalty in any::<bool>(),
        inv_bound in 0i64..=3,
        check_af_ctl in any::<bool>(),
        trigger_overflow in any::<bool>(),
        use_map_gate in any::<bool>(),
    ) {
        let trap_edge = if use_trap_edge {
            "edge Hall -> Abyss when true;"
        } else {
            ""
        };
        let penalty_stmt = if use_sample_penalty {
            "hp -|= 1;"
        } else {
            "hp +|= 1;"
        };
        let overflow_action = if trigger_overflow {
            "action Boom() { requires hp == 3; modifies hp; hp += 2; }"
        } else {
            ""
        };
        let map_gate = if use_map_gate {
            "scores[A] >= 1"
        } else {
            "true"
        };
        let extra_ctl = if check_af_ctl {
            "ctl AfDone: AF (done || at(Abyss));"
        } else {
            "ctl EgSafe: EG (hp >= 0);"
        };

        let src = format!(
            r#"
            enum Token {{ A, B, C }}
            region Start, Hall, Abyss;
            state {{
                loc: region = Start;
                pool: set<Token> = {{A, B, C}};
                drawn: set<Token> = {{}};
                scores: map<Token, int[0..2]> = {{ A: 0, B: 0, C: 0 }};
                hp: int[0..4] = {init_hp};
                done: bool = false;
            }}
            navmap {{
                edge Start <-> Hall when true;
                {trap_edge}
            }}
            action Draw() {{
                requires at(Hall) && !is_empty(pool) && !done;
                modifies pool, drawn, scores, hp;
                sample t from pool {{
                    drawn = drawn union {{t}};
                    scores[t] +|= 1;
                    if t == C {{
                        {penalty_stmt}
                    }}
                }}
            }}
            action Finish() {{
                requires at(Start) && (A in drawn) && ({map_gate}) && !done;
                modifies done;
                done = true;
            }}
            {overflow_action}
            invariant HpBound: hp >= {inv_bound};
            transition_invariant DrawnMonotone: drawn subset drawn';
            deadlock_free Df unless done;
            reachable CanFinish: done;
            no_softlock NoSoftlock: AG (!done => EF done);
            ctl EuReach: E [ (!done) U (done) ];
            ctl AuReach: A [ (hp >= 0) U (done || at(Abyss)) ];
            {extra_ctl}
            "#
        );

        let prog = compile(&src);
        let explicit = check_program(&prog, CheckConfig { max_states: 50_000 });
        prop_assert!(!explicit.truncated, "random model unexpectedly exceeded 50k states");

        let sym = check_program_symbolic(&prog, SymbolicConfig::default())
            .expect("symbolic ROBBD must succeed on dialogue-free model");

        prop_assert_eq!(
            sym.reachable_states_exact,
            Some(explicit.states_explored as u128),
            "reachable state count diverged"
        );
        prop_assert_eq!(
            sym.runtime_errors.is_empty(),
            explicit.runtime_errors.is_empty(),
            "runtime_errors presence diverged"
        );
        prop_assert_eq!(sym.overall_pass, explicit.overall_pass, "overall_pass diverged");

        for (ep, sp) in explicit.properties.iter().zip(sym.properties.iter()) {
            prop_assert_eq!(&ep.name, &sp.name);
            prop_assert_eq!(
                &ep.verdict,
                &sp.verdict,
                "verdict mismatch on property {}",
                ep.name
            );
            if sp.verdict == Verdict::Fail || (sp.kind == "reachable" && sp.verdict == Verdict::Pass) {
                prop_assert!(
                    sp.trace_replayed,
                    "symbolic trace for {} failed replay_trace: {:?}",
                    sp.name,
                    sp.trace
                );
            }
        }
        for err in &sym.runtime_errors {
            prop_assert!(
                err.trace_replayed,
                "symbolic runtime error trace failed replay_trace: {:?}",
                err.trace
            );
        }
    }
}
