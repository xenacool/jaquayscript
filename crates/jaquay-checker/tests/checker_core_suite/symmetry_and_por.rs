// Differential verification oracles for Stage 3:
//   - I-R4: Compile-time Symmetry Soundness Gate for `symmetric enum`
//   - I-R1: Exact verdict equivalence between full BFS, symmetry-reduced BFS, and C0-C3 POR
//   - Concrete trace lifting (`trace_replayed == true`) on symmetry-reduced counterexamples

use jaquay_checker::{CheckOptions, Verdict, check_program_with_options};
use jaquay_ir::compile_program;
use jaquay_lang::parse_program;
use proptest::prelude::*;

fn compile_str(src: &str) -> jaquay_ir::CompiledProgram {
    let ast = parse_program(src).expect("parse");
    compile_program(&ast).expect("compile")
}

#[test]
fn symmetry_soundness_gate_rejects_all_symmetry_breaking_constructs() {
    // 1. Named variant literal inside expression
    let bad_lit = r#"
symmetric enum Torch { T0, T1, T2 }
region Hall;
state { loc: region = Hall; lit: set<Torch> = {}; }
invariant Bad: T0 in lit;
"#;
    assert!(
        compile_program(&parse_program(bad_lit).unwrap()).is_err(),
        "must reject named variant literal of symmetric enum"
    );

    // 2. Partial subset initializer
    let bad_subset = r#"
symmetric enum Torch { T0, T1, T2 }
region Hall;
state { loc: region = Hall; lit: set<Torch> = {T0}; }
"#;
    assert!(
        compile_program(&parse_program(bad_subset).unwrap()).is_err(),
        "must reject non-symmetric partial set initializer"
    );

    // 3. Non-uniform map initializer
    let bad_map = r#"
symmetric enum Torch { T0, T1, T2 }
region Hall;
state { loc: region = Hall; lit: map<Torch, bool> = { T0: true, _: false }; }
"#;
    assert!(
        compile_program(&parse_program(bad_map).unwrap()).is_err(),
        "must reject non-uniform symmetric map initializer"
    );

    // 4. Scalar symmetric enum variable
    let bad_scalar = r#"
symmetric enum Torch { T0, T1, T2 }
region Hall;
state { loc: region = Hall; cur: Torch = T0; }
"#;
    assert!(
        compile_program(&parse_program(bad_scalar).unwrap()).is_err(),
        "must reject scalar symmetric enum state variable"
    );
}

#[test]
fn symmetric_enum_collapses_exponential_braziers_and_lifts_concrete_counterexamples() {
    // 8 interchangeable braziers drawn without replacement:
    // Full BFS explores 2^8 = 256 states; exact symmetry reduction collapses to 9 canonical states!
    let clean_src = r#"
symmetric enum Brazier { B0, B1, B2, B3, B4, B5, B6, B7 }
region Temple;
state {
    loc: region = Temple;
    unlit: set<Brazier> = {B0, B1, B2, B3, B4, B5, B6, B7};
    lit: set<Brazier> = {};
}
action LightNext() {
    requires !is_empty(unlit);
    modifies unlit, lit;
    sample b from unlit {
        lit = lit union {b};
    }
}
invariant Partition: is_empty(unlit intersect lit) && (card(unlit) + card(lit) == 8);
reachable AllLit: EF (card(lit) == 8);
no_softlock AlwaysCompletable: AG ((card(lit) < 8) => EF (card(lit) == 8));
"#;
    let prog = compile_str(clean_src);
    let r_full = check_program_with_options(
        &prog,
        CheckOptions {
            max_states: 10_000,
            use_symmetry: false,
            use_por: false,
        },
    );
    let r_sym = check_program_with_options(
        &prog,
        CheckOptions {
            max_states: 10_000,
            use_symmetry: true,
            use_por: false,
        },
    );
    assert!(r_full.overall_pass && r_sym.overall_pass);
    assert_eq!(r_full.states_explored, 256);
    assert_eq!(r_sym.states_explored, 9, "2^8 symmetric subsets collapse to 9 orbits");
    for (p1, p2) in r_full.properties.iter().zip(r_sym.properties.iter()) {
        assert_eq!(p1.verdict, p2.verdict);
        assert!(p2.trace_replayed, "lifted witness trace must replay cleanly");
    }

    // Failing variant (breaks invariant at card(lit) == 4): concrete trace MUST replay cleanly!
    let bug_src = r#"
symmetric enum Brazier { B0, B1, B2, B3, B4, B5 }
region Temple;
state {
    loc: region = Temple;
    unlit: set<Brazier> = {B0, B1, B2, B3, B4, B5};
    lit: set<Brazier> = {};
}
action LightNext() {
    requires !is_empty(unlit);
    modifies unlit, lit;
    sample b from unlit {
        lit = lit union {b};
    }
}
invariant AtMostThreeLit: card(lit) <= 3;
"#;
    let bug_prog = compile_str(bug_src);
    let bf = check_program_with_options(
        &bug_prog,
        CheckOptions {
            max_states: 10_000,
            use_symmetry: false,
            use_por: false,
        },
    );
    let bs = check_program_with_options(
        &bug_prog,
        CheckOptions {
            max_states: 10_000,
            use_symmetry: true,
            use_por: false,
        },
    );
    assert!(!bf.overall_pass && !bs.overall_pass);
    assert_eq!(bs.properties[0].verdict, Verdict::Fail);
    assert!(
        bs.properties[0].trace_replayed,
        "symmetry-reduced counterexample must lift to a concrete replayable trace: {:?}",
        bs.properties[0]
    );
}

#[test]
fn ample_set_por_collapses_independent_background_wings_and_preserves_verdicts() {
    // 5 independent invisible wing switches (a0..a4) plus a visible quest flag `won`:
    // Full BFS explores 2^5 * 2 = 64 states; singleton C0-C3 POR collapses independent reorderings!
    let src = r#"
region Hub;
state {
    loc: region = Hub;
    a0: bool = false;
    a1: bool = false;
    a2: bool = false;
    a3: bool = false;
    a4: bool = false;
    won: bool = false;
}
action Flip0() { requires !a0; modifies a0; a0 = true; }
action Flip1() { requires !a1; modifies a1; a1 = true; }
action Flip2() { requires !a2; modifies a2; a2 = true; }
action Flip3() { requires !a3; modifies a3; a3 = true; }
action Flip4() { requires !a4; modifies a4; a4 = true; }
action Win()   { requires !won; modifies won; won = true; }

invariant AlwaysOk: true;
no_softlock AlwaysWinnable: AG (!won => EF won);
"#;
    let prog = compile_str(src);
    let r_full = check_program_with_options(
        &prog,
        CheckOptions {
            max_states: 10_000,
            use_symmetry: false,
            use_por: false,
        },
    );
    let r_por = check_program_with_options(
        &prog,
        CheckOptions {
            max_states: 10_000,
            use_symmetry: false,
            use_por: true,
        },
    );
    assert!(r_full.overall_pass && r_por.overall_pass);
    assert_eq!(r_full.states_explored, 64);
    assert!(
        r_por.states_explored < 15,
        "POR must dramatically collapse independent wing reorderings (got {} vs 64)",
        r_por.states_explored
    );
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(32))]

    /// Differential oracle (I-R1): across random symmetric + multi-wing programs (both passing
    /// and deliberately buggy), full BFS, symmetry-reduced BFS, and POR+symmetry MUST agree
    /// 100% on every property verdict!
    #[test]
    fn proptest_symmetry_and_por_agree_with_unreduced_bfs(
        n_sym in 2usize..=5,
        n_bg in 1usize..=3,
        max_allowed in 1usize..=5,
        cyclic_bg in any::<bool>(),
    ) {
        let variants: Vec<String> = (0..n_sym).map(|i| format!("V{i}")).collect();
        let mut bg_vars = String::new();
        let mut bg_acts = String::new();
        for i in 0..n_bg {
            bg_vars.push_str(&format!("    b{i}: bool = false;\n"));
            if cyclic_bg {
                bg_acts.push_str(&format!(
                    "action Toggle{i}() {{ modifies b{i}; b{i} = !b{i}; }}\n"
                ));
            } else {
                bg_acts.push_str(&format!(
                    "action Set{i}() {{ requires !b{i}; modifies b{i}; b{i} = true; }}\n"
                ));
            }
        }
        let src = format!(
            r#"
symmetric enum Token {{ {} }}
region Hub;
state {{
    loc: region = Hub;
    pool: set<Token> = {{{}}};
    drawn: set<Token> = {{}};
{bg_vars}
    goal: bool = false;
}}
{bg_acts}
action Draw() {{
    requires !is_empty(pool);
    modifies pool, drawn;
    sample t from pool {{
        drawn = drawn union {{t}};
    }}
}}
action Claim() {{
    requires !goal && (card(drawn) >= 2);
    modifies goal;
    goal = true;
}}
invariant BoundCheck: card(drawn) <= {max_allowed};
invariant Partition: is_empty(pool intersect drawn) && (card(pool) + card(drawn) == {n_sym});
no_softlock Winnable: AG (!goal => EF goal);
"#,
            variants.join(", "),
            variants.join(", ")
        );

        let prog = compile_str(&src);
        let r_full = check_program_with_options(
            &prog,
            CheckOptions { max_states: 50_000, use_symmetry: false, use_por: false },
        );
        let r_sym = check_program_with_options(
            &prog,
            CheckOptions { max_states: 50_000, use_symmetry: true, use_por: false },
        );
        let r_por = check_program_with_options(
            &prog,
            CheckOptions { max_states: 50_000, use_symmetry: true, use_por: true },
        );

        prop_assert!(!r_full.truncated && !r_sym.truncated && !r_por.truncated);
        prop_assert_eq!(r_full.overall_pass, r_sym.overall_pass);
        prop_assert_eq!(r_full.overall_pass, r_por.overall_pass);
        for i in 0..r_full.properties.len() {
            prop_assert_eq!(&r_full.properties[i].verdict, &r_sym.properties[i].verdict);
            prop_assert_eq!(&r_full.properties[i].verdict, &r_por.properties[i].verdict);
            if r_sym.properties[i].verdict == Verdict::Fail {
                prop_assert!(r_sym.properties[i].trace_replayed);
            }
        }
        prop_assert!(r_sym.states_explored <= r_full.states_explored);
        prop_assert!(r_por.states_explored <= r_sym.states_explored);
    }
}

#[test]
fn symmetric_enum_rejected_in_map_value_position() {
    let map_other_to_sym = r#"
        enum Slot { Left, Right }
        symmetric enum Relic { A, B }
        state {
            assigned: map<Slot, Relic> = { _: A };
        }
    "#;
    let ast = parse_program(map_other_to_sym).expect("parse map<Other, Sym>");
    let err = compile_program(&ast).expect_err("map<Other, Sym> must be rejected");
    assert!(
        err.to_string().contains("map value type cannot be symmetric enum"),
        "unexpected error: {err}"
    );

    let map_sym_to_sym = r#"
        symmetric enum KeyA { A1, A2 }
        symmetric enum ValB { B1, B2 }
        state {
            pairing: map<KeyA, ValB> = { _: B1 };
        }
    "#;
    let ast2 = parse_program(map_sym_to_sym).expect("parse map<SymA, SymB>");
    let err2 = compile_program(&ast2).expect_err("map<SymA, SymB> must be rejected");
    assert!(
        err2.to_string().contains("map value type cannot be symmetric enum"),
        "unexpected error: {err2}"
    );
}

#[test]
fn canonicalize_state_is_orbit_unique_and_idempotent_across_all_s3_permutations() {
    let src = r#"
        symmetric enum Relic { A, B, C }
        region Shrine;
        state {
            loc: region = Shrine;
            pool: set<Relic> = {A, B, C};
            charge: map<Relic, int[0..2]> = { _: 0 };
            order: list<Relic, 2> = [];
        }
        action Draw() {
            requires !is_empty(pool) && len(order) < 2;
            modifies pool, charge, order;
            sample r from pool {
                charge[r] = 1;
                order = append(order, r);
            }
        }
        title: Altar
        location: Shrine
        modifies: charge
        ---
        -> Boost
            Altar: "The relics hum."
        ===
    "#;
    let ast = parse_program(src).expect("parse");
    let prog = compile_program(&ast).expect("compile");
    let graph = jaquay_checker::StateGraph::explore_with_options(
        &prog,
        CheckOptions {
            max_states: 5000,
            use_symmetry: false,
            use_por: false,
        },
    );
    assert!(!graph.truncated);

    // Every permutation in S_3 applied to `pool`, `charge`, `order` must yield the same canonical state.
    let s3: [[u16; 3]; 6] = [
        [0, 1, 2],
        [0, 2, 1],
        [1, 0, 2],
        [1, 2, 0],
        [2, 0, 1],
        [2, 1, 0],
    ];
    let pool_vid = prog.vars.iter().position(|v| v.name == "pool").unwrap();
    let charge_vid = prog.vars.iter().position(|v| v.name == "charge").unwrap();
    let order_vid = prog.vars.iter().position(|v| v.name == "order").unwrap();
    let charge_vty = match &prog.vars[charge_vid].ty {
        jaquay_ir::IrType::Map { value, .. } => value.as_ref().clone(),
        _ => unreachable!(),
    };

    for st in &graph.states {
        let (canon, _) = jaquay_checker::symmetry::canonicalize_state(&prog, st);
        let (canon2, _) = jaquay_checker::symmetry::canonicalize_state(&prog, &canon);
        assert_eq!(canon2, canon, "canonicalize_state must be idempotent");

        for p in &s3 {
            let mut perm_st = st.clone();
            let permute_vars = |vars: &mut [jaquay_ir::Value]| {
                if let jaquay_ir::Value::Set(bits) = vars[pool_vid] {
                    let mut nb = jaquay_ir::BitSet256::EMPTY;
                    for k in 0..3u16 {
                        if bits.contains(k as u32) {
                            nb.set(p[k as usize] as u32);
                        }
                    }
                    vars[pool_vid] = jaquay_ir::Value::Set(nb);
                }
                if let jaquay_ir::Value::Map(packed) = vars[charge_vid] {
                    let mut np = 0u64;
                    for k in 0..3u16 {
                        let e = prog.map_get(&charge_vty, packed, k);
                        np = prog.map_set(&charge_vty, np, p[k as usize], e).unwrap();
                    }
                    vars[charge_vid] = jaquay_ir::Value::Map(np);
                }
                if let jaquay_ir::Value::List { len, mut elems } = vars[order_vid] {
                    for slot in &mut elems[..(len as usize)] {
                        *slot = p[*slot as usize];
                    }
                    vars[order_vid] = jaquay_ir::Value::List { len, elems };
                }
            };
            permute_vars(perm_st.vars.as_mut_slice());
            if let Some(ref mut d) = perm_st.dialogue {
                permute_vars(d.entry_vars.as_mut_slice());
            }
            let (canon_p, _) = jaquay_checker::symmetry::canonicalize_state(&prog, &perm_st);
            assert_eq!(
                canon_p, canon,
                "S_3 permutation {p:?} broke canonical orbit uniqueness"
            );
        }
    }
}
