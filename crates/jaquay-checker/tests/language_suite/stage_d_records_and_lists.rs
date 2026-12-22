use jaquay_checker::{
    CheckConfig, CheckOptions, SymbolicConfig, Verdict, check_program, check_program_symbolic,
    check_program_with_options,
};
use jaquay_ir::{CompiledProgram, compile_program};
use jaquay_lang::parse_program;
use proptest::prelude::*;

fn compile_src(src: &str) -> CompiledProgram {
    let ast = parse_program(src).expect("parse failed");
    compile_program(&ast).expect("compile failed")
}

fn compile_err(src: &str) -> String {
    let ast = parse_program(src).expect("parse failed");
    compile_program(&ast)
        .expect_err("expected compile error")
        .to_string()
}

#[test]
fn records_field_updates_pure_defs_dialogue_and_correlated_one_of() {
    let src = r#"
    record Hero {
        hp: int[0..6],
        gold: int[0..6],
        shield: bool,
    }
    pure def total_power(h: Hero) -> int = h.hp + h.gold + (if h.shield then 2 else 0);
    pure def heal_one(h: Hero) -> Hero = h with { hp: min(6, h.hp + 1) };

    state {
        hero: Hero = one_of {
            { hp: 2, gold: 0, shield: false },
            { hp: 4, gold: 2, shield: true },
        };
    }

    action GainGold() {
        requires hero.gold < 4;
        modifies hero.gold;
        ensures hero.gold == old(hero.gold) + 1 && hero'.hp == old(hero).hp;
        hero.gold += 1;
    }

    action EquipAndHeal() {
        requires !hero.shield && hero.hp < 6;
        modifies hero;
        ensures hero'.shield && hero.hp' == old(hero).hp + 1;
        hero = heal_one(hero) with { shield: true };
    }

    action DrinkPotion() {
        requires hero.hp < 6;
        modifies hero.hp;
        hero = hero with { hp: hero.hp + 1 };
    }

    // Correlated initial state invariant: initially either (2, 0, false) or (4, 2, true),
    // never the cross-product (2, 2, true) until earned via actions.
    invariant PowerAtLeastTwo: total_power(hero) >= 2;
    invariant LetRecordProjection:
        let next_h = hero with { gold: hero.gold } in next_h == hero && next_h.hp == hero.hp;
    invariant MatchNamedLiteral:
        (hero.hp == 2 && hero.gold == 0 && !hero.shield) => (hero == Hero { hp: 2, gold: 0, shield: false });
    transition_invariant MonotoneHpAndGold: hero'.hp >= hero.hp && hero.gold' >= hero.gold;
    reachable FullBuild: hero == Hero { hp: 6, gold: 4, shield: true };
    "#;

    let prog = compile_src(src);
    assert_eq!(prog.initial_states().len(), 2, "correlated one_of must have 2 initial roots, not 8");

    let exp = check_program(&prog, CheckConfig::default());
    assert!(exp.overall_pass, "explicit record check should pass: {exp:?}");

    let sym = check_program_symbolic(&prog, SymbolicConfig::default())
        .expect("symbolic ROBBD should support scalarized records + init_groups");
    assert!(sym.overall_pass, "symbolic record check should pass: {sym:?}");
    assert_eq!(
        sym.reachable_states_exact,
        Some(exp.states_explored as u128),
        "explicit and symbolic reachable state counts must match exactly"
    );
}

#[test]
fn records_enforce_frame_discipline_and_reject_cross_field_aliasing() {
    // 1. Frame discipline: mutating hero.gold with only `modifies hero.hp;` MUST fail compile!
    let bad_frame = r#"
    record Hero { hp: int[0..5], gold: int[0..5] }
    state { hero: Hero = { hp: 3, gold: 0 }; }
    action Bad() {
        requires true;
        modifies hero.hp;
        hero.gold += 1;
    }
    "#;
    let err = compile_err(bad_frame);
    assert!(err.contains("modifies"), "expected modifies error, got: {err}");

    // 2. Cross-field read-after-write aliasing in record literal assignment MUST fail compile!
    let bad_swap = r#"
    record Pair { a: int[0..5], b: int[0..5] }
    state { p: Pair = { a: 1, b: 2 }; }
    action Swap() {
        requires true;
        modifies p;
        p = { a: p.b, b: p.a };
    }
    "#;
    let err2 = compile_err(bad_swap);
    assert!(
        err2.contains("aliasing"),
        "expected cross-field aliasing error, got: {err2}"
    );
}

#[test]
fn records_work_inside_yarn_dialogue_nodes() {
    let src = r#"
    region Town;
    record Hero { hp: int[0..5], talked: bool }
    state {
        loc: region = Town;
        hero: Hero = { hp: 2, talked: false };
    }

    title: Healer
    location: Town
    requires: !hero.talked
    modifies: hero.hp, hero.talked
    ensures: hero.talked && hero.hp == old(hero.hp) + 1
    ---
    Healer: Let me tend your wounds (HP is {hero.hp}).
    <<set hero.hp += 1>>
    <<set hero.talked = true>>
    ===

    reachable Healed: hero.talked && hero.hp == 3;
    "#;
    let prog = compile_src(src);
    let rep = check_program(&prog, CheckConfig::default());
    assert!(rep.overall_pass, "record dialogue check should pass: {rep:?}");
}

#[test]
fn bounded_lists_all_ops_match_explicit_and_symbolic() {
    let src = r#"
    const CAP = 4;
    enum Rune { Fire, Ice, Gale }
    state {
        queue: list<Rune, CAP> = [Fire];
        nums: list<int[0..3], 3> = [1, 2];
    }

    action PushIce() {
        requires len(queue) < CAP;
        modifies queue;
        queue = append(queue, Ice);
    }
    action ShiftQueue() {
        requires !is_empty(queue);
        modifies queue;
        queue = tail(queue);
    }
    action PopQueue() {
        requires len(queue) > 0;
        modifies queue;
        queue = pop(queue);
    }
    action SliceQueue() {
        requires len(queue) >= 2;
        modifies queue;
        queue = slice(queue, 1, len(queue));
    }
    action BumpFirstNum() {
        requires len(nums) > 0 && nums[0] < 3;
        modifies nums;
        nums[0] += 1;
    }

    invariant CapBound: len(queue) <= CAP;
    invariant NonEmptyHeadLastConsistent:
        (len(queue) == 1) => (head(queue) == last(queue) && nth(queue, 0) == head(queue) && contains(queue, head(queue)));
    invariant EmptyHasNoFire: is_empty(queue) => !contains(queue, Fire);
    invariant NumsAlwaysLenTwo: len(nums) == 2 && nums[1] == 2;
    reachable HasTwoIces: queue == [Ice, Ice];
    reachable FirstNumThree: nums == [3, 2];
    "#;

    let prog = compile_src(src);
    let exp = check_program(&prog, CheckConfig::default());
    assert!(exp.overall_pass, "explicit list check should pass: {exp:?}");

    let sym = check_program_symbolic(&prog, SymbolicConfig::default())
        .expect("symbolic ROBBD should support all bounded list ops");
    assert!(sym.overall_pass, "symbolic list check should pass: {sym:?}");
    assert_eq!(
        sym.reachable_states_exact,
        Some(exp.states_explored as u128),
        "explicit and symbolic reachable counts for list model must match"
    );
}

#[test]
fn bounded_lists_fail_closed_on_overflow_empty_and_oob_in_both_engines() {
    let cases = [
        (
            "append_overflow",
            r#"
            state { xs: list<int[0..2], 2> = [0, 1]; }
            action Bad() { requires true; modifies xs; xs = append(xs, 2); }
            invariant Ok: len(xs) <= 2;
            "#,
        ),
        (
            "head_empty",
            r#"
            state { xs: list<int[0..2], 2> = []; y: int[0..2] = 0; }
            action Bad() { requires true; modifies y; y = head(xs); }
            invariant Ok: y <= 2;
            "#,
        ),
        (
            "last_empty",
            r#"
            state { xs: list<int[0..2], 2> = []; y: int[0..2] = 0; }
            action Bad() { requires true; modifies y; y = last(xs); }
            invariant Ok: y <= 2;
            "#,
        ),
        (
            "tail_empty",
            r#"
            state { xs: list<int[0..2], 2> = []; }
            action Bad() { requires true; modifies xs; xs = tail(xs); }
            invariant Ok: len(xs) <= 2;
            "#,
        ),
        (
            "pop_empty",
            r#"
            state { xs: list<int[0..2], 2> = []; }
            action Bad() { requires true; modifies xs; xs = pop(xs); }
            invariant Ok: len(xs) <= 2;
            "#,
        ),
        (
            "nth_oob",
            r#"
            state { xs: list<int[0..2], 2> = [1]; y: int[0..2] = 0; }
            action Bad() { requires true; modifies y; y = nth(xs, 1); }
            invariant Ok: y <= 2;
            "#,
        ),
        (
            "slice_oob",
            r#"
            state { xs: list<int[0..2], 2> = [1]; }
            action Bad() { requires true; modifies xs; xs = slice(xs, 1, 0); }
            invariant Ok: len(xs) <= 2;
            "#,
        ),
    ];

    for (label, src) in cases {
        let prog = compile_src(src);
        let exp = check_program(&prog, CheckConfig::default());
        assert!(
            !exp.overall_pass && !exp.runtime_errors.is_empty(),
            "explicit checker must catch runtime violation for {label}, got: {exp:?}"
        );
        let sym = check_program_symbolic(&prog, SymbolicConfig::default())
            .expect("symbolic ROBBD should run");
        assert!(
            !sym.overall_pass && !sym.runtime_errors.is_empty(),
            "symbolic ROBBD must catch runtime violation for {label}, got: {sym:?}"
        );
    }
}

#[test]
fn bounded_lists_compile_limits_and_symmetry_reduction() {
    // Reject capacity 0 and capacity 17 (> 16).
    let err0 = compile_err("state { xs: list<bool, 0> = []; }");
    assert!(err0.contains("1..=16"), "expected capacity error, got: {err0}");
    let err17 = compile_err("state { xs: list<bool, 17> = []; }");
    assert!(err17.contains("1..=16"), "expected capacity error, got: {err17}");

    // Symmetry reduction on `list<SymOrb, 2>` must match unreduced BFS!
    let src = r#"
    symmetric enum Orb { A, B, C }
    state {
        bag: set<Orb> = {A, B, C};
        order: list<Orb, 2> = [];
    }
    action DrawOrb() {
        requires len(order) < 2;
        modifies bag, order;
        sample o from bag {
            order = append(order, o);
        }
    }
    invariant DistinctDrawn: (len(order) == 2) => (nth(order, 0) != nth(order, 1));
    reachable TwoDrawn: len(order) == 2;
    "#;
    let prog = compile_src(src);
    let full = check_program_with_options(
        &prog,
        CheckOptions {
            use_symmetry: false,
            ..Default::default()
        },
    );
    let sym = check_program_with_options(
        &prog,
        CheckOptions {
            use_symmetry: true,
            ..Default::default()
        },
    );
    assert!(full.overall_pass && sym.overall_pass);
    assert!(
        sym.states_explored < full.states_explored,
        "symmetry reduction should collapse list<SymOrb, 2> orbits ({} vs {})",
        sym.states_explored,
        full.states_explored
    );
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(48))]

    /// Differential oracle: random combinations of `record` (with correlated `one_of`) +
    /// bounded `list<int[0..2], 3>` exercising append/pop/tail/head/last/nth/slice/contains/update
    /// MUST agree 100% between explicit BFS and symbolic ROBBD on reachable state count,
    /// runtime violations, and every invariant/CTL verdict!
    #[test]
    fn proptest_stage_d_records_and_lists_explicit_vs_symbolic(
        init_a in 0i64..=2,
        init_b in 0i64..=2,
        push_val in 0i64..=2,
        target_val in 0i64..=2,
        enable_tail in any::<bool>(),
        enable_slice in any::<bool>(),
        trigger_oob in any::<bool>(),
    ) {
        let mut extra_actions = String::new();
        if enable_tail {
            extra_actions.push_str(
                "action DoTail() { requires len(xs) > 0; modifies xs; xs = tail(xs); }\n",
            );
        }
        if enable_slice {
            extra_actions.push_str(
                "action DoSlice() { requires len(xs) >= 2; modifies xs; xs = slice(xs, 0, len(xs) - 1); }\n",
            );
        }
        if trigger_oob {
            // Deliberately omits `len(xs) < 3` guard so BOTH engines must flag BoundsOverflow!
            extra_actions.push_str(
                "action UnsafeAppend() { requires r.a == 2; modifies xs; xs = append(xs, 1); }\n",
            );
        }
        let src = format!(
            r#"
            record Stats {{ a: int[0..2], b: int[0..2] }}
            state {{
                r: Stats = one_of {{
                    {{ a: {init_a}, b: {init_b} }},
                    {{ a: {init_b}, b: {init_a} }},
                }};
                xs: list<int[0..2], 3> = [{init_a}];
            }}
            action PushVal() {{
                requires len(xs) < 3;
                modifies xs, r.a;
                xs = append(xs, {push_val});
                r = r with {{ a: min(2, r.a + 1) }};
            }}
            action PopVal() {{
                requires !is_empty(xs);
                modifies xs, r.b;
                xs = pop(xs);
                r.b = max(0, r.b - 1);
            }}
            {extra_actions}
            invariant LenInRange: len(xs) >= 0 && len(xs) <= 3;
            invariant ContainsMatchesEnds:
                (len(xs) > 0) => (contains(xs, head(xs)) && contains(xs, last(xs)));
            invariant TargetPresent: contains(xs, {target_val});
            ctl CanEmpty: EF is_empty(xs);
            ctl AlwaysSafeLen: AG (len(xs) <= 3);
            "#
        );

        let prog = compile_src(&src);
        let exp = check_program(&prog, CheckConfig::default());
        let sym = check_program_symbolic(&prog, SymbolicConfig::default())
            .expect("symbolic ROBBD should handle random Stage D record+list model");

        prop_assert_eq!(
            !exp.runtime_errors.is_empty(),
            !sym.runtime_errors.is_empty(),
            "explicit vs symbolic runtime violation mismatch (exp={:?}, sym={:?})",
            exp.runtime_errors,
            sym.runtime_errors
        );
        prop_assert_eq!(
            sym.reachable_states_exact,
            Some(exp.states_explored as u128),
            "explicit vs symbolic reachable state count mismatch"
        );
        for (ep, sp) in exp.properties.iter().zip(sym.properties.iter()) {
            prop_assert_eq!(
                matches!(ep.verdict, Verdict::Pass),
                matches!(sp.verdict, Verdict::Pass),
                "explicit vs symbolic verdict mismatch on {}: exp={:?}, sym={:?}",
                ep.name,
                ep.verdict,
                sp.verdict
            );
        }
    }
}
