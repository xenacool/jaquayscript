use jaquay_checker::{
    CheckConfig, SymbolicConfig, Verdict, check_program, check_program_symbolic,
};
use jaquay_ir::compile_program;
use jaquay_lang::parse_program;
use proptest::prelude::*;

fn compile(src: &str) -> jaquay_ir::CompiledProgram {
    let ast = parse_program(src).expect("parse");
    compile_program(&ast).expect("compile")
}

fn compile_err(src: &str) -> String {
    let ast = parse_program(src).expect("parse");
    compile_program(&ast)
        .expect_err("expected compile error")
        .to_string()
}

#[test]
fn const_pure_def_let_and_abs_work_across_explicit_and_symbolic() {
    let src = r#"
        const HALF = 3;
        const MAX_VAL = HALF * 2;
        const MIN_VAL = -MAX_VAL;

        pure def dist_to_zero(v: int) -> int {
            abs(v)
        }
        pure def is_balanced(a: int, b: int) -> bool =
            let diff = a - b in dist_to_zero(diff) <= HALF;

        state {
            x: int[MIN_VAL..MAX_VAL] = 0;
            y: int[MIN_VAL..MAX_VAL] = 0;
            done: bool = false;
        }

        action Shift(up: bool) {
            requires !done
                && (if up then x < MAX_VAL else x > MIN_VAL)
                && is_balanced(if up then x + 1 else x - 1, y);
            modifies x;
            if up {
                x += 1;
            } else {
                x -= 1;
            }
        }

        action SyncY() {
            requires !done && y != x;
            modifies y;
            y = x;
        }

        action Finish() {
            requires !done && dist_to_zero(x) == HALF && y == x;
            modifies done;
            done = true;
        }

        invariant AlwaysBalanced: is_balanced(x, y);
        reachable CanReachEdge: done && abs(x) == HALF;
        no_softlock NoSoftlock: AG (!done => EF done);
    "#;

    let prog = compile(src);
    let explicit = check_program(&prog, CheckConfig { max_states: 20_000 });
    let sym = check_program_symbolic(&prog, SymbolicConfig::default()).expect("symbolic");
    assert!(explicit.overall_pass, "explicit failed: {explicit:?}");
    assert!(sym.overall_pass, "symbolic failed: {sym:?}");
    assert_eq!(sym.reachable_states_exact, Some(explicit.states_explored as u128));
}

#[test]
fn hygienic_let_does_not_capture_quantifier_variable() {
    // `let tmp = k in forall k in Slot :: ...` — inner `k` is quantifier var, while `tmp`
    // must still refer to outer state/local `k`, NOT the quantifier var!
    let src = r#"
        enum Slot { S0, S1, S2 }
        state {
            active: set<Slot> = {S0};
            picked: Slot = S0;
        }
        action Flip() {
            requires true;
            modifies picked;
            picked = S1;
        }
        // When picked == S0: `let s = picked in exists picked in Slot :: (picked != s && s in active)`
        // must be true (witness picked=S1, s=S0 in active). When picked == S1: s=S1 not in active -> false!
        invariant CheckHygiene:
            (picked == S0) => (let s = picked in exists picked in Slot :: (picked != s && (s in active)));
    "#;
    let prog = compile(src);
    let explicit = check_program(&prog, CheckConfig { max_states: 1_000 });
    let sym = check_program_symbolic(&prog, SymbolicConfig::default()).expect("symbolic");
    assert!(explicit.overall_pass);
    assert!(sym.overall_pass);
}

#[test]
fn acyclicity_and_safety_gates_reject_invalid_stage_a_programs() {
    // 1. Cyclic const (I-Q1)
    let err = compile_err(
        r#"
        const A = B + 1;
        const B = A + 1;
        state { x: int[0..2] = 0; }
        "#,
    );
    assert!(err.contains("cyclic const"), "got: {err}");

    // 2. Mutual recursion in pure def (I-Q1)
    let err = compile_err(
        r#"
        pure def f(x: int) -> int { g(x) }
        pure def g(x: int) -> int { f(x) }
        state { x: int[0..2] = 0; }
        "#,
    );
    assert!(err.contains("cyclic pure def"), "got: {err}");

    // 3. Bare `int` rejected for state variable
    let err = compile_err(
        r#"
        state { x: int = 0; }
        "#,
    );
    assert!(err.contains("bounded"), "got: {err}");

    // 4. Cyclic `do` action calls (I-Q1)
    let err = compile_err(
        r#"
        state { x: int[0..2] = 0; }
        action A() { modifies x; do B(); }
        action B() { modifies x; do A(); }
        "#,
    );
    assert!(err.contains("cyclic action"), "got: {err}");

    // 5. `do` frame violation (I3: callee modifies y not in caller's modifies)
    let err = compile_err(
        r#"
        state { x: int[0..2] = 0; y: int[0..2] = 0; }
        action Helper() { modifies y; y +|= 1; }
        action Caller() { modifies x; do Helper(); }
        "#,
    );
    assert!(err.contains("modifies"), "got: {err}");

    // 6. `do` aliasing hazard (argument reads var mutated by callee)
    let err = compile_err(
        r#"
        state { x: int[0..4] = 0; y: int[0..4] = 0; }
        action AddToY(v: int[0..4]) { modifies x, y; x +|= 1; y +|= v; }
        action Caller() { modifies x, y; do AddToY(x); }
        "#,
    );
    assert!(err.contains("aliasing"), "got: {err}");
}

#[test]
fn sequential_do_action_composition_enforces_contracts_and_matches_symbolic() {
    // Passing case: Caller checks precondition before calling `do SpendGold(2)`.
    let ok_src = r#"
        state {
            gold: int[0..6] = 4;
            potions: int[0..3] = 0;
        }
        action SpendGold(cost: int[1..3]) {
            requires gold >= cost;
            modifies gold;
            ensures gold >= 0;
            gold -= cost;
        }
        action BuyPotion() {
            requires gold >= 2 && potions < 3;
            modifies gold, potions;
            do SpendGold(2);
            potions += 1;
        }
        invariant BudgetBound: gold + potions * 2 <= 4;
        reachable CanBuyTwo: potions == 2 && gold == 0;
    "#;
    let prog = compile(ok_src);
    let explicit = check_program(&prog, CheckConfig { max_states: 1_000 });
    let sym = check_program_symbolic(&prog, SymbolicConfig::default()).expect("symbolic");
    assert!(explicit.overall_pass);
    assert!(sym.overall_pass);
    assert_eq!(sym.reachable_states_exact, Some(explicit.states_explored as u128));

    // Failing case: Caller forgets `gold >= 2`, triggering SpendGold's `requires` assertion!
    let bad_src = r#"
        state {
            gold: int[0..6] = 1;
            potions: int[0..3] = 0;
        }
        action SpendGold(cost: int[1..3]) {
            requires gold >= cost;
            modifies gold;
            gold -= cost;
        }
        action RecklessBuy() {
            requires potions < 3;
            modifies gold, potions;
            do SpendGold(2);
            potions += 1;
        }
        invariant T: true;
    "#;
    let bad = compile(bad_src);
    let e_bad = check_program(&bad, CheckConfig { max_states: 1_000 });
    let s_bad = check_program_symbolic(&bad, SymbolicConfig::default()).expect("symbolic");
    assert!(!e_bad.runtime_errors.is_empty());
    assert!(!s_bad.runtime_errors.is_empty());
    assert!(e_bad.runtime_errors[0].trace_replayed);
    assert!(s_bad.runtime_errors[0].trace_replayed);
}

#[test]
fn nondeterministic_one_of_init_verifies_all_roots_and_replays_failing_root() {
    // 2 x 3 = 6 initial states. One root (start_hp = 0, shield = false) immediately softlocks!
    let src = r#"
        state {
            hp: int[0..4] = one_of { 0, 2, 4 };
            shield: bool = one_of { false, true };
            won: bool = false;
        }
        action HealWithShield() {
            requires shield && hp < 4 && !won;
            modifies hp;
            hp +|= 2;
        }
        action Win() {
            requires hp >= 2 && !won;
            modifies won;
            won = true;
        }
        invariant HpNonNeg: hp >= 0;
        no_softlock AllStartsWinnable: AG (!won => EF won);
    "#;
    let prog = compile(src);
    assert_eq!(prog.initial_states().len(), 6);

    let explicit = check_program(&prog, CheckConfig { max_states: 1_000 });
    let sym = check_program_symbolic(&prog, SymbolicConfig::default()).expect("symbolic");
    assert_eq!(sym.reachable_states_exact, Some(explicit.states_explored as u128));
    assert!(!explicit.overall_pass);
    assert!(!sym.overall_pass);

    let e_soft = explicit
        .properties
        .iter()
        .find(|p| p.name == "AllStartsWinnable")
        .unwrap();
    let s_soft = sym
        .properties
        .iter()
        .find(|p| p.name == "AllStartsWinnable")
        .unwrap();
    assert_eq!(e_soft.verdict, Verdict::Fail);
    assert_eq!(s_soft.verdict, Verdict::Fail);
    assert!(e_soft.trace_replayed, "explicit multi-root trace failed replay");
    assert!(s_soft.trace_replayed, "symbolic multi-root trace failed replay");

    // When `hp = one_of { 2, 4 }` (all starts can win), both explicit and symbolic pass!
    let fixed = compile(&src.replace("one_of { 0, 2, 4 }", "one_of { 2, 4 }"));
    let e_ok = check_program(&fixed, CheckConfig { max_states: 1_000 });
    let s_ok = check_program_symbolic(&fixed, SymbolicConfig::default()).expect("symbolic");
    assert!(e_ok.overall_pass);
    assert!(s_ok.overall_pass);
    assert_eq!(s_ok.reachable_states_exact, Some(e_ok.states_explored as u128));
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(48))]

    #[test]
    fn differential_oracle_pure_def_let_const_equals_inline_and_symbolic(
        cap in 2i64..=4,
        init_a in -2i64..=2,
        init_b in -2i64..=2,
        step_amt in 1i64..=2,
        inv_limit in 1i64..=4,
    ) {
        let lo = -cap;
        let a0 = init_a.clamp(lo, cap);
        let b0 = init_b.clamp(lo, cap);

        // Spec 1: uses `const`, `pure def`, `let`, `abs`, `do`, and `one_of`
        let factored = format!(
            r#"
            const CAP = {cap};
            const LO = -CAP;
            const STEP = {step_amt};

            pure def gap(u: int, v: int) -> int = abs(u - v);
            pure def within_limit(u: int, v: int) -> bool {{
                let g = gap(u, v) in g <= {inv_limit}
            }}

            state {{
                a: int[LO..CAP] = one_of {{ {a0}, 0 }};
                b: int[LO..CAP] = {b0};
                done: bool = false;
            }}

            action BumpA(d: int[1..2]) {{
                requires a + d <= CAP;
                modifies a;
                a += d;
            }}

            action MoveToward() {{
                requires !done && a < CAP && a + STEP <= CAP;
                modifies a;
                do BumpA(STEP);
            }}

            action MatchB() {{
                requires !done && b != a;
                modifies b;
                b = a;
            }}

            action Finish() {{
                requires !done && gap(a, b) == 0;
                modifies done;
                done = true;
            }}

            invariant GapBound: within_limit(a, b);
            reachable CanFinish: done;
            no_softlock NoSoftlock: AG (!done => EF done);
            "#
        );

        // Spec 2: manually inlined (no `const`, no `pure def`, no `let`, no `do`)
        let inlined = format!(
            r#"
            state {{
                a: int[{lo}..{cap}] = one_of {{ {a0}, 0 }};
                b: int[{lo}..{cap}] = {b0};
                done: bool = false;
            }}

            action BumpA(d: int[1..2]) {{
                requires a + d <= {cap};
                modifies a;
                a += d;
            }}

            action MoveToward() {{
                requires !done && a < {cap} && a + {step_amt} <= {cap};
                modifies a;
                assert a + {step_amt} <= {cap};
                a += {step_amt};
            }}

            action MatchB() {{
                requires !done && b != a;
                modifies b;
                b = a;
            }}

            action Finish() {{
                requires !done && abs(a - b) == 0;
                modifies done;
                done = true;
            }}

            invariant GapBound: abs(a - b) <= {inv_limit};
            reachable CanFinish: done;
            no_softlock NoSoftlock: AG (!done => EF done);
            "#
        );

        let p_fact = compile(&factored);
        let p_inl = compile(&inlined);

        let e_fact = check_program(&p_fact, CheckConfig { max_states: 10_000 });
        let e_inl = check_program(&p_inl, CheckConfig { max_states: 10_000 });
        let s_fact = check_program_symbolic(&p_fact, SymbolicConfig::default()).expect("symbolic");

        prop_assert_eq!(e_fact.states_explored, e_inl.states_explored);
        prop_assert_eq!(s_fact.reachable_states_exact, Some(e_fact.states_explored as u128));
        prop_assert_eq!(e_fact.overall_pass, e_inl.overall_pass);
        prop_assert_eq!(s_fact.overall_pass, e_fact.overall_pass);
        for ((pf, pi), ps) in e_fact
            .properties
            .iter()
            .zip(e_inl.properties.iter())
            .zip(s_fact.properties.iter())
        {
            prop_assert_eq!(&pf.verdict, &pi.verdict);
            prop_assert_eq!(&ps.verdict, &pf.verdict);
            prop_assert!(pf.trace_replayed);
            prop_assert!(ps.trace_replayed);
        }
    }
}
