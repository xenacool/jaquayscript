// Property-based and adversarial verification oracles for `sample ... from ...`
// (sampling without replacement).

use jaquay_checker::{CheckConfig, Verdict, check_program};
use jaquay_ir::{
    TransitionLabel, Value, available_action_picks, compile_program,
    execute_specific_action_sampled, execute_specific_action_with_picks, step_all_enabled,
};
use jaquay_lang::parse_program;
use proptest::prelude::*;
use std::collections::BTreeSet;

fn build_pool_program(n_items: usize, init_mask: u8, with_else: bool) -> String {
    let names: Vec<String> = (0..n_items).map(|i| format!("T{i}")).collect();
    let init_elems: Vec<String> = (0..n_items)
        .filter(|i| ((init_mask >> i) & 1) != 0)
        .map(|i| format!("T{i}"))
        .collect();
    let else_part = if with_else {
        " else { empty_hit = true; }"
    } else {
        ""
    };
    let init_count = init_elems.len();
    format!(
        r#"
enum Tok {{ {} }}
region Hub;
state {{
    loc: region = Hub;
    pool: set<Tok> = {{{}}};
    drawn: set<Tok> = {{}};
    empty_hit: bool = false;
}}
action Draw() {{
    requires !empty_hit;
    modifies pool, drawn, empty_hit;
    sample t from pool {{
        drawn = drawn union {{t}};
    }}{else_part}
}}
invariant Disjoint: is_empty(pool intersect drawn);
invariant Conserved: card(pool) + card(drawn) == {init_count};
transition_invariant Monotonic: (pool' subset pool) && (drawn subset drawn');
"#,
        names.join(", "),
        init_elems.join(", ")
    )
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(64))]

    /// Invariants I-S1, I-S2, I-S3:
    /// For any finite pool subset of size 1..=8 and any seed:
    /// - `available_action_picks` exposes the exact elements currently in `pool`.
    /// - Draining the pool via `execute_specific_action_sampled` produces a duplicate-free
    ///   permutation of the initial subset, strictly shrinking `pool` by 1 per step, and
    ///   every step is in `step_all_enabled`.
    /// - `execute_specific_action_with_picks` fails closed on any already-drawn element.
    /// - Sampling is deterministic given identical `(state, rng_state)`.
    #[test]
    fn proptest_sample_without_replacement_laws(
        n_items in 1usize..=8,
        raw_mask in 1u8..=255u8,
        seed in any::<u64>(),
    ) {
        let domain_mask = if n_items == 8 { u8::MAX } else { (1u8 << n_items) - 1 };
        let init_mask = raw_mask & domain_mask;
        prop_assume!(init_mask != 0);

        let src = build_pool_program(n_items, init_mask, true);
        let ast = parse_program(&src).expect("parse");
        let prog = compile_program(&ast).expect("compile");

        let mut expected_remaining: BTreeSet<u16> = (0..n_items)
            .filter(|i| ((init_mask >> i) & 1) != 0)
            .map(|i| i as u16)
            .collect();
        let initial_len = expected_remaining.len();

        let mut state = prog.initial_state();
        let mut rng = seed;
        let mut drawn_order: Vec<u16> = Vec::new();

        while !expected_remaining.is_empty() {
            // 1. Exact witness enumeration matches remaining pool
            let avail = available_action_picks(&prog, &state, 0, &[], None).expect("avail");
            let avail_vids: BTreeSet<u16> = avail.iter().map(|p| p[0].1).collect();
            prop_assert_eq!(avail_vids, expected_remaining.clone());

            // 2. Determinism check: running sampled twice from identical (state, rng) matches
            let mut rng_copy = rng;
            let step1 = execute_specific_action_sampled(&prog, &state, 0, &[], None, &mut rng)
                .expect("sampled draw");
            let step2 = execute_specific_action_sampled(&prog, &state, 0, &[], None, &mut rng_copy)
                .expect("sampled draw repeat");
            prop_assert_eq!(rng, rng_copy);
            prop_assert_eq!(&step1.label, &step2.label);
            prop_assert_eq!(&step1.next_state, &step2.next_state);

            // 3. Parity invariant I-S2: sampled transition is in canonical `step_all_enabled`
            let all_enabled = step_all_enabled(&prog, &state);
            prop_assert!(
                all_enabled
                    .iter()
                    .any(|s| s.label == step1.label && s.next_state == step1.next_state),
                "sampled step must belong to verified transition relation"
            );

            let TransitionLabel::Action { picks, .. } = &step1.label else {
                prop_assert!(false, "expected Action transition");
                unreachable!();
            };
            prop_assert_eq!(picks.len(), 1);
            let (eid, vid) = picks[0];
            prop_assert!(expected_remaining.remove(&vid), "duplicate draw of {vid}!");
            drawn_order.push(vid);

            state = step1.next_state;

            // 4. Disjointness & conservation on bitsets
            let Value::Set(pool_bits) = state.vars[1] else { unreachable!() };
            let Value::Set(drawn_bits) = state.vars[2] else { unreachable!() };
            prop_assert!((pool_bits & drawn_bits).is_empty());
            prop_assert_eq!(
                (pool_bits.count_ones() + drawn_bits.count_ones()) as usize,
                initial_len
            );

            // 5. Fail-closed duplicate pick rejection: requesting `vid` again MUST fail
            if !expected_remaining.is_empty() {
                let dup = execute_specific_action_with_picks(
                    &prog,
                    &state,
                    0,
                    &[],
                    None,
                    &[(eid, vid)],
                );
                prop_assert!(dup.is_err(), "duplicate pick of removed element must fail closed");
            }
        }

        prop_assert_eq!(drawn_order.len(), initial_len);

        // Next call hits the `else` branch cleanly without error
        let empty_step = execute_specific_action_sampled(&prog, &state, 0, &[], None, &mut rng)
            .expect("else branch on empty pool");
        prop_assert!(empty_step.violation.is_none());
        prop_assert_eq!(empty_step.next_state.vars[3], Value::Bool(true));
    }
}

#[test]
fn sample_compile_time_rejects_unmodified_pool_and_non_set_pool() {
    let missing_mod = r#"
enum Card { A, B }
region Hub;
state {
    loc: region = Hub;
    deck: set<Card> = {A, B};
}
action BadDraw() {
    modifies loc;
    sample c from deck { }
}
"#;
    let ast = parse_program(missing_mod).expect("parses");
    let err = compile_program(&ast).expect_err("must reject pool omitted from modifies");
    assert!(err.to_string().contains("modifies"), "{err}");

    let non_set = r#"
region Hub;
state {
    loc: region = Hub;
    hp: int[0..5] = 3;
}
action BadDraw() {
    modifies hp;
    sample c from hp { }
}
"#;
    let ast2 = parse_program(non_set).expect("parses");
    let err2 = compile_program(&ast2).expect_err("must reject non-set pool");
    assert!(err2.to_string().contains("set<Enum>"), "{err2}");
}

#[test]
fn sample_empty_without_else_fails_closed_in_model_checker() {
    let src = build_pool_program(2, 0b11, false);
    let ast = parse_program(&src).expect("parse");
    let prog = compile_program(&ast).expect("compile");
    let report = check_program(&prog, CheckConfig { max_states: 1000 });
    assert!(
        !report.overall_pass && !report.runtime_errors.is_empty(),
        "empty sample without else must trigger ChooseNoWitness runtime violation"
    );
    assert!(
        report.runtime_errors[0]
            .detail
            .contains("ChooseNoWitness"),
        "{:?}",
        report.runtime_errors
    );
}

#[test]
fn sample_where_clause_filters_pool_and_falls_back_to_else() {
    let src = r#"
enum Card { Safe1, Safe2, Trap }
region Hub;
state {
    loc: region = Hub;
    deck: set<Card> = {Safe1, Safe2, Trap};
    drawn: set<Card> = {};
    no_safe_left: bool = false;
}
action DrawSafe() {
    requires !no_safe_left;
    modifies deck, drawn, no_safe_left;
    sample c from deck where c != Trap {
        drawn = drawn union {c};
    } else {
        no_safe_left = true;
    }
}
invariant NeverDrawsTrap: Trap !in drawn;
invariant Conservation: card(deck) + card(drawn) == 3;
reachable ExhaustsSafeCards: EF (no_safe_left && (Trap in deck) && (card(drawn) == 2));
"#;
    let ast = parse_program(src).expect("parse");
    let prog = compile_program(&ast).expect("compile");
    let report = check_program(&prog, CheckConfig { max_states: 1000 });
    assert!(report.overall_pass, "report: {report:?}");
    assert!(report.properties.iter().all(|p| p.verdict == Verdict::Pass));
}
