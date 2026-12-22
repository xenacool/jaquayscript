use jaquay_checker::{CheckConfig, Verdict, check_program};
use jaquay_ir::compile_program;
use jaquay_lang::parse_program;

fn run_check(src: &str, max_states: usize) -> jaquay_checker::CheckReport {
    let ast = parse_program(src).expect("spec should parse");
    let ir = compile_program(&ast).expect("spec should compile");
    check_program(&ir, CheckConfig { max_states })
}

#[test]
fn probe_clean_dungeon_passes_all_properties() {
    let src = include_str!("../../../../examples/mini_jaquays/dungeon.jaq");
    let rep = run_check(src, 100_000);
    assert!(rep.overall_pass, "expected clean dungeon to pass: {rep:#?}");
    assert!(!rep.truncated);
    assert!(rep.assumptions.is_empty());
    assert!(rep.runtime_errors.is_empty());
    assert!(rep.properties.iter().all(|p| p.verdict == Verdict::Pass && p.trace_replayed));
}

#[test]
fn probe_softlock_bug_detected_and_trace_replayed() {
    let src = include_str!("../../../../examples/mini_jaquays/dungeon_softlock_bug.jaq");
    let rep = run_check(src, 100_000);
    assert!(!rep.overall_pass);
    let softlock = rep
        .properties
        .iter()
        .find(|p| p.name == "AlwaysWinnable")
        .expect("AlwaysWinnable property present");
    assert_eq!(softlock.verdict, Verdict::Fail);
    assert!(softlock.trace_replayed, "softlock counterexample must replay in kernel");
    assert!(
        softlock
            .trace
            .iter()
            .any(|s| s.action.contains("Buy the fancy hat")),
        "counterexample must pinpoint the cosmetic hat choice"
    );
}

#[test]
fn probe_fail_closed_when_state_budget_truncated_i5() {
    let src = include_str!("../../../../examples/mini_jaquays/dungeon.jaq");
    let rep = run_check(src, 5);
    assert!(rep.truncated);
    assert!(!rep.overall_pass, "Hard-Core I5: truncated search MUST NOT pass");
    for name in ["VaultGuarded", "AlwaysWinnable", "LeverFairProgress"] {
        let prop = rep.properties.iter().find(|p| p.name == name).unwrap();
        assert_eq!(
            prop.verdict,
            Verdict::BoundedUnknown,
            "universal property {name} must fail closed as BoundedUnknown under truncation"
        );
    }
}

#[test]
fn probe_static_frame_violation_rejected_i3() {
    let bad_action = r#"
region A;
state { loc: region = A; x: bool = false; y: bool = false; }
action Sneaky() {
    modifies x;
    x = true;
    y = true;
}
"#;
    let ast = parse_program(bad_action).unwrap();
    let err = compile_program(&ast).expect_err("mutating undeclared y must fail compile");
    assert!(err.to_string().contains("modifies"), "got: {err}");

    let bad_dialogue = r#"
region A;
state { loc: region = A; gold: int[0..10] = 5; }
title: Thief
location: A
modifies:
---
Thief: Yoink!
<<set gold -= 5>>
===
"#;
    let ast2 = parse_program(bad_dialogue).unwrap();
    let err2 = compile_program(&ast2).expect_err("dialogue <<set>> outside modifies must fail");
    assert!(err2.to_string().contains("modifies"), "got: {err2}");
}

#[test]
fn probe_bounds_overflow_caught_with_replayed_trace_i2() {
    let src = r#"
region A;
state { loc: region = A; gold: int[0..10] = 8; }
action Overshoot() {
    requires gold < 10;
    modifies gold;
    gold += 5;
}
invariant GoldBounded: gold <= 10;
"#;
    let rep = run_check(src, 1000);
    assert!(!rep.overall_pass);
    assert_eq!(rep.runtime_errors.len(), 1);
    assert!(rep.runtime_errors[0].detail.contains("BoundsOverflow"));
    assert!(rep.runtime_errors[0].trace_replayed);
}

#[test]
fn probe_non_exhaustive_host_outcome_rejected() {
    let src = r#"
enum Duel { Win, Lose, Flee }
region A;
state { loc: region = A; won: bool = false; }
host action Fight() -> Duel {
    modifies won;
    match outcome {
        Win => { won = true; }
        Lose => { won = false; }
    }
}
"#;
    let ast = parse_program(src).unwrap();
    let err = compile_program(&ast).expect_err("missing Flee arm must fail compile");
    assert!(err.to_string().contains("Flee"), "got: {err}");
}

#[test]
fn probe_detour_stack_overflow_caught_i4() {
    let src = r#"
region A;
state { loc: region = A; }
title: Recurse
location: A
modifies:
---
NPC: Deeper...
<<detour Recurse>>
===
"#;
    let rep = run_check(src, 1000);
    assert!(!rep.overall_pass);
    assert_eq!(rep.runtime_errors.len(), 1);
    assert!(rep.runtime_errors[0].detail.contains("DetourStackOverflow"));
    assert!(rep.runtime_errors[0].trace_replayed);
}

#[test]
fn probe_ltl_weak_vs_strong_fairness_dual_polarity() {
    // Classic formal-methods discriminator between WF and SF:
    // `Toggle` alternates `ready` true <-> false forever.
    // `Finish` is ONLY enabled when `ready && !done`.
    // Therefore along the Toggle loop, `Finish` is enabled INFINITELY OFTEN (not continuously!).
    // - No fairness:     `eventually done` MUST FAIL (lasso on Toggle cycle).
    // - weak_fair(Finish):  `eventually done` MUST STILL FAIL (Finish is disabled half the time!).
    // - strong_fair(Finish): `eventually done` MUST PASS!
    let src = r#"
region A;
state {
    loc: region = A;
    ready: bool = false;
    done: bool = false;
}
action Toggle() {
    requires !done;
    modifies ready;
    ready = !ready;
}
action Finish() {
    requires ready && !done;
    modifies done;
    done = true;
}
temporal NoFair: eventually done;
temporal WeakFairOnly: weak_fair(Finish) => eventually done;
temporal StrongFairPasses: strong_fair(Finish) => eventually done;
"#;
    let rep = run_check(src, 1000);
    let no_fair = rep.properties.iter().find(|p| p.name == "NoFair").unwrap();
    let wf_only = rep
        .properties
        .iter()
        .find(|p| p.name == "WeakFairOnly")
        .unwrap();
    let sf_pass = rep
        .properties
        .iter()
        .find(|p| p.name == "StrongFairPasses")
        .unwrap();

    assert_eq!(no_fair.verdict, Verdict::Fail);
    assert!(!no_fair.cycle.is_empty(), "NoFair should emit a lasso cycle");
    assert!(no_fair.trace_replayed);

    assert_eq!(
        wf_only.verdict,
        Verdict::Fail,
        "WF must NOT eliminate a cycle where Finish is periodically disabled!"
    );
    assert!(!wf_only.cycle.is_empty());
    assert!(wf_only.trace_replayed);

    assert_eq!(
        sf_pass.verdict,
        Verdict::Pass,
        "SF MUST eliminate the cycle where Finish is enabled infinitely often!"
    );
}

#[test]
fn probe_ensures_violation_and_honest_assumptions_i6() {
    let src = r#"
region A;
state { loc: region = A; gold: int[0..10] = 5; }
title: BadMerchant
location: A
ensures: gold == old(gold)
modifies: gold
---
<<assume gold >= 5>>
Merchant: Surprise tax!
<<set gold -= 2>>
===
"#;
    let rep = run_check(src, 1000);
    assert!(!rep.overall_pass);
    assert_eq!(rep.assumptions.len(), 1, "Hard-Core I6: assume must be tracked");
    assert_eq!(rep.runtime_errors.len(), 1);
    assert!(rep.runtime_errors[0].detail.contains("EnsuresFailed"));
    assert!(rep.runtime_errors[0].trace_replayed);
}
