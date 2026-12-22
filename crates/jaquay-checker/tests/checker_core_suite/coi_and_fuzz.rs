// Differential verification oracles for Stage 1:
//   - I-R1: Exact Cone-of-Influence (`tracks_visited`) bisimulation equivalence against unpruned BFS
//   - I-R2: Guided fuzzing & sound local-component softlock probing (replayed Fail, never false Pass)

use jaquay_checker::{CheckConfig, FuzzConfig, Verdict, check_program, check_program_with_fuzz};
use jaquay_ir::compile_program;
use jaquay_lang::parse_program;
use std::path::PathBuf;

fn repo_path(rel: &str) -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("../..")
        .join(rel)
}

#[test]
fn coi_visited_nodes_pruning_matches_unpruned_verdicts_across_all_examples() {
    let cases = [
        ("examples/mini_jaquays/dungeon.jaq", true),
        ("examples/mini_jaquays/dungeon_softlock_bug.jaq", true),
        ("examples/clockwork_tower/tower.jaq", true),
        ("examples/clockwork_tower/tower_softlock_bug.jaq", true),
        ("examples/sunken_reliquary/reliquary.jaq", true),
        ("examples/sunken_reliquary/reliquary_softlock_bug.jaq", true),
    ];

    for (rel, expect_smaller) in cases {
        let src = std::fs::read_to_string(repo_path(rel)).expect("read example");
        let ast = parse_program(&src).expect("parse");
        let pruned_prog = compile_program(&ast).expect("compile");

        // Unpruned baseline: force every node to track `visited_nodes` bit.
        let mut unpruned_prog = pruned_prog.clone();
        for n in &mut unpruned_prog.nodes {
            n.tracks_visited = true;
        }

        let cfg = CheckConfig { max_states: 100_000 };
        let r_pruned = check_program(&pruned_prog, cfg);
        let r_full = check_program(&unpruned_prog, cfg);

        assert!(!r_pruned.truncated, "{rel} pruned truncated");
        assert!(!r_full.truncated, "{rel} unpruned truncated");
        assert_eq!(
            r_pruned.overall_pass, r_full.overall_pass,
            "{rel}: overall_pass diverged"
        );
        assert_eq!(
            r_pruned.unreachable_nodes, r_full.unreachable_nodes,
            "{rel}: unreachable_nodes diverged"
        );
        assert_eq!(
            r_pruned.unreachable_actions, r_full.unreachable_actions,
            "{rel}: unreachable_actions diverged"
        );
        assert_eq!(
            r_pruned.unreachable_choices, r_full.unreachable_choices,
            "{rel}: unreachable_choices diverged"
        );
        assert_eq!(r_pruned.properties.len(), r_full.properties.len());
        for (p1, p2) in r_pruned.properties.iter().zip(r_full.properties.iter()) {
            assert_eq!(p1.name, p2.name);
            assert_eq!(
                p1.verdict, p2.verdict,
                "{rel}: property '{}' verdict diverged ({:?} vs {:?})",
                p1.name, p1.verdict, p2.verdict
            );
        }
        if expect_smaller {
            assert!(
                r_pruned.states_explored < r_full.states_explored,
                "{rel}: expected COI pruning to shrink states ({} vs {})",
                r_pruned.states_explored,
                r_full.states_explored
            );
        }
    }
}

#[test]
fn coi_pruning_still_reports_unreachable_dialogue_nodes_accurately() {
    let src = r#"
region Hub, Locked;
state {
    loc: region = Hub;
    done: bool = false;
}
navmap {
    edge Hub -> Locked when false;
}
action Finish() {
    requires !done;
    modifies done;
    done = true;
}
title: LiveNpc
location: Hub
---
Npc: Hello!
===
title: DeadNpc
location: Locked
---
Ghost: Never reached.
===
invariant AlwaysOk: true;
"#;
    let ast = parse_program(src).expect("parse");
    let prog = compile_program(&ast).expect("compile");
    assert!(!prog.nodes[0].tracks_visited);
    assert!(!prog.nodes[1].tracks_visited);

    let report = check_program(&prog, CheckConfig { max_states: 1000 });
    assert!(report.overall_pass);
    assert_eq!(report.unreachable_nodes, vec!["DeadNpc".to_string()]);
}

#[test]
fn guided_fuzz_fallback_upgrades_truncated_softlock_to_replayed_fail() {
    // Dungeon softlock bug truncated at only 15 states (exhaustive check hits BoundedUnknown)
    let bug_src = std::fs::read_to_string(repo_path(
        "examples/mini_jaquays/dungeon_softlock_bug.jaq",
    ))
    .unwrap();
    let prog = compile_program(&parse_program(&bug_src).unwrap()).unwrap();

    let report = check_program_with_fuzz(
        &prog,
        CheckConfig { max_states: 15 },
        Some(FuzzConfig {
            max_steps: 4_000,
            max_restarts: 80,
            seed: 42,
            ..FuzzConfig::default()
        }),
    );
    assert!(report.truncated);
    assert!(!report.overall_pass);
    let aw = report
        .properties
        .iter()
        .find(|p| p.name == "AlwaysWinnable")
        .expect("AlwaysWinnable present");
    assert_eq!(aw.verdict, Verdict::Fail, "fuzzer must catch softlock: {aw:?}");
    assert!(aw.trace_replayed, "softlock counterexample must replay cleanly");

    // Also test Reliquary draw-order softlock truncated at 25 states!
    let rel_bug = std::fs::read_to_string(repo_path(
        "examples/sunken_reliquary/reliquary_softlock_bug.jaq",
    ))
    .unwrap();
    let rel_prog = compile_program(&parse_program(&rel_bug).unwrap()).unwrap();
    let rel_rep = check_program_with_fuzz(
        &rel_prog,
        CheckConfig { max_states: 25 },
        Some(FuzzConfig {
            max_steps: 5_000,
            max_restarts: 100,
            seed: 7,
            softlock_probe_budget: 12_000,
            softlock_probe_interval: 5,
            ..FuzzConfig::default()
        }),
    );
    assert!(rel_rep.truncated);
    let rel_aw = rel_rep
        .properties
        .iter()
        .find(|p| p.name == "AlwaysWinnable")
        .unwrap();
    assert_eq!(
        rel_aw.verdict,
        Verdict::Fail,
        "fuzzer must prove Reliquary draw-order softlock even under truncation: {rel_aw:?}"
    );
    assert!(rel_aw.trace_replayed);
}

#[test]
fn guided_fuzz_fallback_never_promotes_bounded_unknown_to_pass() {
    let clean_src =
        std::fs::read_to_string(repo_path("examples/mini_jaquays/dungeon.jaq")).unwrap();
    let prog = compile_program(&parse_program(&clean_src).unwrap()).unwrap();

    let report = check_program_with_fuzz(
        &prog,
        CheckConfig { max_states: 10 },
        Some(FuzzConfig {
            max_steps: 2_000,
            max_restarts: 40,
            seed: 99,
            ..FuzzConfig::default()
        }),
    );
    assert!(report.truncated);
    assert!(
        !report.overall_pass,
        "truncated check with clean fuzzing MUST still fail closed (I-R2)"
    );
    for p in &report.properties {
        assert_ne!(
            p.verdict,
            Verdict::Fail,
            "clean dungeon must have zero false-positive fuzz findings: {p:?}"
        );
        if p.kind == "invariant" || p.kind == "no_softlock" {
            assert_eq!(
                p.verdict,
                Verdict::BoundedUnknown,
                "truncated universal property '{}' must remain BoundedUnknown, never Pass",
                p.name
            );
        }
    }
}
