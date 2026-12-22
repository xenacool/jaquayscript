//! End-to-end CLI tests for `jaquay builds`, `jaquay strings`, and dynamic-modifier SIVI certs (Issue #29).

use std::process::Command;

fn jaquay_bin() -> String {
    env!("CARGO_BIN_EXE_jaquay").to_string()
}

fn temp_jaq(name: &str, contents: &str) -> std::path::PathBuf {
    let dir = std::env::temp_dir().join("jaquay_builds_cli_tests");
    std::fs::create_dir_all(&dir).unwrap();
    let path = dir.join(name);
    std::fs::write(&path, contents).unwrap();
    path
}

#[test]
fn cli_builds_json_explicit_and_symbolic_agree_on_showcase() {
    let manifest_dir = std::path::PathBuf::from(env!("CARGO_MANIFEST_DIR"));
    let showcase = manifest_dir
        .parent()
        .unwrap()
        .parent()
        .unwrap()
        .join("examples/showcase/detective_checks_and_builds.jaq");

    let exp_out = Command::new(jaquay_bin())
        .args(["builds", "--json", showcase.to_str().unwrap()])
        .output()
        .expect("run jaquay builds");
    assert!(
        exp_out.status.success(),
        "jaquay builds failed: {}",
        String::from_utf8_lossy(&exp_out.stderr)
    );
    let exp_json: serde_json::Value =
        serde_json::from_slice(&exp_out.stdout).expect("valid builds JSON");

    let sym_out = Command::new(jaquay_bin())
        .args(["builds", "--symbolic", "--json", showcase.to_str().unwrap()])
        .output()
        .expect("run jaquay builds --symbolic");
    assert!(
        sym_out.status.success(),
        "jaquay builds --symbolic failed: {}",
        String::from_utf8_lossy(&sym_out.stderr)
    );
    let sym_json: serde_json::Value =
        serde_json::from_slice(&sym_out.stdout).expect("valid symbolic builds JSON");

    assert_eq!(exp_json["builds"].as_array().unwrap().len(), 3);
    assert_eq!(sym_json["builds"].as_array().unwrap().len(), 3);
    for i in 0..3 {
        assert_eq!(
            exp_json["builds"][i]["reachable_states"],
            sym_json["builds"][i]["reachable_states"]
        );
        assert_eq!(
            exp_json["builds"][i]["reachable_passive_ids"],
            sym_json["builds"][i]["reachable_passive_ids"]
        );
        let exp_chains = exp_json["builds"][i]["chains"].as_array().unwrap();
        let sym_chains = sym_json["builds"][i]["chains"].as_array().unwrap();
        assert_eq!(exp_chains.len(), sym_chains.len());
        for (ec, sc) in exp_chains.iter().zip(sym_chains.iter()) {
            assert_eq!(ec["chain_name"], sc["chain_name"]);
            assert_eq!(ec["verdict"], sc["verdict"]);
            if ec["verdict"] == "satisfiable" {
                let exp_w = ec["witness_trace"].as_array().map(|a| a.len()).unwrap_or(0);
                let sym_w = sc["witness_trace"].as_array().map(|a| a.len()).unwrap_or(0);
                assert_eq!(
                    exp_w > 0,
                    sym_w > 0,
                    "symbolic witness emptiness mismatch on build {} chain {}: exp={:?} sym={:?}",
                    i,
                    ec["chain_name"],
                    ec["witness_trace"],
                    sc["witness_trace"]
                );
            }
        }
    }

    // Verify `jaquay strings --format json` annotates passive/antipassive lines!
    let str_out = Command::new(jaquay_bin())
        .args(["strings", showcase.to_str().unwrap(), "--format", "json"])
        .output()
        .expect("run jaquay strings");
    assert!(str_out.status.success());
    let rows: Vec<serde_json::Value> =
        serde_json::from_slice(&str_out.stdout).expect("valid strings JSON");
    assert!(
        rows.iter()
            .any(|r| r["line_id"] == "morgue_enc_low" && r["passive_check"] == "antipassive:Encyclopedia")
    );
    assert!(
        rows.iter()
            .any(|r| r["line_id"] == "morgue_logic_high" && r["passive_check"] == "passive:Logic")
    );
}

#[test]
fn cli_builds_json_catches_unreachable_antipassive_and_impossible_chain() {
    let src = r#"
region Hub;
state {
    loc: region = Hub;
    skill: int[1..5] = 2;
    done: bool = false;
}
build Low { skill = 2 };
build High { skill = 5 };
action Decrease() {
    requires !done && skill > 1;
    modifies skill;
    skill -= 1;
}
title: Scene
location: Hub
requires: !done
modifies: done
---
<<antipassive UnreachableZero when skill <= 0>>
Voice: Never fires.
<<endantipassive>>
<<antipassive SkillVoice when skill <= 2>>
Voice: Low skill.
<<endantipassive>>
<<passive SkillVoice when skill >= 5>>
Voice: High skill.
<<endpassive>>
<<set done = true>>
===
chain ImpossibleUpward: antipassive(SkillVoice) -> passive(SkillVoice);
"#;
    let path = temp_jaq("impossible_chain.jaq", src);
    let out = Command::new(jaquay_bin())
        .args(["builds", "--json", path.to_str().unwrap()])
        .output()
        .expect("run jaquay builds");
    let _ = std::fs::remove_file(&path);

    assert!(
        !out.status.success(),
        "jaquay builds should exit non-zero on unreachable antipassive / impossible chain"
    );
    let json: serde_json::Value = serde_json::from_slice(&out.stdout).expect("valid JSON");
    assert_eq!(
        json["unreachable_antipassives"],
        serde_json::json!(["UnreachableZero"])
    );
    assert_eq!(
        json["unsatisfiable_chains"],
        serde_json::json!(["ImpossibleUpward"])
    );
}

#[test]
fn cli_stats_emit_cert_and_verify_cert_with_dynamic_check_modifiers() {
    let src = r#"
region Lab;
state {
    loc: region = Lab;
    has_lens: bool = false;
    done: bool = false;
    won: bool = false;
}
action TakeLens() {
    requires !has_lens && !done;
    modifies has_lens;
    has_lens = true;
}
title: Check
location: Lab
requires: !done
modifies: done, won
---
<<red_check Inspect prob 1/3 mod +1/3 "Lens" when has_lens>>
    <<pass>>
        <<set done = true>>
        <<set won = true>>
    <<fail>>
        <<set done = true>>
    <<endcheck>>
===
"#;
    let jaq_path = temp_jaq("dyn_cert.jaq", src);
    let cert_path = std::env::temp_dir().join("jaquay_builds_cli_tests/dyn_cert.json");

    let stats_out = Command::new(jaquay_bin())
        .args([
            "stats",
            jaq_path.to_str().unwrap(),
            "--target",
            "won",
            "--emit-cert",
            cert_path.to_str().unwrap(),
            "--json",
        ])
        .output()
        .expect("run jaquay stats");
    assert!(
        stats_out.status.success(),
        "jaquay stats failed: {}",
        String::from_utf8_lossy(&stats_out.stderr)
    );
    let sjson: serde_json::Value = serde_json::from_slice(&stats_out.stdout).expect("stats JSON");
    let mdp_max_lo = sjson["target_summary"]["mdp_max"]["lo"].as_f64().unwrap();
    let mdp_min_lo = sjson["target_summary"]["mdp_min"]["lo"].as_f64().unwrap();
    assert!((mdp_max_lo - (2.0 / 3.0)).abs() < 1e-6);
    assert!((mdp_min_lo - (1.0 / 3.0)).abs() < 1e-6);

    let ver_out = Command::new(jaquay_bin())
        .args([
            "verify-cert",
            cert_path.to_str().unwrap(),
            "--backend",
            "rust",
            "--json",
        ])
        .output()
        .expect("run jaquay verify-cert");
    let _ = std::fs::remove_file(&jaq_path);
    let _ = std::fs::remove_file(&cert_path);
    assert!(
        ver_out.status.success(),
        "jaquay verify-cert failed: {}",
        String::from_utf8_lossy(&ver_out.stderr)
    );
    let vjson: serde_json::Value = serde_json::from_slice(&ver_out.stdout).expect("verify JSON");
    assert_eq!(vjson["all_valid"], serde_json::json!(true));
}

#[test]
fn presenter_and_save_json_round_trip_dynamic_modifiers_and_multi_trigger_locks() {
    use jaquay_ir::{CheckLockState, TransitionLabel, compile_program, step_all_enabled};
    use jaquay_lang::parse_program;
    use jaquay_runtime::{
        ActiveCheckModifier, DialoguePresenter, PresenterCheckStatus, load_state_json,
        save_state_json,
    };

    let src = r#"
region Room;
state {
    loc: region = Room;
    skill: int[1..2] = 1;
    has_clue: bool = false;
    rest_count: int[0..1] = 0;
    solved: bool = false;
}
action GrabClue() {
    requires !solved && !has_clue;
    modifies has_clue;
    has_clue = true;
}
title: Desk
location: Room
requires: !solved
modifies: solved
---
-> Inspect lock <<white_check Lock on skill prob 1/3 reopen_on_mods>>
    <<mod +1/3 "Magnifying glass" when has_clue>>
    <<reopen_on rest_count>>
    <<pass>>
        <<set solved = true>>
    <<fail>>
        Narrator: Jammed.
    <<endcheck>>
-> Leave
    Narrator: Bye.
===
"#;
    let ast = parse_program(src).unwrap();
    let prog = compile_program(&ast).unwrap();
    let mut pres = DialoguePresenter::from_program(prog.clone());
    pres.enter_dialogue_by_title("Desk").unwrap();
    let c0 = pres.choices();
    assert!(c0[0].available);
    assert_eq!(c0[0].check_pass_prob, Some((1, 3)));
    assert!(c0[0].active_modifiers.is_empty());

    pres.choose_with_outcomes(0, &["Lock::Fail"]).unwrap();
    let locked = pres.world_state().clone();
    assert_eq!(
        locked.check_locks[0],
        CheckLockState::LockedWithTriggers {
            watermark: 1,
            bool_mask: 0,
            int_snaps: vec![0],
        }
    );

    // SaveState round-trip preserves LockedWithTriggers identically
    let json = save_state_json(&prog, &locked);
    let loaded = load_state_json(&prog, &json).expect("save round-trip succeeds");
    assert_eq!(loaded, locked);

    // Re-enter Desk -> locked
    pres.enter_dialogue_by_title("Desk").unwrap();
    assert!(!pres.choices()[0].available);
    assert!(matches!(
        pres.choices()[0].check_status,
        Some(PresenterCheckStatus::LockedUntilWatermark { locked_at: 1, .. })
    ));
    pres.choose(1).unwrap();

    // Gain clue -> reopened with updated live pass_prob (2/3) & active modifier tooltip
    let st = pres.world_state().clone();
    let clue_step = step_all_enabled(&prog, &st)
        .into_iter()
        .find(|s| matches!(s.label, TransitionLabel::Action { action_id: 0, .. }))
        .unwrap();
    pres.set_world_state(clue_step.next_state);
    pres.enter_dialogue_by_title("Desk").unwrap();
    let c1 = pres.choices();
    assert!(c1[0].available);
    assert_eq!(c1[0].check_pass_prob, Some((2, 3)));
    assert_eq!(
        c1[0].active_modifiers,
        vec![ActiveCheckModifier {
            delta_num: 1,
            delta_den: 3,
            label: Some("Magnifying glass".into()),
        }]
    );
}
