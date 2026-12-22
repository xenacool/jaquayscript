//! End-to-end CLI tests for Issue #26 (`jaquay check --audit-phases` explicit + `--symbolic`,
//! `jaquay blindspots` phase mutation audits, and `examples/showcase/blood_moon_chapel.jaq`).

use serde_json::Value as Json;
use std::path::PathBuf;
use std::process::Command;

fn jaquay_bin() -> &'static str {
    env!("CARGO_BIN_EXE_jaquay")
}

fn repo_root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .unwrap()
        .parent()
        .unwrap()
        .to_path_buf()
}

#[test]
fn cli_blood_moon_chapel_audit_phases_and_blindspots() {
    let example = repo_root().join("examples/showcase/blood_moon_chapel.jaq");

    // 1. Explicit `jaquay check --audit-phases --json`
    let out_exp = Command::new(jaquay_bin())
        .args(["check", "--audit-phases", "--json"])
        .arg(&example)
        .output()
        .expect("run jaquay check --audit-phases");
    assert!(
        out_exp.status.success(),
        "explicit phase audit must pass: {}",
        String::from_utf8_lossy(&out_exp.stderr)
    );
    let json_exp: Json = serde_json::from_slice(&out_exp.stdout).expect("valid JSON");
    assert_eq!(json_exp["overall_pass"], Json::Bool(true));
    assert_eq!(json_exp["symbolic"], Json::Bool(false));
    assert_eq!(json_exp["phase_mutations"].as_array().unwrap().len(), 2);
    assert!(json_exp["unannotated_lockouts"].as_array().unwrap().is_empty());
    assert!(
        json_exp["cosmetic_boundaries"].as_array().unwrap().is_empty(),
        "every phase boundary in blood_moon_chapel.jaq mutates spatial/node/actor state: {json_exp}"
    );

    // 2. Symbolic `jaquay check --audit-phases --symbolic --json`
    let out_sym = Command::new(jaquay_bin())
        .args(["check", "--audit-phases", "--symbolic", "--json"])
        .arg(&example)
        .output()
        .expect("run jaquay check --audit-phases --symbolic");
    assert!(
        out_sym.status.success(),
        "symbolic phase audit must pass: {}",
        String::from_utf8_lossy(&out_sym.stderr)
    );
    let json_sym: Json = serde_json::from_slice(&out_sym.stdout).expect("valid JSON");
    assert_eq!(json_sym["overall_pass"], Json::Bool(true));
    assert_eq!(json_sym["symbolic"], Json::Bool(true));

    // 3. `jaquay blindspots --json` surfaces `phase_audits`
    let out_bs = Command::new(jaquay_bin())
        .args(["blindspots", "--json"])
        .arg(&example)
        .output()
        .expect("run jaquay blindspots");
    assert!(out_bs.status.success());
    let bs_json: Json = serde_json::from_slice(&out_bs.stdout).expect("valid JSON");
    assert_eq!(bs_json["phase_audits"].as_array().unwrap().len(), 2);
}
