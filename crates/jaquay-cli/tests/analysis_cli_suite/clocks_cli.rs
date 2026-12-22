//! End-to-end CLI tests for `jaquay check --audit-clocks [--symbolic] [--json]` (Issue #32).

use std::process::Command;

fn jaquay_bin() -> String {
    env!("CARGO_BIN_EXE_jaquay").to_string()
}

fn temp_jaq(name: &str, contents: &str) -> std::path::PathBuf {
    let dir = std::env::temp_dir().join("jaquay_clocks_cli_tests");
    std::fs::create_dir_all(&dir).unwrap();
    let path = dir.join(name);
    std::fs::write(&path, contents).unwrap();
    path
}

#[test]
fn cli_audit_clocks_explicit_and_symbolic_pass_on_showcase() {
    let manifest_dir = std::path::PathBuf::from(env!("CARGO_MANIFEST_DIR"));
    let showcase = manifest_dir
        .parent()
        .unwrap()
        .parent()
        .unwrap()
        .join("examples/showcase/civic_election_clock.jaq");

    let exp = Command::new(jaquay_bin())
        .args(["check", "--audit-clocks", "--json", showcase.to_str().unwrap()])
        .output()
        .expect("run jaquay check --audit-clocks");
    assert!(
        exp.status.success(),
        "explicit --audit-clocks failed:\nstdout: {}\nstderr: {}",
        String::from_utf8_lossy(&exp.stdout),
        String::from_utf8_lossy(&exp.stderr)
    );
    let ejson: serde_json::Value = serde_json::from_slice(&exp.stdout).expect("valid JSON");
    assert_eq!(ejson["overall_pass"], serde_json::json!(true));
    assert_eq!(ejson["schedule_collisions"].as_array().unwrap().len(), 0);

    let sym = Command::new(jaquay_bin())
        .args([
            "check",
            "--audit-clocks",
            "--symbolic",
            "--json",
            showcase.to_str().unwrap(),
        ])
        .output()
        .expect("run jaquay check --audit-clocks --symbolic");
    assert!(
        sym.status.success(),
        "symbolic --audit-clocks failed:\nstdout: {}\nstderr: {}",
        String::from_utf8_lossy(&sym.stdout),
        String::from_utf8_lossy(&sym.stderr)
    );
    let sjson: serde_json::Value = serde_json::from_slice(&sym.stdout).expect("valid JSON");
    assert_eq!(sjson["overall_pass"], serde_json::json!(true));
    assert_eq!(ejson["states_explored"], sjson["states_explored"]);
}

#[test]
fn cli_audit_clocks_catches_day_rollover_sleep_softlock() {
    let src = r#"
region Plaza, BedRoom;
state { loc: region = Plaza; done: bool = false; }
clock Shift { days: 1..2; slots_per_day: 4; fatigue_limit: 4; };
navmap { edge Plaza <-> BedRoom when true; }
action Work() {
    requires !done && !deadline_passed(Shift) && !exhausted(Shift);
    modifies Shift;
    tick(Shift, 1);
}
action Sleep() {
    requires at(BedRoom) && !done && !deadline_passed(Shift) && !exhausted(Shift) && Shift.day == 1;
    modifies Shift;
    rest(Shift, 1);
}
rest_safe SafeSleep: clock Shift unless (done);
"#;
    let path = temp_jaq("rollover_bug.jaq", src);
    let out = Command::new(jaquay_bin())
        .args(["check", "--audit-clocks", "--json", path.to_str().unwrap()])
        .output()
        .expect("run jaquay check --audit-clocks");
    let _ = std::fs::remove_file(&path);

    assert!(
        !out.status.success(),
        "expected non-zero exit on day-rollover sleep softlock"
    );
    let json: serde_json::Value = serde_json::from_slice(&out.stdout).expect("valid JSON");
    assert_eq!(json["overall_pass"], serde_json::json!(false));
    assert_eq!(
        json["rest_safe_properties"][0]["verdict"],
        serde_json::json!("Fail")
    );
    assert_eq!(
        json["rest_safe_properties"][0]["trace_replayed"],
        serde_json::json!(true)
    );
}
