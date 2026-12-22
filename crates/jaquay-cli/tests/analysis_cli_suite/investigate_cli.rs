use std::fs;
use std::path::PathBuf;
use std::process::Command;

fn write_temp_jaq(name: &str, content: &str) -> PathBuf {
    let dir = std::env::temp_dir().join("jaquay_investigate_cli_tests");
    fs::create_dir_all(&dir).expect("create temp dir");
    let path = dir.join(name);
    fs::write(&path, content).expect("write temp jaq");
    path
}

#[test]
fn cli_investigate_json_catches_defects_and_passes_fixed_spec() {
    let bin = env!("CARGO_BIN_EXE_jaquay");

    let broken = r#"
region Lobby, Cellar;

state {
    loc: region = Lobby;
    insight: int[1..2] = 1;
    has_key: bool = true;
    clue_note: bool = false;
    door_forced: bool = false;
    solved: bool = false;
}

navmap {
    edge Lobby <-> Cellar when has_key;
}

action InspectTable() {
    requires at(Lobby) && !clue_note;
    modifies clue_note;
    clue_note = true;
}

action DiscardKey() {
    requires at(Lobby) && has_key;
    modifies has_key;
    has_key = false;
}

title: LockCheck
location: Lobby
requires: !solved
modifies: door_forced
---
Narrator: A rusted padlock bars the drawer. #line:lock_01
-> Pick the lock <<white_check PickDrawer on insight prob 1/2>>
    <<pass>>
        <<set door_forced = true>>
        Narrator: Click! #line:lock_pass
    <<fail>>
        Narrator: Still shut. #line:lock_fail
    <<endcheck>>
-> Step back
    Narrator: Later. #line:lock_leave
===

action SolveCase() {
    requires at(Cellar) && !solved;
    modifies solved;
    solved = true;
}

no_softlock Main: AG(EF(solved));
"#;

    let broken_path = write_temp_jaq("broken_investigate.jaq", broken);
    let out = Command::new(bin)
        .args(["investigate", broken_path.to_str().unwrap(), "--json"])
        .output()
        .expect("run jaquay investigate");
    assert_eq!(
        out.status.code(),
        Some(1),
        "broken spec must exit 1; stdout={}\nstderr={}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );
    let v: serde_json::Value =
        serde_json::from_slice(&out.stdout).expect("valid JSON from jaquay investigate");
    assert_eq!(v["overall_pass"], false);
    assert_eq!(v["failure_checks"][0]["classification"], "pure_stall");
    assert!(!v["orphan_clues"].as_array().unwrap().is_empty());
    assert!(!v["premature_consumptions"].as_array().unwrap().is_empty());
    assert!(
        v["gate_redundancy"]
            .as_array()
            .unwrap()
            .iter()
            .any(|g| g["below_threshold"] == true)
    );

    let fixed = r#"
region Lobby, Cellar;

state {
    loc: region = Lobby;
    insight: int[1..2] = 1;
    has_key: bool = true;
    clue_note: bool = false;
    door_forced: bool = false;
    jammed: bool = false;
    solved: bool = false;
}

navmap {
    edge Lobby <-> Cellar when has_key || clue_note || door_forced || jammed;
}

action InspectTable() {
    requires at(Lobby) && !clue_note;
    modifies clue_note;
    clue_note = true;
}

title: LockCheck
location: Lobby
requires: !solved
modifies: door_forced, jammed
---
Narrator: A rusted padlock bars the drawer. #line:lock_01
-> Pick the lock <<white_check PickDrawer on insight prob 1/2>>
    <<pass>>
        <<set door_forced = true>>
        Narrator: Click! #line:lock_pass
    <<fail>>
        <<set jammed = true>>
        <<emit DrawerJammed>>
        Narrator: The pin shears off inside the keyhole. #line:lock_fail
    <<endcheck>>
-> Step back
    Narrator: Later. #line:lock_leave
===

action SolveCase() {
    requires at(Cellar) && !solved;
    modifies solved;
    solved = true;
}

no_softlock Main: AG(EF(solved));
"#;

    let fixed_path = write_temp_jaq("fixed_investigate.jaq", fixed);
    let out_ok = Command::new(bin)
        .args([
            "investigate",
            "--min-paths",
            "2",
            "--json",
            fixed_path.to_str().unwrap(),
        ])
        .output()
        .expect("run jaquay investigate on fixed spec");
    assert_eq!(
        out_ok.status.code(),
        Some(0),
        "fixed spec must exit 0; stdout={}\nstderr={}",
        String::from_utf8_lossy(&out_ok.stdout),
        String::from_utf8_lossy(&out_ok.stderr)
    );
    let vf: serde_json::Value =
        serde_json::from_slice(&out_ok.stdout).expect("valid JSON on fixed spec");
    assert_eq!(vf["overall_pass"], true);
    assert_eq!(vf["failure_checks"][0]["classification"], "substantive");
    assert!(vf["orphan_clues"].as_array().unwrap().is_empty());
    assert!(vf["premature_consumptions"].as_array().unwrap().is_empty());

    // Error path: --min-paths 0 must fail with exit code 2.
    let err_out = Command::new(bin)
        .args([
            "investigate",
            fixed_path.to_str().unwrap(),
            "--min-paths",
            "0",
        ])
        .output()
        .expect("run jaquay investigate with --min-paths 0");
    assert_eq!(err_out.status.code(), Some(2));
}
