// End-to-end tests of the `jaquay` binary: scripted `sim` runs, `navmap --json`, and `check`.

use serde_json::Value as Json;
use std::path::PathBuf;
use std::process::{Command, Output};

const TOWER: &str = "examples/clockwork_tower/tower.jaq";
const TOWER_BUG: &str = "examples/clockwork_tower/tower_softlock_bug.jaq";
const DUNGEON: &str = "examples/mini_jaquays/dungeon.jaq";

fn repo_path(rel: &str) -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../..").join(rel)
}

fn jaquay(args: &[&str]) -> Output {
    let mut cmd = Command::new(env!("CARGO_BIN_EXE_jaquay"));
    for (i, a) in args.iter().enumerate() {
        // Resolve the example path (2nd positional argument) relative to the repository root.
        if i == 1 { cmd.arg(repo_path(a)) } else { cmd.arg(a) };
    }
    cmd.output().expect("run jaquay")
}

fn stdout(o: &Output) -> String {
    String::from_utf8_lossy(&o.stdout).into_owned()
}

const TOWER_WALKTHROUGH: &str = "
    look;
    go Atrium; go Workshop; look;
    expect-fail go Gallery;
    do TakeBrassGear;
    talk Tinker; choose Ask for; expect dialogue=ClockmakerLegend; choose where;
    expect gears={Brass, Copper}; expect event=GearCollected;
    # dumbwaiter route skips the Sentry entirely
    go Library; expect sentry_active=true;
    talk Librarian; choose answer; choose a clock; expect gears={Brass, Copper, Silver};
    go Clockworks;
    expect-fail go Belfry;
    do WindClock Jammed; expect event=ClockJammed;
    do WindClock::Solved; expect clock_wound=true;
    go Belfry; do RingBell; expect event=BellRung;
    expect-fail do PullLever Stair;
    do PullLever Lift; expect levers={Stair: false, Lift: true};
    go Atrium; expect region=Atrium; expect bell_rung=true
";

#[test]
fn scripted_sim_full_tower_walkthrough() {
    let o = jaquay(&["sim", TOWER, "--script", TOWER_WALKTHROUGH]);
    let out = stdout(&o);
    assert!(o.status.success(), "sim failed:\n{out}\n{}", String::from_utf8_lossy(&o.stderr));
    assert!(out.contains("Script completed: 33 command(s) OK"), "{out}");
    assert!(out.contains("→ Move(Workshop->Library)"));
    assert!(out.contains("  Tinker: Up in the belfry, of course."), "detour line rendered");
    assert!(out.contains("Blocked exits: Library (needs: Copper in gears)"), "{out}");
    assert!(out.contains("Actions: PullLever(Stair), TakeBrassGear, SearchRubble::FoundOil, SearchRubble::Nothing"), "{out}");
    assert!(out.contains("✓ rejected as expected: edge Clockworks -> Belfry is closed (needs: clock_wound)"), "{out}");
    assert!(out.contains("→ PullLever(Lift)"), "{out}");
}

#[test]
fn scripted_sim_fails_on_broken_expectation_and_reports_command() {
    let o = jaquay(&["sim", TOWER, "--script", "go Atrium; expect region=Gate; look"]);
    assert_eq!(o.status.code(), Some(1));
    let err = String::from_utf8_lossy(&o.stderr);
    assert!(err.contains("sim script failed at command #2 (`expect region=Gate`)"), "{err}");
    assert!(!stdout(&o).contains("== Region"), "script must stop at the first failure");
}

#[test]
fn scripted_sim_rejects_locked_doors_and_disabled_actions_with_reasons() {
    let o = jaquay(&["sim", DUNGEON, "--script", "go Vault"]);
    assert_eq!(o.status.code(), Some(1));
    assert!(stdout(&o).contains("no NavMap edge Entry -> Vault"), "{}", stdout(&o));

    let o = jaquay(&["sim", DUNGEON, "--script", "go Courtyard; go Vault"]);
    assert!(stdout(&o).contains("edge Courtyard -> Vault is closed (needs: lever_pulled && !guard_alive && (Key in inv))"));

    let o = jaquay(&["sim", DUNGEON, "--script", "do FightGuard"]);
    assert!(stdout(&o).contains("action FightGuard is not enabled (requires: at(Courtyard) && guard_alive)"), "{}", stdout(&o));

    let o = jaquay(&["sim", DUNGEON, "--script", "go Courtyard; do FightGuard"]);
    assert!(stdout(&o).contains("specify one of: FightGuard::Win, FightGuard::Retreat"), "{}", stdout(&o));
}

#[test]
fn scripted_sim_save_load_roundtrip_and_tamper_rejection() {
    let dir = std::env::temp_dir().join(format!("jaquay-sim-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let save = dir.join("tower.save.json");
    let save_s = save.to_str().unwrap();

    let o = jaquay(&[
        "sim",
        TOWER,
        "--script",
        &format!("go Atrium; go Workshop; do TakeBrassGear; talk Tinker; choose Ask for; save {save_s}"),
    ]);
    assert!(o.status.success(), "{}", stdout(&o));
    let json: Json = serde_json::from_str(&std::fs::read_to_string(&save).unwrap()).unwrap();
    assert_eq!(json["dialogue"]["detour_stack"].as_array().unwrap().len(), 2);

    // Loading resumes mid-dialogue, inside the nested detour.
    let o = jaquay(&[
        "sim",
        TOWER,
        "--script",
        &format!("load {save_s}; expect dialogue=ClockmakerLegend; choose nod; expect dialogue=none; expect gears={{Brass, Copper}}"),
    ]);
    assert!(o.status.success(), "{}", stdout(&o));

    // Tampering (gold-plating the gear set) is rejected and the script fails.
    let tampered = std::fs::read_to_string(&save).unwrap().replace("\"Brass\"", "\"Silver\"");
    std::fs::write(&save, tampered).unwrap();
    let o = jaquay(&["sim", TOWER, "--script", &format!("load {save_s}")]);
    assert_eq!(o.status.code(), Some(1));
    assert!(stdout(&o).contains("load rejected"), "{}", stdout(&o));
    let _ = std::fs::remove_dir_all(&dir);
}

#[test]
fn scripted_sim_undo_reset_and_step() {
    let o = jaquay(&[
        "sim",
        DUNGEON,
        "--script",
        "go Shrine; undo; expect region=Entry; options; step 0; expect region=Courtyard; reset; expect region=Entry",
    ]);
    assert!(o.status.success(), "{}", stdout(&o));
    assert!(stdout(&o).contains("Enabled transitions (2):"));
}

#[test]
fn navmap_json_manifest_is_structured_and_deterministic() {
    let a = jaquay(&["navmap", TOWER, "--json"]);
    let b = jaquay(&["navmap", TOWER, "--json"]);
    assert!(a.status.success());
    assert_eq!(stdout(&a), stdout(&b), "manifest must be deterministic");
    let m: Json = serde_json::from_str(&stdout(&a)).expect("valid JSON");
    assert_eq!(m["format"], "jaquay-navmap/v1");
    assert_eq!(m["initial_region"], "Gate");
    assert_eq!(m["loc_var"], "loc");
    assert_eq!(m["regions"].as_array().unwrap().len(), 7);
    assert!(m["regions"].as_array().unwrap().iter().all(|r| r["reachable"] == true));
    assert_eq!(m["analysis"]["truncated"], false);
    assert_eq!(m["warnings"].as_array().unwrap().len(), 0, "{}", m["warnings"]);
    let edge = |from: &str, to: &str| -> Json {
        m["edges"]
            .as_array()
            .unwrap()
            .iter()
            .find(|e| e["from"] == from && e["to"] == to)
            .cloned()
            .unwrap_or_else(|| panic!("edge {from}->{to}"))
    };
    assert_eq!(edge("Clockworks", "Gallery")["status"], "static");
    let dumbwaiter = edge("Workshop", "Library");
    assert_eq!(dumbwaiter["status"], "gated");
    assert_eq!(dumbwaiter["guard"], "Copper in gears");
    assert_eq!(dumbwaiter["depends_on"], serde_json::json!(["gears"]));
    assert_eq!(edge("Atrium", "Gallery")["guard"], "levers[Stair]");
    assert!(edge("Belfry", "Atrium")["traversable_states"].as_u64().unwrap() > 0);
}

#[test]
fn navmap_text_output_shows_guards() {
    let o = jaquay(&["navmap", DUNGEON]);
    assert!(o.status.success());
    assert!(stdout(&o).contains("Courtyard -> Vault  when lever_pulled && !guard_alive && (Key in inv)"));
}

#[test]
fn check_and_manifest_report_unreachable_dialogue_nodes() {
    let dir = std::env::temp_dir().join(format!("jaquay-dead-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let path = dir.join("orphan.jaq");
    let src = std::fs::read_to_string(repo_path(DUNGEON)).unwrap()
        + "\ntitle: OrphanedLore\nrequires: true\nmodifies:\n---\nNobody: No one will ever hear this. #line:orphan_01\n===\n";
    std::fs::write(&path, src).unwrap();
    let run = |args: &[&str]| {
        Command::new(env!("CARGO_BIN_EXE_jaquay"))
            .args(args)
            .output()
            .unwrap()
    };
    let p = path.to_str().unwrap();
    let check = run(&["check", p]);
    assert!(check.status.success(), "unreachable nodes are diagnostic only");
    assert!(stdout(&check).contains("[WARN] Unreachable dialogue nodes (1): OrphanedLore"), "{}", stdout(&check));
    let m: Json = serde_json::from_str(&stdout(&run(&["navmap", p, "--json"]))).unwrap();
    assert_eq!(m["analysis"]["unreachable_dialogue_nodes"], serde_json::json!(["OrphanedLore"]));
    assert!(m["warnings"].as_array().unwrap().iter().any(|w| w.as_str().unwrap().contains("OrphanedLore")));
    let ok = jaquay(&["check", TOWER]);
    assert!(stdout(&ok).contains("[INFO] Dialogue coverage: every dialogue node is reachable"));
    assert!(stdout(&ok).contains("[INFO] Action coverage: every action/branch is reachable"));
    assert!(stdout(&ok).contains("[INFO] Choice coverage: every dialogue choice is reachable"));
    let _ = std::fs::remove_dir_all(&dir);
}

#[test]
fn check_prints_unreachable_actions_and_choices_diagnostics() {
    let dir = std::env::temp_dir().join(format!("jaquay-dead-ac-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let path = dir.join("dead_ac.jaq");
    let src = r#"
region Hub;
state {
    loc: region = Hub;
    flag: bool = false;
}
navmap {}

action ImpossibleAction() {
    requires flag && !flag;
    modifies flag;
    flag = true;
}

title: Talker
location: Hub
requires: true
modifies:
---
NPC: Hello! #line:t_01
-> Always available
    NPC: Okay. #line:t_02
-> Never available <<if flag>>
    NPC: Impossible! #line:t_03
===
"#;
    std::fs::write(&path, src).unwrap();
    let out = Command::new(env!("CARGO_BIN_EXE_jaquay"))
        .args(["check", path.to_str().unwrap()])
        .output()
        .unwrap();
    assert!(out.status.success(), "dead content is diagnostic only");
    let s = stdout(&out);
    assert!(s.contains("[WARN] Unreachable actions (1): ImpossibleAction"), "{s}");
    assert!(
        s.contains("[WARN] Unreachable dialogue choices (1): Talker -> Never available"),
        "{s}"
    );
    let _ = std::fs::remove_dir_all(&dir);
}

#[test]
fn check_passes_tower_and_catches_softlock_variant() {
    let ok = jaquay(&["check", TOWER]);
    assert!(ok.status.success(), "{}", stdout(&ok));
    assert!(stdout(&ok).contains("[PASS] WindingProgress"));

    let bug = jaquay(&["check", TOWER_BUG]);
    assert_eq!(bug.status.code(), Some(1));
    let out = stdout(&bug);
    assert!(out.contains("[FAIL] AlwaysWinnable"), "{out}");
    assert!(out.contains("SOFTLOCK DETECTED"), "{out}");
    assert!(out.contains("kernel replay verified: true"), "{out}");
}
