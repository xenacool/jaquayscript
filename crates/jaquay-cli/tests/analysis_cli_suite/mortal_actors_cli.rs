//! End-to-end CLI, codegen, strings, and multi-file `include` integration tests for Issue #25
//! (mortal actors, `--audit-failsafes`, companion interjections).

use serde_json::Value as Json;
use std::fs;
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
fn cli_mortal_cast_failsafes_tags_stats_blindspots_strings_and_codegen() {
    let example = repo_root().join("examples/showcase/mortal_cast.jaq");

    // 1. `jaquay check --audit-failsafes --json` (explicit + --symbolic parity)
    let out_exp = Command::new(jaquay_bin())
        .args(["check", "--audit-failsafes", "--json"])
        .arg(&example)
        .output()
        .expect("run jaquay check --audit-failsafes");
    assert!(
        out_exp.status.success(),
        "explicit failsafe audit must pass: {}",
        String::from_utf8_lossy(&out_exp.stderr)
    );
    let json_exp: Json = serde_json::from_slice(&out_exp.stdout).expect("valid JSON");
    assert_eq!(json_exp["overall_pass"], Json::Bool(true));
    assert_eq!(json_exp["symbolic"], Json::Bool(false));

    let out_sym = Command::new(jaquay_bin())
        .args(["check", "--audit-failsafes", "--symbolic", "--json"])
        .arg(&example)
        .output()
        .expect("run jaquay check --audit-failsafes --symbolic");
    assert!(
        out_sym.status.success(),
        "symbolic failsafe audit must pass: {}",
        String::from_utf8_lossy(&out_sym.stderr)
    );
    let json_sym: Json = serde_json::from_slice(&out_sym.stdout).expect("valid JSON");
    assert_eq!(json_sym["overall_pass"], Json::Bool(true));
    assert_eq!(json_sym["symbolic"], Json::Bool(true));

    // 2. `jaquay tags --json`: OathBroken tag has companion interjection reactions
    let out_tags = Command::new(jaquay_bin())
        .args(["tags", "--json"])
        .arg(&example)
        .output()
        .expect("run jaquay tags");
    assert!(out_tags.status.success());
    let tags_json: Json = serde_json::from_slice(&out_tags.stdout).expect("valid JSON");
    let oath_tag = tags_json["tags"]
        .as_array()
        .unwrap()
        .iter()
        .find(|t| t["name"] == "OathBroken")
        .expect("OathBroken tag");
    assert!(
        !oath_tag["reacting_interjections"]
            .as_array()
            .unwrap()
            .is_empty(),
        "OathBroken must list reacting companion interjections"
    );

    // 3. `jaquay stats --json`: companion interjection masses present and non-dead
    let out_stats = Command::new(jaquay_bin())
        .args(["stats", "--json"])
        .arg(&example)
        .output()
        .expect("run jaquay stats");
    assert!(out_stats.status.success());
    let stats_json: Json = serde_json::from_slice(&out_stats.stdout).expect("valid JSON");
    let ij_masses = stats_json["interjection_masses"].as_array().unwrap();
    assert_eq!(ij_masses.len(), 3, "expected 3 interjections in mortal_cast.jaq");
    assert!(ij_masses.iter().all(|m| m["dead"] == Json::Bool(false)));

    // 4. `jaquay blindspots --json`: interjection_blindspots populated
    let out_bs = Command::new(jaquay_bin())
        .args(["blindspots", "--json"])
        .arg(&example)
        .output()
        .expect("run jaquay blindspots");
    assert!(out_bs.status.success());
    let bs_json: Json = serde_json::from_slice(&out_bs.stdout).expect("valid JSON");
    assert_eq!(bs_json["interjection_blindspots"].as_array().unwrap().len(), 3);

    // 5. `jaquay strings --format json --check-ids`: extracts #line: IDs from inline & slot interjections
    let out_str = Command::new(jaquay_bin())
        .args(["strings", "--format", "json", "--check-ids"])
        .arg(&example)
        .output()
        .expect("run jaquay strings");
    assert!(
        out_str.status.success(),
        "jaquay strings --check-ids failed: {}",
        String::from_utf8_lossy(&out_str.stderr)
    );
    let str_stdout = String::from_utf8_lossy(&out_str.stdout);
    assert!(str_stdout.contains("vp_arch_oath"));
    assert!(str_stdout.contains("vp_treaty_oath"));
    assert!(str_stdout.contains("corvus_treaty"));

    // 6. `jaquay codegen`: emits Actor, ActorStatus, and StateSnapshot actor helpers
    let out_cg = Command::new(jaquay_bin())
        .arg("codegen")
        .arg(&example)
        .output()
        .expect("run jaquay codegen");
    assert!(out_cg.status.success());
    let cg_src = String::from_utf8_lossy(&out_cg.stdout);
    assert!(cg_src.contains("pub enum Actor {"));
    assert!(cg_src.contains("pub enum ActorStatus {"));
    assert!(cg_src.contains("pub fn actor_status(&self, actor: Actor) -> ActorStatus"));
    assert!(cg_src.contains("pub fn is_present(&self, actor: Actor) -> bool"));
    assert!(cg_src.contains("pub fn is_in_party(&self, actor: Actor) -> bool"));
    assert!(cg_src.contains("pub fn actor_disposition(&self, actor: Actor) -> Option<i64>"));
}

#[test]
fn cli_multifile_include_decoupled_companion_interjections() {
    let dir = std::env::temp_dir().join(format!(
        "jaquay_mortal_actors_cli_{}",
        std::process::id()
    ));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).expect("create temp dir");
    let comp_file = dir.join("vespera.jaq");
    let main_file = dir.join("scene.jaq");

    fs::write(
        &comp_file,
        r#"
actor Vespera {
    home: Camp;
    status: Alive;
    companion: true;
    in_party: true;
}

interject: Vespera
at: CampfireTalk
---
Vespera: From an included companion file! #line:inc_vp_1
===
"#,
    )
    .unwrap();

    fs::write(
        &main_file,
        r#"
include "vespera.jaq";

region Camp;
state { loc: region = Camp; done: bool = false; }

title: Campfire
location: Camp
requires: !done
modifies: done
---
Narrator: The fire crackles. #line:camp_1
<<interject_slot CampfireTalk>>
<<set done = true>>
===

invariant Ok: true;
"#,
    )
    .unwrap();

    let out = Command::new(jaquay_bin())
        .args(["stats", "--json"])
        .arg(&main_file)
        .output()
        .expect("run jaquay stats on multi-file include");
    assert!(
        out.status.success(),
        "multi-file companion include failed: {}",
        String::from_utf8_lossy(&out.stderr)
    );
    let json: Json = serde_json::from_slice(&out.stdout).expect("valid JSON");
    let ijs = json["interjection_masses"].as_array().unwrap();
    assert_eq!(ijs.len(), 1);
    assert_eq!(ijs[0]["actor"], "Vespera");
    assert_eq!(ijs[0]["slot"], "CampfireTalk");
    assert_eq!(ijs[0]["dead"], Json::Bool(false));
    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn dialogue_presenter_streams_companion_interjections_and_priority_slot() {
    let example = repo_root().join("examples/showcase/mortal_cast.jaq");
    let ast = jaquay_lang::parse_program_file(&example).expect("parse mortal_cast.jaq");
    let prog = jaquay_ir::compile_program(&ast).expect("compile mortal_cast.jaq");

    // Step BreakOath -> RecruitCorvus -> Move(Archive) via canonical operational semantics,
    // then hand the WorldState to DialoguePresenter to stream TalkArchivist & CouncilHearing!
    let mut state = prog.initial_state();
    for action_name in ["BreakOath", "RecruitCorvus"] {
        let aid = prog
            .actions
            .iter()
            .position(|a| a.name == action_name)
            .unwrap() as u16;
        let step = jaquay_ir::step_all_enabled(&prog, &state)
            .into_iter()
            .find(|s| matches!(s.label, jaquay_ir::TransitionLabel::Action { action_id, .. } if action_id == aid))
            .unwrap_or_else(|| panic!("action {action_name} should be enabled"));
        state = step.next_state;
    }
    let archive_id = prog.regions.iter().position(|r| r == "Archive").unwrap() as u16;
    state = jaquay_ir::step_all_enabled(&prog, &state)
        .into_iter()
        .find(|s| matches!(s.label, jaquay_ir::TransitionLabel::Move { to, .. } if to == archive_id))
        .expect("Move to Archive enabled")
        .next_state;

    let mut presenter = jaquay_runtime::DialoguePresenter::new(prog.clone(), state);
    presenter.enter_dialogue_by_title("TalkArchivist").unwrap();

    let mut arch_lines = Vec::new();
    while let Some(line) = presenter.current_line() {
        arch_lines.push((line.speaker.clone(), line.text.clone()));
        presenter.advance_line();
    }
    assert_eq!(arch_lines.len(), 2);
    assert_eq!(arch_lines[0].0.as_deref(), Some("Archivist"));
    assert_eq!(arch_lines[1].0.as_deref(), Some("Vespera"));

    // Move to Council, enter CouncilHearing -> `max 1` TreatyBanter fires ONLY Vespera (not Corvus)!
    let council_id = prog.regions.iter().position(|r| r == "Council").unwrap() as u16;
    let next_state = jaquay_ir::step_all_enabled(&prog, presenter.world_state())
        .into_iter()
        .find(|s| matches!(s.label, jaquay_ir::TransitionLabel::Move { to, .. } if to == council_id))
        .expect("Move to Council enabled")
        .next_state;
    presenter.set_world_state(next_state);
    presenter.enter_dialogue_by_title("CouncilHearing").unwrap();
    let mut council_lines = Vec::new();
    while let Some(line) = presenter.current_line() {
        council_lines.push((line.speaker.clone(), line.text.clone()));
        presenter.advance_line();
    }
    assert_eq!(council_lines.len(), 2);
    assert_eq!(council_lines[0].0.as_deref(), Some("Chronicler"));
    assert_eq!(council_lines[1].0.as_deref(), Some("Vespera"));
    let effects = presenter.drain_effects();
    assert!(
        effects.iter().any(|e| e.name == "CompanionReact"),
        "interjection emit effect must be buffered in DialoguePresenter: {effects:?}"
    );
}
