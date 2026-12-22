// End-to-end tests for `jaquay nav-diff <file.jaq> <engine_navmap.json> [--json]`.

use serde_json::Value as Json;
use std::path::PathBuf;
use std::process::{Command, Output};
use std::sync::atomic::{AtomicUsize, Ordering};

const DUNGEON: &str = "examples/mini_jaquays/dungeon.jaq";
const TOWER: &str = "examples/clockwork_tower/tower.jaq";

static TMP_COUNTER: AtomicUsize = AtomicUsize::new(0);

fn repo_path(rel: &str) -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../..").join(rel)
}

fn temp_file(name: &str, contents: &str) -> PathBuf {
    let n = TMP_COUNTER.fetch_add(1, Ordering::Relaxed);
    let dir = std::env::temp_dir().join(format!("jaquay-navdiff-{}-{n}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let path = dir.join(name);
    std::fs::write(&path, contents).unwrap();
    path
}

fn run_jaquay(args: &[&str]) -> Output {
    Command::new(env!("CARGO_BIN_EXE_jaquay"))
        .args(args)
        .output()
        .expect("run jaquay")
}

fn stdout(o: &Output) -> String {
    String::from_utf8_lossy(&o.stdout).into_owned()
}

fn stderr(o: &Output) -> String {
    String::from_utf8_lossy(&o.stderr).into_owned()
}

#[test]
fn nav_diff_passes_on_matching_engine_topology() {
    let engine_json = serde_json::json!({
        "regions": ["Entry", "Courtyard", "Shrine", "Vault"],
        "edges": [
            {"from": "Entry", "to": "Courtyard"},
            {"from": "Courtyard", "to": "Entry"},
            {"from": "Entry", "to": "Shrine"},
            {"from": "Shrine", "to": "Entry"},
            {"from": "Shrine", "to": "Courtyard"},
            {"from": "Courtyard", "to": "Vault"},
            {"from": "Vault", "to": "Courtyard"},
            {"from": "Vault", "to": "Entry"}
        ]
    });
    let engine_path = temp_file("dungeon_ok.json", &engine_json.to_string());
    let dungeon = repo_path(DUNGEON);

    let out_txt = run_jaquay(&["nav-diff", dungeon.to_str().unwrap(), engine_path.to_str().unwrap()]);
    assert!(
        out_txt.status.success(),
        "expected exit 0:\n{}\n{}",
        stdout(&out_txt),
        stderr(&out_txt)
    );
    assert!(stdout(&out_txt).contains("[PASS]"), "{}", stdout(&out_txt));

    let out_json = run_jaquay(&[
        "nav-diff",
        dungeon.to_str().unwrap(),
        engine_path.to_str().unwrap(),
        "--json",
    ]);
    assert!(out_json.status.success(), "{}", stderr(&out_json));
    let v: Json = serde_json::from_str(&stdout(&out_json)).expect("valid JSON");
    assert_eq!(v["matched"], true);
    assert_eq!(v["missing_regions"].as_array().unwrap().len(), 0);
    assert_eq!(v["extra_regions"].as_array().unwrap().len(), 0);
    assert_eq!(v["undeclared_bypass_edges"].as_array().unwrap().len(), 0);
    assert_eq!(v["missing_required_edges"].as_array().unwrap().len(), 0);

    let _ = std::fs::remove_dir_all(engine_path.parent().unwrap());
}

#[test]
fn nav_diff_accepts_navmap_manifest_and_bidirectional_shorthand() {
    // 1. Output of `jaquay navmap --json` round-trips cleanly through `jaquay nav-diff`.
    let tower = repo_path(TOWER);
    let manifest = run_jaquay(&["navmap", tower.to_str().unwrap(), "--json"]);
    assert!(manifest.status.success());
    let manifest_path = temp_file("tower_manifest.json", &stdout(&manifest));

    let diff = run_jaquay(&["nav-diff", tower.to_str().unwrap(), manifest_path.to_str().unwrap()]);
    assert!(diff.status.success(), "{}\n{}", stdout(&diff), stderr(&diff));
    let _ = std::fs::remove_dir_all(manifest_path.parent().unwrap());

    // 2. Simple engine JSON with `"bidirectional": true` expands to both directed edges.
    let bidir_json = serde_json::json!({
        "regions": ["Entry", "Courtyard", "Shrine", "Vault"],
        "edges": [
            {"from": "Entry", "to": "Courtyard", "bidirectional": true},
            {"from": "Entry", "to": "Shrine", "bidirectional": true},
            {"from": "Shrine", "to": "Courtyard"},
            {"from": "Courtyard", "to": "Vault", "bidirectional": true},
            {"from": "Vault", "to": "Entry"}
        ]
    });
    let bidir_path = temp_file("dungeon_bidir.json", &bidir_json.to_string());
    let dungeon = repo_path(DUNGEON);
    let diff = run_jaquay(&["nav-diff", dungeon.to_str().unwrap(), bidir_path.to_str().unwrap()]);
    assert!(diff.status.success(), "{}\n{}", stdout(&diff), stderr(&diff));
    let _ = std::fs::remove_dir_all(bidir_path.parent().unwrap());
}

#[test]
fn nav_diff_reports_all_four_divergence_classes_with_nonzero_exit() {
    // Deliberately introduce all four mismatch types against dungeon.jaq:
    // - Missing region: Shrine
    // - Extra region: SecretBasement
    // - Undeclared bypass edges: Entry -> Vault, Courtyard -> Shrine
    // - Missing required edges: Courtyard -> Vault (and Shrine edges)
    let broken_json = serde_json::json!({
        "regions": ["Entry", "Courtyard", "Vault", "SecretBasement"],
        "edges": [
            {"from": "Entry", "to": "Courtyard"},
            {"from": "Courtyard", "to": "Entry"},
            {"from": "Entry", "to": "Vault"},
            {"from": "Courtyard", "to": "Shrine"},
            {"from": "Vault", "to": "Courtyard"},
            {"from": "Vault", "to": "Entry"}
        ]
    });
    let broken_path = temp_file("dungeon_broken.json", &broken_json.to_string());
    let dungeon = repo_path(DUNGEON);

    let out_txt = run_jaquay(&["nav-diff", dungeon.to_str().unwrap(), broken_path.to_str().unwrap()]);
    assert_eq!(out_txt.status.code(), Some(1));
    let txt = stdout(&out_txt);
    assert!(txt.contains("Missing regions (1): Shrine"), "{txt}");
    assert!(txt.contains("Extra regions (1): SecretBasement"), "{txt}");
    assert!(txt.contains("Undeclared bypass edges (2):"), "{txt}");
    assert!(txt.contains("+ Entry -> Vault"), "{txt}");
    assert!(txt.contains("+ Courtyard -> Shrine"), "{txt}");
    assert!(txt.contains("Missing required edges"), "{txt}");
    assert!(
        txt.contains("- Courtyard -> Vault  (required by .jaq spec when lever_pulled && !guard_alive && (Key in inv))"),
        "{txt}"
    );
    assert!(txt.contains("[FAIL]"), "{txt}");

    let out_json = run_jaquay(&[
        "nav-diff",
        dungeon.to_str().unwrap(),
        broken_path.to_str().unwrap(),
        "--json",
    ]);
    assert_eq!(out_json.status.code(), Some(1));
    let v: Json = serde_json::from_str(&stdout(&out_json)).expect("valid JSON");
    assert_eq!(v["matched"], false);
    assert_eq!(v["missing_regions"], serde_json::json!(["Shrine"]));
    assert_eq!(v["extra_regions"], serde_json::json!(["SecretBasement"]));
    assert_eq!(
        v["undeclared_bypass_edges"],
        serde_json::json!([
            {"from": "Courtyard", "to": "Shrine"},
            {"from": "Entry", "to": "Vault"}
        ])
    );
    assert!(
        v["missing_required_edges"]
            .as_array()
            .unwrap()
            .iter()
            .any(|e| e["from"] == "Courtyard" && e["to"] == "Vault")
    );

    let _ = std::fs::remove_dir_all(broken_path.parent().unwrap());
}

#[test]
fn nav_diff_rejects_malformed_json_with_exit_2() {
    let bad_path = temp_file("bad.json", "{ not valid json");
    let dungeon = repo_path(DUNGEON);
    let out = run_jaquay(&["nav-diff", dungeon.to_str().unwrap(), bad_path.to_str().unwrap()]);
    assert_eq!(out.status.code(), Some(2));
    assert!(stderr(&out).contains("invalid engine navmap"), "{}", stderr(&out));
    let _ = std::fs::remove_dir_all(bad_path.parent().unwrap());
}
