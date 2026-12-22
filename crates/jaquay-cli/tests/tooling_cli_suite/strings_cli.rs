// End-to-end tests for `jaquay strings <file.jaq> [--format csv|json] [--check-ids]`.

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

fn temp_jaq(name: &str, contents: &str) -> PathBuf {
    let n = TMP_COUNTER.fetch_add(1, Ordering::Relaxed);
    let dir = std::env::temp_dir().join(format!("jaquay-strings-{}-{n}", std::process::id()));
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
fn strings_exports_deterministic_csv_and_passes_check_ids() {
    let dungeon = repo_path(DUNGEON);
    let a = run_jaquay(&["strings", dungeon.to_str().unwrap(), "--check-ids"]);
    let b = run_jaquay(&["strings", dungeon.to_str().unwrap(), "--format", "csv", "--check-ids"]);
    assert!(a.status.success(), "{}", stderr(&a));
    assert!(b.status.success(), "{}", stderr(&b));
    let csv = stdout(&a);
    assert_eq!(csv, stdout(&b), "CSV export must be deterministic");

    let lines: Vec<&str> = csv.lines().collect();
    assert_eq!(lines[0], "node,line_id,speaker,text,tags");
    assert_eq!(lines.len(), 8, "header + 7 dialogue lines in dungeon.jaq:\n{csv}");
    assert_eq!(
        lines[1],
        "ShrineSage,sage_01,Sage,\"Welcome to the sunken shrine, traveler. You carry {gold} gold.\",mood:calm"
    );
    assert_eq!(
        lines[4],
        "AncientHistory,lore_01,Sage,\"Three seals bind the vault—the courtyard lever, the sentinel, and the rune key.\","
    );
    assert_eq!(
        lines[5],
        "VaultKeeper,vk_01,Keeper,You breached all three seals. Your purse holds {gold} gold.,mood:impressed"
    );

    // Clockwork Tower example also passes --check-ids cleanly.
    let tower = repo_path(TOWER);
    let t = run_jaquay(&["strings", tower.to_str().unwrap(), "--check-ids"]);
    assert!(t.status.success(), "{}", stderr(&t));
    assert_eq!(stdout(&t).lines().count(), 13, "header + 12 lines in tower.jaq");
}

#[test]
fn strings_exports_deterministic_json() {
    let dungeon = repo_path(DUNGEON);
    let a = run_jaquay(&["strings", dungeon.to_str().unwrap(), "--format", "json", "--check-ids"]);
    let b = run_jaquay(&["strings", dungeon.to_str().unwrap(), "--format=json", "--check-ids"]);
    assert!(a.status.success(), "{}", stderr(&a));
    assert_eq!(stdout(&a), stdout(&b), "JSON export must be deterministic");

    let rows: Vec<Json> = serde_json::from_str(&stdout(&a)).expect("valid JSON array");
    assert_eq!(rows.len(), 7);
    assert_eq!(rows[0]["node"], "ShrineSage");
    assert_eq!(rows[0]["line_id"], "sage_01");
    assert_eq!(rows[0]["speaker"], "Sage");
    assert_eq!(
        rows[0]["text"],
        "Welcome to the sunken shrine, traveler. You carry {gold} gold."
    );
    assert_eq!(rows[0]["tags"], serde_json::json!(["mood:calm"]));
    assert_eq!(rows[3]["node"], "AncientHistory");
    assert_eq!(rows[3]["line_id"], "lore_01");
    assert_eq!(rows[3]["tags"], serde_json::json!([]));
}

#[test]
fn strings_check_ids_fails_on_missing_line_id() {
    let src = r#"
region Hub;
state { loc: region = Hub; }
navmap {}

title: Greeter
location: Hub
requires: true
modifies:
---
NPC: Hello with an id. #line:greet_01
NPC: Oops, I forgot my localization id!
===
"#;
    let path = temp_jaq("missing_id.jaq", src);

    // Without --check-ids, export still succeeds and marks line_id as null.
    let export = run_jaquay(&["strings", path.to_str().unwrap(), "--format", "json"]);
    assert!(export.status.success(), "{}", stderr(&export));
    let rows: Vec<Json> = serde_json::from_str(&stdout(&export)).unwrap();
    assert_eq!(rows.len(), 2);
    assert!(rows[1]["line_id"].is_null());

    // With --check-ids, fails non-zero and reports the missing #line:id.
    let checked = run_jaquay(&["strings", path.to_str().unwrap(), "--check-ids"]);
    assert_eq!(checked.status.code(), Some(1));
    let err = stderr(&checked);
    assert!(err.contains("missing #line:id"), "{err}");
    assert!(err.contains("Greeter"), "{err}");

    let _ = std::fs::remove_dir_all(path.parent().unwrap());
}

#[test]
fn strings_check_ids_fails_on_duplicate_line_id() {
    let src = r#"
region Hub;
state { loc: region = Hub; }
navmap {}

title: FirstNode
location: Hub
requires: true
modifies:
---
Alice: First line. #line:dup_01
===

title: SecondNode
location: Hub
requires: true
modifies:
---
Bob: Copy-pasted line id! #line:dup_01
===
"#;
    let path = temp_jaq("dup_id.jaq", src);

    let checked = run_jaquay(&["strings", path.to_str().unwrap(), "--format", "json", "--check-ids"]);
    assert_eq!(checked.status.code(), Some(1));
    let err = stderr(&checked);
    assert!(err.contains("duplicate #line:dup_01"), "{err}");
    assert!(err.contains("FirstNode") && err.contains("SecondNode"), "{err}");

    let _ = std::fs::remove_dir_all(path.parent().unwrap());
}
