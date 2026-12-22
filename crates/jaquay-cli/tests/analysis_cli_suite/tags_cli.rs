//! End-to-end CLI integration tests for `jaquay tags`, `--when <Tag>`, `--target <Tag>`,
//! `jaquay check --symbolic`, and `jaquay codegen` with named `tag` predicates (Issue #19).

use serde_json::Value as JsonValue;
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

static TAGS_CLI_SEQ: AtomicU64 = AtomicU64::new(0);

fn write_temp_world(prefix: &str, src: &str) -> std::path::PathBuf {
    let seq = TAGS_CLI_SEQ.fetch_add(1, Ordering::Relaxed);
    let dir = std::env::temp_dir().join(format!("{prefix}_{}_{seq}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    let file = dir.join("world.jaq");
    std::fs::write(&file, src).unwrap();
    file
}

#[test]
fn cli_tags_matrix_stats_symbolic_and_codegen_parity() {
    let src = r#"
enum Stance { Calm, Hostile }
region Plaza, Vault;

state {
    loc: region = Plaza;
    armed: bool = false;
    betrayed: bool = false;
    stance: Stance = Calm;
}

tag Armed = armed;
tag BetrayedGuildArmed = betrayed && armed;
tag DeadTag = betrayed && !betrayed;

navmap {
    edge Plaza <-> Vault when Armed;
}

action Arm() {
    requires !armed;
    modifies armed;
    armed = true;
}

action Betray() {
    requires !betrayed;
    modifies betrayed, stance;
    betrayed = true;
    stance = Hostile;
}

ambient title: VaultWhisper
location: Vault
requires: BetrayedGuildArmed
---
Whisper: The guild knows.
===

invariant HostileImpliesBetrayed: (stance == Hostile) => betrayed;
reachable CanBetrayArmed: EF BetrayedGuildArmed;
"#;
    let file = write_temp_world("jaquay_tags_cli", src);
    let bin = env!("CARGO_BIN_EXE_jaquay");

    // 1. `jaquay tags <file> --json`
    let out = Command::new(bin)
        .args(["tags", file.to_str().unwrap(), "--json"])
        .output()
        .expect("run jaquay tags --json");
    assert!(
        out.status.success(),
        "jaquay tags failed: {}",
        String::from_utf8_lossy(&out.stderr)
    );
    let parsed: JsonValue = serde_json::from_slice(&out.stdout).expect("valid tags JSON");
    assert_eq!(parsed["truncated"], JsonValue::Bool(false));
    let tags = parsed["tags"].as_array().expect("tags array");
    assert_eq!(tags.len(), 3);
    assert_eq!(tags[1]["name"], "BetrayedGuildArmed");
    assert_eq!(tags[1]["dead"], JsonValue::Bool(false));
    assert_eq!(tags[1]["zero_reactions"], JsonValue::Bool(false));
    assert_eq!(tags[2]["name"], "DeadTag");
    assert_eq!(tags[2]["dead"], JsonValue::Bool(true));

    // 2. Human-readable `jaquay tags <file>` prints badges & co-occurrence matrix
    let human = Command::new(bin)
        .args(["tags", file.to_str().unwrap()])
        .output()
        .expect("run jaquay tags");
    assert!(human.status.success());
    let human_stdout = String::from_utf8_lossy(&human.stdout);
    assert!(human_stdout.contains("[DEAD]"));
    assert!(human_stdout.contains("VaultWhisper [ambient] (direct)"));
    assert!(human_stdout.contains("Pairwise tag co-occurrence matrix"));

    // 3. Fail-closed truncation via `--max-states 1` returns exit 1 and `truncated: true`
    let trunc = Command::new(bin)
        .args(["tags", "--max-states", "1", "--json", file.to_str().unwrap()])
        .output()
        .expect("run truncated jaquay tags");
    assert_eq!(trunc.status.code(), Some(1));
    let trunc_json: JsonValue = serde_json::from_slice(&trunc.stdout).expect("truncated json");
    assert_eq!(trunc_json["truncated"], JsonValue::Bool(true));
    for t in trunc_json["tags"].as_array().unwrap() {
        assert_eq!(t["dead"], JsonValue::Bool(false));
        assert!(t.get("policy_prob").is_none());
    }

    // 4. CLI `--when` in `matrix` and `--target` in `stats` accept tag names directly!
    let mat = Command::new(bin)
        .args([
            "matrix",
            file.to_str().unwrap(),
            "--vars",
            "loc,stance",
            "--when",
            "BetrayedGuildArmed",
            "--json",
        ])
        .output()
        .expect("run jaquay matrix --when BetrayedGuildArmed");
    assert!(
        mat.status.success(),
        "matrix --when tag failed: {}",
        String::from_utf8_lossy(&mat.stderr)
    );
    let mat_json: JsonValue = serde_json::from_slice(&mat.stdout).expect("matrix json");
    assert!(!mat_json["entries"].as_array().unwrap().is_empty());

    let st = Command::new(bin)
        .args([
            "stats",
            file.to_str().unwrap(),
            "--target",
            "BetrayedGuildArmed",
            "--json",
        ])
        .output()
        .expect("run jaquay stats --target BetrayedGuildArmed");
    assert!(
        st.status.success(),
        "stats --target tag failed: {}",
        String::from_utf8_lossy(&st.stderr)
    );
    let st_json: JsonValue = serde_json::from_slice(&st.stdout).expect("stats json");
    assert_eq!(st_json["target_summary"]["expr_label"], "BetrayedGuildArmed");
    assert!(st_json["target_summary"]["mdp_max"]["lo"].as_f64().unwrap() > 0.99);

    // 5. `jaquay check --symbolic` succeeds cleanly on tagged program
    let sym = Command::new(bin)
        .args(["check", "--symbolic", file.to_str().unwrap()])
        .output()
        .expect("run jaquay check --symbolic");
    assert!(
        sym.status.success(),
        "check --symbolic failed: {}",
        String::from_utf8_lossy(&sym.stderr)
    );

    // 6. `jaquay codegen` emits `StateSnapshot::is_betrayed_guild_armed` & `GameRuntime::is_betrayed_guild_armed`
    let cg = Command::new(bin)
        .args(["codegen", file.to_str().unwrap()])
        .output()
        .expect("run jaquay codegen");
    assert!(cg.status.success());
    let cg_stdout = String::from_utf8_lossy(&cg.stdout);
    assert!(cg_stdout.contains("pub fn is_betrayed_guild_armed(&self) -> bool"));
    assert!(cg_stdout.contains("pub fn is_armed(&self) -> bool"));

    let _ = std::fs::remove_dir_all(file.parent().unwrap());
}
