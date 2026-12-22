//! End-to-end CLI integration tests for `jaquay export --format cubes|ndjson` (Issue #17).

use std::collections::BTreeSet;
use std::path::PathBuf;
use std::process::{Command, Output};
use std::sync::atomic::{AtomicUsize, Ordering};

const DUNGEON: &str = "examples/mini_jaquays/dungeon.jaq";
const PARLIAMENT: &str = "examples/showcase/glass_parliament.jaq";

static TMP_COUNTER: AtomicUsize = AtomicUsize::new(0);

fn repo_path(rel: &str) -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../..").join(rel)
}

fn temp_file(name: &str) -> PathBuf {
    let n = TMP_COUNTER.fetch_add(1, Ordering::Relaxed);
    let dir = std::env::temp_dir().join(format!("jaquay-export-{}-{n}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    dir.join(name)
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
fn export_cubes_cli_explicit_symbolic_parity_and_determinism() {
    let parl = repo_path(PARLIAMENT);
    let p = parl.to_str().unwrap();

    let exp1 = run_jaquay(&[
        "export",
        p,
        "--format",
        "cubes",
        "--vars",
        "faction,evidence,betrayed",
        "--json",
    ]);
    let exp2 = run_jaquay(&[
        "export",
        p,
        "--format",
        "cubes",
        "--vars",
        "faction,evidence,betrayed",
        "--json",
    ]);
    assert!(exp1.status.success(), "stderr: {}", stderr(&exp1));
    assert_eq!(exp1.stdout, exp2.stdout, "cubes JSON must be byte-deterministic");

    let sym = run_jaquay(&[
        "export",
        p,
        "--format",
        "cubes",
        "--vars",
        "faction,evidence,betrayed",
        "--symbolic",
        "--json",
    ]);
    assert!(sym.status.success(), "stderr: {}", stderr(&sym));

    let v_exp: serde_json::Value = serde_json::from_slice(&exp1.stdout).expect("explicit json");
    let v_sym: serde_json::Value = serde_json::from_slice(&sym.stdout).expect("symbolic json");
    assert_eq!(v_exp["backend"], "explicit");
    assert_eq!(v_sym["backend"], "symbolic-robbd");
    assert_eq!(v_exp["truncated"], false);
    assert_eq!(v_sym["truncated"], false);
    assert_eq!(v_exp["total_projected_tuples"], v_sym["total_projected_tuples"]);
    assert_eq!(v_exp["cube_count"], v_sym["cube_count"]);

    // Text output works cleanly too
    let txt = run_jaquay(&[
        "export",
        p,
        "--format",
        "cubes",
        "--vars",
        "faction,evidence,betrayed",
    ]);
    assert!(txt.status.success(), "stderr: {}", stderr(&txt));
    let s = stdout(&txt);
    assert!(s.contains("# JaquayScript Disjoint Cube Export"), "{s}");
    assert!(s.contains("faction="), "{s}");
}

#[test]
fn export_ndjson_cli_uniform_lines_determinism_and_file_out() {
    let dungeon = repo_path(DUNGEON);
    let p = dungeon.to_str().unwrap();

    let out1 = run_jaquay(&["export", p, "--format", "ndjson"]);
    let out2 = run_jaquay(&["export", p, "--format", "ndjson"]);
    assert!(out1.status.success(), "stderr: {}", stderr(&out1));
    assert_eq!(out1.stdout, out2.stdout, "NDJSON must be byte-deterministic");

    let body = stdout(&out1);
    let lines: Vec<&str> = body.lines().collect();
    assert!(!lines.is_empty(), "expected non-empty NDJSON classes");

    let mut total_states = 0u64;
    let mut expected_keys: Option<BTreeSet<String>> = None;
    for (idx, line) in lines.iter().enumerate() {
        let obj: serde_json::Value =
            serde_json::from_str(line).unwrap_or_else(|e| panic!("line {idx} invalid JSON: {e}\n{line}"));
        let map = obj.as_object().expect("each line is a JSON object");
        let keys: BTreeSet<String> = map.keys().cloned().collect();
        for req in [
            "class_id",
            "region",
            "cube",
            "state_count",
            "policy_mass",
            "mdp_max_mass",
            "matching_nodes",
            "wildcard_hit",
            "unused_active_vars",
            "witness_trace",
            "trace_replayed",
        ] {
            assert!(map.contains_key(req), "missing key '{req}' on line {idx}");
        }
        assert_eq!(map["class_id"].as_u64(), Some(idx as u64));
        assert_eq!(map["trace_replayed"], true);
        total_states += map["state_count"].as_u64().unwrap();
        if let Some(ref ek) = expected_keys {
            assert_eq!(&keys, ek, "uniform schema required across all NDJSON lines");
        } else {
            expected_keys = Some(keys);
        }
    }
    assert!(total_states > 0);

    // Verify --out writes the exact same bytes and --symbolic works cleanly
    let out_file = temp_file("dungeon.ndjson");
    let w = run_jaquay(&[
        "export",
        p,
        "--format",
        "ndjson",
        "--out",
        out_file.to_str().unwrap(),
    ]);
    assert!(w.status.success(), "stderr: {}", stderr(&w));
    assert_eq!(std::fs::read(&out_file).unwrap(), out1.stdout);

    let sym = run_jaquay(&["export", p, "--format", "ndjson", "--symbolic"]);
    assert!(sym.status.success(), "stderr: {}", stderr(&sym));
    let sym_body = stdout(&sym);
    let sym_lines: Vec<&str> = sym_body.lines().collect();
    assert_eq!(sym_lines.len(), lines.len(), "explicit & symbolic must yield same class count");
}

#[test]
fn export_cli_fails_closed_on_bad_flags_and_smc_on_bounded() {
    let dungeon = repo_path(DUNGEON);
    let p = dungeon.to_str().unwrap();

    // Unknown format -> exit 2
    let bad_fmt = run_jaquay(&["export", p, "--format", "parquet"]);
    assert_eq!(bad_fmt.status.code(), Some(2));
    assert!(stderr(&bad_fmt).contains("smv"), "{}", stderr(&bad_fmt));

    // Unknown var -> exit 2
    let bad_var = run_jaquay(&["export", p, "--format", "cubes", "--vars", "nonexistent_var"]);
    assert_eq!(bad_var.status.code(), Some(2));

    // Truncated --smc-on-bounded -> exit 0 with truncated=true and smc_policy_mass on every line
    let smc = run_jaquay(&[
        "export",
        p,
        "--format",
        "ndjson",
        "--max-states",
        "5",
        "--smc-on-bounded",
        "--samples",
        "100",
        "--seed",
        "7",
    ]);
    assert!(smc.status.success(), "stderr: {}", stderr(&smc));
    let body = stdout(&smc);
    assert!(!body.is_empty());
    for line in body.lines() {
        let v: serde_json::Value = serde_json::from_str(line).unwrap();
        assert_eq!(v["truncated"], true);
        assert!(v["smc_policy_mass"].is_object());
        assert_eq!(v["smc_policy_mass"]["samples"], 100);
    }
}
