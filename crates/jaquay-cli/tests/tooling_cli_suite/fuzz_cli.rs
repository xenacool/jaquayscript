// End-to-end CLI tests for `jaquay fuzz` and `jaquay check --fuzz-on-bounded`.

use std::path::PathBuf;
use std::process::Command;

fn repo_path(rel: &str) -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("../..")
        .join(rel)
}

#[test]
fn cli_fuzz_catches_bug_and_honestly_reports_clean_spec() {
    let bin = env!("CARGO_BIN_EXE_jaquay");
    let bug = repo_path("examples/mini_jaquays/dungeon_softlock_bug.jaq");
    let clean = repo_path("examples/mini_jaquays/dungeon.jaq");

    // 1. Buggy spec -> exits 1 with replayed counterexample
    let bug_out = Command::new(bin)
        .args([
            "fuzz",
            bug.to_str().unwrap(),
            "--steps",
            "4000",
            "--restarts",
            "80",
            "--seed",
            "42",
        ])
        .output()
        .expect("run jaquay fuzz on bug");
    assert_eq!(bug_out.status.code(), Some(1));
    let bug_stdout = String::from_utf8_lossy(&bug_out.stdout);
    assert!(bug_stdout.contains("[BUGS FOUND]"), "{bug_stdout}");
    assert!(bug_stdout.contains("AlwaysWinnable"), "{bug_stdout}");

    // 2. Clean spec -> exits 0 with explicit non-proof disclaimer
    let clean_out = Command::new(bin)
        .args(["fuzz", clean.to_str().unwrap(), "--steps", "1000", "--seed", "7"])
        .output()
        .expect("run jaquay fuzz on clean");
    assert!(clean_out.status.success());
    let clean_stdout = String::from_utf8_lossy(&clean_out.stdout);
    assert!(
        clean_stdout.contains("NOT a proof of correctness"),
        "{clean_stdout}"
    );

    // 3. `check --max-states 15 --fuzz-on-bounded 4000` catches softlock under truncation
    let fallback_out = Command::new(bin)
        .args([
            "check",
            bug.to_str().unwrap(),
            "--max-states",
            "15",
            "--fuzz-on-bounded",
            "4000",
        ])
        .output()
        .expect("run jaquay check --fuzz-on-bounded");
    assert_eq!(fallback_out.status.code(), Some(1));
    let fb_stdout = String::from_utf8_lossy(&fallback_out.stdout);
    assert!(fb_stdout.contains("[FAIL] AlwaysWinnable"), "{fb_stdout}");
    assert!(fb_stdout.contains("found by guided fuzzer"), "{fb_stdout}");
}
