// End-to-end tests for `jaquay sim <file.jaq> --replay-failure <PropertyName>`.

use std::path::PathBuf;
use std::process::{Command, Output};
use std::sync::atomic::{AtomicUsize, Ordering};

const DUNGEON: &str = "examples/mini_jaquays/dungeon.jaq";
const DUNGEON_BUG: &str = "examples/mini_jaquays/dungeon_softlock_bug.jaq";
const TOWER_BUG: &str = "examples/clockwork_tower/tower_softlock_bug.jaq";

static TMP_COUNTER: AtomicUsize = AtomicUsize::new(0);

fn repo_path(rel: &str) -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../..").join(rel)
}

fn temp_jaq(name: &str, contents: &str) -> PathBuf {
    let n = TMP_COUNTER.fetch_add(1, Ordering::Relaxed);
    let dir = std::env::temp_dir().join(format!("jaquay-replay-{}-{n}", std::process::id()));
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
fn sim_replay_failure_renders_dialogue_and_diffs_for_dungeon_softlock() {
    let bug = repo_path(DUNGEON_BUG);
    let out = run_jaquay(&[
        "sim",
        bug.to_str().unwrap(),
        "--replay-failure",
        "AlwaysWinnable",
    ]);
    assert!(
        out.status.success(),
        "replay should exit 0:\n{}\n{}",
        stdout(&out),
        stderr(&out)
    );
    let s = stdout(&out);
    assert!(s.contains("=== Counterexample Replay: AlwaysWinnable (no_softlock) ==="), "{s}");
    assert!(s.contains("Kernel replay verified: true"), "{s}");
    assert!(s.contains("Step 0: <init>"), "{s}");
    assert!(s.contains("Step 1: Move(Entry->Shrine)"), "{s}");
    assert!(s.contains("Δ loc: Entry -> Shrine"), "{s}");
    assert!(s.contains("Step 2: Talk(ShrineSage)"), "{s}");
    assert!(
        s.contains("Sage: Want a fancy dungeon hat for 5 gold? You have 5 gold. #line:bug_01"),
        "expected interpolated Yarn line in replay:\n{s}"
    );
    assert!(s.contains("[0] Buy the fancy hat"), "{s}");
    assert!(s.contains("Step 3: Choose(ShrineSage: \"Buy the fancy hat\")"), "{s}");
    assert!(s.contains("Sage: Looking sharp! #line:bug_02"), "{s}");
    assert!(s.contains("Δ bought_hat: false -> true"), "{s}");
    assert!(s.contains("Δ gold: 5 -> 0"), "{s}");
    assert!(s.contains("(dialogue ended)"), "{s}");
    assert!(s.contains("SOFTLOCK DETECTED"), "{s}");
}

#[test]
fn sim_replay_failure_renders_tower_softlock_with_events_and_dialogue() {
    let bug = repo_path(TOWER_BUG);
    let out = run_jaquay(&[
        "sim",
        bug.to_str().unwrap(),
        "--replay-failure",
        "AlwaysWinnable",
    ]);
    assert!(
        out.status.success(),
        "replay should exit 0:\n{}\n{}",
        stdout(&out),
        stderr(&out)
    );
    let s = stdout(&out);
    assert!(s.contains("=== Counterexample Replay: AlwaysWinnable (no_softlock) ==="), "{s}");
    assert!(s.contains("Tinker:"), "expected Tinker Yarn dialogue lines:\n{s}");
    assert!(s.contains("⚑ event: GearCollected"), "expected emitted event:\n{s}");
    assert!(s.contains("Δ gears:"), "expected gear set diff:\n{s}");
    assert!(s.contains("SOFTLOCK DETECTED"), "{s}");
}

#[test]
fn sim_replay_failure_replays_temporal_lasso_cycle_and_events() {
    let src = r#"
region Room;
state {
    loc: region = Room;
    done: bool = false;
}
navmap {}

action Spin() {
    requires !done;
    emit Spun;
}

action Finish() {
    requires !done;
    modifies done;
    done = true;
    emit Finished;
}

// Without fairness on Finish, the Spin self-loop is a valid infinite counterexample cycle!
temporal MustFinish: eventually done;
"#;
    let path = temp_jaq("lasso.jaq", src);
    let out = run_jaquay(&[
        "sim",
        path.to_str().unwrap(),
        "--replay-failure",
        "MustFinish",
    ]);
    assert!(out.status.success(), "{}\n{}", stdout(&out), stderr(&out));
    let s = stdout(&out);
    assert!(s.contains("=== Counterexample Replay: MustFinish"), "{s}");
    assert!(s.contains("--- Fair Counterexample Cycle (loops infinitely) ---"), "{s}");
    assert!(s.contains("Cycle Step ↻0: Spin"), "{s}");
    assert!(s.contains("⚑ event: Spun"), "{s}");
    assert!(s.contains("1 cycle step(s)"), "{s}");

    let _ = std::fs::remove_dir_all(path.parent().unwrap());
}

#[test]
fn sim_replay_failure_rejects_passing_or_unknown_property() {
    let clean = repo_path(DUNGEON);

    // Passing property -> exit 1 with clear explanation.
    let pass = run_jaquay(&[
        "sim",
        clean.to_str().unwrap(),
        "--replay-failure",
        "AlwaysWinnable",
    ]);
    assert_eq!(pass.status.code(), Some(1));
    assert!(stderr(&pass).contains("PASSED"), "{}", stderr(&pass));

    // Unknown property -> exit 2 listing available properties.
    let missing = run_jaquay(&[
        "sim",
        clean.to_str().unwrap(),
        "--replay-failure",
        "NonExistentProp",
    ]);
    assert_eq!(missing.status.code(), Some(2));
    let err = stderr(&missing);
    assert!(err.contains("not found") && err.contains("AlwaysWinnable"), "{err}");
}
