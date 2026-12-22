// End-to-end CLI tests for `jaquay check-zones`.

use std::path::PathBuf;
use std::process::Command;

fn repo_path(rel: &str) -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("../..")
        .join(rel)
}

#[test]
fn cli_check_zones_verifies_three_act_linked_example() {
    let bin = env!("CARGO_BIN_EXE_jaquay");
    let a1 = repo_path("examples/linked_acts/act1_outskirts.jaq");
    let a2 = repo_path("examples/linked_acts/act2_catacombs.jaq");
    let a3 = repo_path("examples/linked_acts/act3_citadel.jaq");

    let out = Command::new(bin)
        .args([
            "check-zones",
            a1.to_str().unwrap(),
            a2.to_str().unwrap(),
            a3.to_str().unwrap(),
        ])
        .output()
        .expect("run jaquay check-zones");
    assert!(
        out.status.success(),
        "check-zones failed:\n{}\n{}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );
    let s = String::from_utf8_lossy(&out.stdout);
    assert!(s.contains("DAG acyclic: true"), "{s}");
    assert!(s.contains("Act1_Outskirts -> Act2_Catacombs -> Act3_Citadel"), "{s}");
    assert!(s.contains("OVERALL COMPOSITIONAL VERDICT: [PASS]"), "{s}");
}
