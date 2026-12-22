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
fn cli_navmap_lint_topology_json_and_exit_codes() {
    // 1. Existing multi-loop showcase passes `--lint-topology --json`
    let dungeon = repo_root().join("examples/mini_jaquays/dungeon.jaq");
    let out = Command::new(jaquay_bin())
        .args(["navmap", "--lint-topology", "--json"])
        .arg(&dungeon)
        .output()
        .expect("run navmap --lint-topology");
    assert!(
        out.status.success(),
        "expected mini_jaquays/dungeon.jaq to pass --lint-topology, stderr: {}\nstdout: {}",
        String::from_utf8_lossy(&out.stderr),
        String::from_utf8_lossy(&out.stdout),
    );
    let json: serde_json::Value =
        serde_json::from_slice(&out.stdout).expect("valid topology JSON");
    assert_eq!(json["overall_pass"], true);
    assert!(json["cycle_rank"].as_u64().unwrap() >= 1);

    // 2. Flat corridor fails `--lint-topology` with exit code 1
    let tmp = std::env::temp_dir().join(format!(
        "jaquay_topo_corridor_{}.jaq",
        std::process::id()
    ));
    fs::write(
        &tmp,
        r#"
region R1, R2, R3, R4;
state { loc: region = R1; }
navmap {
    edge R1 <-> R2 when true;
    edge R2 <-> R3 when true;
    edge R3 <-> R4 when true;
}
"#,
    )
    .unwrap();
    let bad = Command::new(jaquay_bin())
        .args(["navmap", "--lint-topology", "--json"])
        .arg(&tmp)
        .output()
        .expect("run navmap --lint-topology on corridor");
    let _ = fs::remove_file(&tmp);
    assert_eq!(bad.status.code(), Some(1));
    let bad_json: serde_json::Value =
        serde_json::from_slice(&bad.stdout).expect("valid bad topology JSON");
    assert_eq!(bad_json["overall_pass"], false);
    assert!(
        bad_json["findings"]
            .as_array()
            .unwrap()
            .iter()
            .any(|f| f["code"] == "LinearCorridor")
    );
}

#[test]
fn cli_check_zones_lint_diversity_html_badges_and_export_topology() {
    let tmp_a = std::env::temp_dir().join(format!("jaquay_div_a_{}.jaq", std::process::id()));
    let tmp_b = std::env::temp_dir().join(format!("jaquay_div_b_{}.jaq", std::process::id()));
    fs::write(
        &tmp_a,
        r#"
region A1, A2, A3, A4;
state { loc: region = A1; }
navmap {
    edge A1 <-> A2 when true;
    edge A2 <-> A3 when true;
    edge A3 <-> A4 when true;
    edge A4 <-> A1 when true;
}
"#,
    )
    .unwrap();
    fs::write(
        &tmp_b,
        r#"
region Z1, Z2, Z3, Z4;
state { loc: region = Z1; }
navmap {
    edge Z1 <-> Z2 when true;
    edge Z2 <-> Z3 when true;
    edge Z3 <-> Z4 when true;
    edge Z4 <-> Z1 when true;
}
"#,
    )
    .unwrap();

    // 1. Cloned zones fail `check-zones --lint-diversity --json` with exit code 1
    let div = Command::new(jaquay_bin())
        .args(["check-zones", "--lint-diversity", "--json"])
        .arg(&tmp_a)
        .arg(&tmp_b)
        .output()
        .expect("run check-zones --lint-diversity");
    let _ = fs::remove_file(&tmp_a);
    let _ = fs::remove_file(&tmp_b);
    assert_eq!(div.status.code(), Some(1));
    let div_json: serde_json::Value =
        serde_json::from_slice(&div.stdout).expect("valid diversity JSON");
    assert_eq!(div_json["overall_pass"], false);
    assert_eq!(div_json["pairs"][0]["isomorphic"], true);

    // 2. `jaquay graph --format html` embeds Jaquaying topology card + JSON topology object
    let dungeon = repo_root().join("examples/mini_jaquays/dungeon.jaq");
    let html_out = Command::new(jaquay_bin())
        .args(["graph", "--format", "html"])
        .arg(&dungeon)
        .output()
        .expect("run graph --format html");
    assert!(html_out.status.success());
    let html_str = String::from_utf8(html_out.stdout).expect("utf8 html");
    assert!(html_str.contains("jaquaying-topology-card"));
    assert!(html_str.contains("Jaquaying Spatial Topology Linter"));
    assert!(html_str.contains("\"cyclomatic_complexity\""));

    // 3. `jaquay export --format ndjson --json --lint-topology` includes `topology` field
    let exp_out = Command::new(jaquay_bin())
        .args(["export", "--format", "ndjson", "--json", "--lint-topology"])
        .arg(&dungeon)
        .output()
        .expect("run export --format ndjson --json --lint-topology");
    assert!(exp_out.status.success());
    let exp_json: serde_json::Value =
        serde_json::from_slice(&exp_out.stdout).expect("valid export JSON");
    assert!(exp_json["topology"].is_object());
    assert!(exp_json["topology"]["cycle_rank"].as_u64().unwrap() >= 1);
}
