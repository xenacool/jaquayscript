use std::fs;
use std::process::Command;

fn jaquay_bin() -> &'static str {
    env!("CARGO_BIN_EXE_jaquay")
}

#[test]
fn cli_runs_json_targets_and_check_co_reachable_parity() {
    let tmp = std::env::temp_dir().join(format!("jaquay_runs_{}.jaq", std::process::id()));
    fs::write(
        &tmp,
        r#"
enum Branch { None, North, South }
region Hub;
state {
    loc: region = Hub;
    branch: Branch = None;
    bonus: bool = false;
}
action GoNorth() { requires branch == None; modifies branch; branch = North; }
action GoSouth() { requires branch == None; modifies branch; branch = South; }
action GrabBonus() { requires !bonus; modifies bonus; bonus = true; }

tag NorthWin = branch == North;
tag SouthWin = branch == South;
tag BonusFound = bonus;

mutually_exclusive NorthVsSouth: (NorthWin, SouthWin);
co_reachable NorthAndBonus: (NorthWin, BonusFound);
"#,
    )
    .unwrap();

    // 1. `jaquay check` and `jaquay check --symbolic` both pass
    let chk_exp = Command::new(jaquay_bin())
        .args(["check"])
        .arg(&tmp)
        .output()
        .expect("run check");
    assert!(chk_exp.status.success());
    let chk_sym = Command::new(jaquay_bin())
        .args(["check", "--symbolic"])
        .arg(&tmp)
        .output()
        .expect("run check --symbolic");
    assert!(chk_sym.status.success());

    // 2. `jaquay runs --json` computes exact 2-run cover + 1 conflict edge
    let out = Command::new(jaquay_bin())
        .args(["runs", "--json"])
        .arg(&tmp)
        .output()
        .expect("run runs --json");
    assert!(out.status.success());
    let json: serde_json::Value = serde_json::from_slice(&out.stdout).expect("valid runs JSON");
    assert_eq!(json["min_runs"], 2);
    assert_eq!(json["exact_cover"], true);
    assert_eq!(json["clique_lower_bound"], 2);
    assert_eq!(json["conflicts"].as_array().unwrap().len(), 1);
    assert_eq!(json["playthroughs"].as_array().unwrap().len(), 2);
    assert_eq!(json["playthroughs"][0]["trace_replayed"], true);
    assert_eq!(json["playthroughs"][1]["trace_replayed"], true);

    // 3. `jaquay runs --targets NorthWin,BonusFound --json` covers in 1 run!
    let out_sub = Command::new(jaquay_bin())
        .args(["runs", "--targets", "NorthWin,BonusFound", "--json"])
        .arg(&tmp)
        .output()
        .expect("run runs --targets");
    assert!(out_sub.status.success());
    let j_sub: serde_json::Value = serde_json::from_slice(&out_sub.stdout).expect("sub JSON");
    assert_eq!(j_sub["min_runs"], 1);
    assert_eq!(j_sub["conflicts"].as_array().unwrap().len(), 0);

    // 4. Truncated `jaquay runs --max-states 2` exits 1 fail-closed
    let out_tr = Command::new(jaquay_bin())
        .args(["runs", "--max-states", "2"])
        .arg(&tmp)
        .output()
        .expect("run runs truncated");
    assert_eq!(out_tr.status.code(), Some(1));

    let _ = fs::remove_file(&tmp);
}
