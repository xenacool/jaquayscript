use std::fs;
use std::process::Command;

fn jaquay_bin() -> &'static str {
    env!("CARGO_BIN_EXE_jaquay")
}

#[test]
fn cli_budget_json_exit_codes_strict_and_explicit_axes() {
    let tmp_bad = std::env::temp_dir().join(format!("jaquay_budget_bad_{}.jaq", std::process::id()));
    let tmp_zero = std::env::temp_dir().join(format!("jaquay_budget_zero_{}.jaq", std::process::id()));
    let tmp_ok = std::env::temp_dir().join(format!("jaquay_budget_ok_{}.jaq", std::process::id()));

    let mk = |max_steps: i64| {
        format!(
            r#"
region Hub;
state {{
    loc: region = Hub;
    rep: int[0..12] = 0;
    steps: int[0..12] = 0;
}}
action EarnRep() {{
    requires steps < {max_steps};
    modifies steps, rep;
    steps +|= 1;
    rep +|= 1;
}}
tag HighRep = rep >= 5;
"#
        )
    };

    fs::write(&tmp_bad, mk(4)).unwrap();
    fs::write(&tmp_zero, mk(5)).unwrap();
    fs::write(&tmp_ok, mk(6)).unwrap();

    // 1. Unreachable threshold (4 < 5): exit 1, JSON reports slack = -1
    let out_bad = Command::new(jaquay_bin())
        .args(["budget", "--json"])
        .arg(&tmp_bad)
        .output()
        .expect("run budget bad");
    assert_eq!(out_bad.status.code(), Some(1));
    let j_bad: serde_json::Value = serde_json::from_slice(&out_bad.stdout).expect("bad JSON");
    assert_eq!(j_bad["overall_pass"], false);
    assert_eq!(j_bad["counters"][0]["thresholds"][0]["slack"], -1);
    assert_eq!(j_bad["counters"][0]["thresholds"][0]["status"], "Unreachable");

    // 2. Zero-slack threshold (5 == 5): exit 0 default, exit 1 under --strict!
    let out_z = Command::new(jaquay_bin())
        .args(["budget"])
        .arg(&tmp_zero)
        .output()
        .expect("run budget zero");
    assert!(out_z.status.success());
    let out_z_strict = Command::new(jaquay_bin())
        .args(["budget", "--strict"])
        .arg(&tmp_zero)
        .output()
        .expect("run budget zero strict");
    assert_eq!(out_z_strict.status.code(), Some(1));

    // 3. Healthy threshold (6 > 5): exit 0 under --strict!
    let out_ok = Command::new(jaquay_bin())
        .args(["budget", "--strict", "--json"])
        .arg(&tmp_ok)
        .output()
        .expect("run budget ok");
    assert!(out_ok.status.success());
    let j_ok: serde_json::Value = serde_json::from_slice(&out_ok.stdout).expect("ok JSON");
    assert_eq!(j_ok["strict_pass"], true);
    assert_eq!(j_ok["counters"][0]["thresholds"][0]["slack"], 1);

    // 4. Explicit `--axes` validation and JSON output
    let tmp_axes = std::env::temp_dir().join(format!("jaquay_budget_axes_{}.jaq", std::process::id()));
    fs::write(
        &tmp_axes,
        r#"
region Hub;
state {
    loc: region = Hub;
    law: int[-2..2] = 0;
    good: int[-2..2] = 0;
}
action ShiftLaw(d: int[-1..1]) { requires d != 0; modifies law; law +|= d; }
action ShiftGood(d: int[-1..1]) { requires d != 0; modifies good; good +|= d; }
"#,
    )
    .unwrap();
    let out_ax = Command::new(jaquay_bin())
        .args(["budget", "--axes", "law,good", "--json"])
        .arg(&tmp_axes)
        .output()
        .expect("run budget axes");
    assert!(out_ax.status.success());
    let j_ax: serde_json::Value = serde_json::from_slice(&out_ax.stdout).expect("axes JSON");
    assert_eq!(j_ax["axis_planes"][0]["total_cells"], 9);
    assert_eq!(j_ax["axis_planes"][0]["reachable_cells"], 9);

    let _ = fs::remove_file(&tmp_bad);
    let _ = fs::remove_file(&tmp_zero);
    let _ = fs::remove_file(&tmp_ok);
    let _ = fs::remove_file(&tmp_axes);
}
