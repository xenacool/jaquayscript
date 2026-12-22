use std::fs;
use std::process::Command;

fn jaquay_bin() -> &'static str {
    env!("CARGO_BIN_EXE_jaquay")
}

#[test]
fn cli_blindspots_strict_consequences_and_html_sankey_ribbon() {
    let tmp_bad = std::env::temp_dir().join(format!(
        "jaquay_conseq_bad_{}.jaq",
        std::process::id()
    ));
    let tmp_good = std::env::temp_dir().join(format!(
        "jaquay_conseq_good_{}.jaq",
        std::process::id()
    ));

    let bad_src = r#"
enum Pick { P1, P2, P3 }
enum Ending { None, E1, E2, E3 }
region Hub, Secret;
state {
    loc: region = Hub;
    pick: Pick = P1;
    ending: Ending = None;
}
navmap {
    edge Hub <-> Secret when true;
}
action ChoosePick(p: Pick) {
    requires pick == P1 && p != P1;
    modifies pick;
    pick = p;
}
title: Council
location: Hub
requires: ending == None
modifies: ending
---
<<match (pick)>>
<<case (P1)>>
    <<set ending = E1>>
    <<emit Cutscene("generic")>>
    Herald: Ending 1.
<<case (P2)>>
    <<set ending = E2>>
    <<emit Cutscene("generic")>>
    Herald: Ending 2.
<<case (P3)>>
    <<set ending = E3>>
    <<emit Cutscene("generic")>>
    Herald: Ending 3.
<<endmatch>>
===
"#;
    let good_src = bad_src.replace(
        "edge Hub <-> Secret when true;",
        "edge Hub <-> Secret when ending == E2;",
    );

    fs::write(&tmp_bad, bad_src).unwrap();
    fs::write(&tmp_good, &good_src).unwrap();

    // 1. Default `jaquay blindspots --json` exits 0 and includes consequence_depth + emit_collapse
    let def_out = Command::new(jaquay_bin())
        .args(["blindspots", "--json"])
        .arg(&tmp_bad)
        .output()
        .expect("run blindspots --json");
    assert!(def_out.status.success());
    let def_json: serde_json::Value =
        serde_json::from_slice(&def_out.stdout).expect("valid blindspots JSON");
    assert!(def_json["consequence_depth"].is_array());
    assert!(def_json["emit_collapse"].is_array());
    assert_eq!(def_json["emit_collapse"][0]["flagged"], true);

    // 2. `--strict-consequences` exits 1 on bad model
    let strict_bad = Command::new(jaquay_bin())
        .args(["blindspots", "--strict-consequences"])
        .arg(&tmp_bad)
        .output()
        .expect("run blindspots --strict-consequences on bad");
    assert_eq!(strict_bad.status.code(), Some(1));
    let txt_bad = String::from_utf8_lossy(&strict_bad.stdout);
    assert!(txt_bad.contains("Consequence-depth audit"));
    assert!(txt_bad.contains("COLLAPSE"));

    // 3. `--strict-consequences` exits 0 on wired model
    let strict_good = Command::new(jaquay_bin())
        .args(["blindspots", "--strict-consequences"])
        .arg(&tmp_good)
        .output()
        .expect("run blindspots --strict-consequences on good");
    assert!(
        strict_good.status.success(),
        "expected good model to pass --strict-consequences:\n{}",
        String::from_utf8_lossy(&strict_good.stdout)
    );

    // 4. `jaquay graph --format html` embeds the Sankey collapse ribbon + JSON fields
    let html_out = Command::new(jaquay_bin())
        .args(["graph", "--format", "html"])
        .arg(&tmp_bad)
        .output()
        .expect("run graph --format html");
    assert!(html_out.status.success());
    let html_str = String::from_utf8(html_out.stdout).expect("utf8 html");
    assert!(html_str.contains("consequence-collapse-ribbon"));
    assert!(html_str.contains("Consequence-Depth &amp; Host-Effect Collapse Ribbon"));
    assert!(html_str.contains("\"emit_collapse\""));

    let _ = fs::remove_file(&tmp_bad);
    let _ = fs::remove_file(&tmp_good);
}
