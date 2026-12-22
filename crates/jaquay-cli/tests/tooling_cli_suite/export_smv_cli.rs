use std::process::Command;

fn bin() -> &'static str {
    env!("CARGO_BIN_EXE_jaquay")
}

fn repo_root() -> std::path::PathBuf {
    std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .unwrap()
        .parent()
        .unwrap()
        .to_path_buf()
}

#[test]
fn cli_check_symbolic_passes_and_emits_valid_json() {
    let act1 = repo_root().join("examples/linked_acts/act1_outskirts.jaq");
    let out = Command::new(bin())
        .args(["check", act1.to_str().unwrap(), "--symbolic", "--json"])
        .output()
        .expect("run jaquay check --symbolic");
    assert!(
        out.status.success(),
        "expected exit 0, stderr: {}",
        String::from_utf8_lossy(&out.stderr)
    );
    let v: serde_json::Value =
        serde_json::from_slice(&out.stdout).expect("valid JSON symbolic report");
    assert_eq!(v["backend"], "robbd");
    assert_eq!(v["overall_pass"], true);
    assert_eq!(v["reachable_states_exact"], 26);
}

#[test]
fn cli_check_symbolic_verifies_dialogue_ctl_and_marks_ltl_unsupported() {
    let dungeon = repo_root().join("examples/mini_jaquays/dungeon.jaq");
    let out = Command::new(bin())
        .args(["check", dungeon.to_str().unwrap(), "--symbolic", "--json"])
        .output()
        .expect("run jaquay check --symbolic on dialogue file");
    assert!(
        !out.status.success(),
        "overall_pass is false because dungeon.jaq has a Fair-LTL property"
    );
    let v: serde_json::Value =
        serde_json::from_slice(&out.stdout).expect("valid JSON symbolic report");
    assert_eq!(v["backend"], "robbd");
    assert_eq!(v["overall_pass"], false);
    let props = v["properties"].as_array().expect("properties array");
    // Every non-temporal property (invariants, deadlock_free, reachable, no_softlock, ctl) PASSES!
    for p in props {
        if p["kind"] == "temporal" {
            assert_eq!(p["verdict"], "UnsupportedInSymbolic");
        } else {
            assert_eq!(p["verdict"], "Pass", "expected Pass on property {p}");
        }
    }
}

#[test]
fn cli_export_smv_is_deterministic_and_well_formed() {
    let act1 = repo_root().join("examples/linked_acts/act1_outskirts.jaq");
    let out1 = Command::new(bin())
        .args(["export", act1.to_str().unwrap(), "--format", "smv"])
        .output()
        .expect("export smv #1");
    assert!(
        out1.status.success(),
        "stderr: {}",
        String::from_utf8_lossy(&out1.stderr)
    );
    let out2 = Command::new(bin())
        .args(["export", act1.to_str().unwrap(), "--format", "smv"])
        .output()
        .expect("export smv #2");
    assert!(out2.status.success());
    assert_eq!(out1.stdout, out2.stdout, "SMV export must be deterministic");

    let smv = String::from_utf8_lossy(&out1.stdout);
    assert!(smv.contains("MODULE main"));
    assert!(smv.contains("VAR\n"));
    assert!(smv.contains("INIT\n"));
    assert!(smv.contains("DEFINE\n  has_enabled_step :="));
    assert!(smv.contains("TRANS\n"));
    assert!(smv.contains("INVARSPEC NAME spec_CachePartition"));
    assert!(smv.contains("INVARSPEC NAME spec_GoldNeverZero"));
    assert!(smv.contains("CTLSPEC NAME spec_CanReachAct1Exit"));
}

#[test]
fn cli_export_smv_supports_out_flag_and_rejects_dialogue() {
    let act1 = repo_root().join("examples/linked_acts/act1_outskirts.jaq");
    let tmp = std::env::temp_dir().join("jaquay_test_act1.smv");
    let _ = std::fs::remove_file(&tmp);

    let out = Command::new(bin())
        .args([
            "export",
            act1.to_str().unwrap(),
            "--format",
            "smv",
            "--out",
            tmp.to_str().unwrap(),
        ])
        .output()
        .expect("export smv --out");
    assert!(
        out.status.success(),
        "stderr: {}",
        String::from_utf8_lossy(&out.stderr)
    );
    let content = std::fs::read_to_string(&tmp).expect("read exported .smv");
    assert!(content.contains("MODULE main"));
    let _ = std::fs::remove_file(&tmp);

    // Dialogue file must fail closed
    let dungeon = repo_root().join("examples/mini_jaquays/dungeon.jaq");
    let fail = Command::new(bin())
        .args(["export", dungeon.to_str().unwrap(), "--format", "smv"])
        .output()
        .expect("export smv on dialogue");
    assert!(!fail.status.success(), "SMV export must fail closed on dialogue");
    let stderr = String::from_utf8_lossy(&fail.stderr);
    assert!(
        stderr.contains("dialogue"),
        "expected dialogue fail-closed message, got: {stderr}"
    );
}

#[test]
fn cli_export_smv_emits_disjunctive_init_and_abs() {
    let tmp_jaq = std::env::temp_dir().join("jaquay_test_stage_a.jaq");
    std::fs::write(
        &tmp_jaq,
        r#"
        const LIMIT = 2;
        pure def mag(v: int) -> int = abs(v);
        state {
            x: int[-LIMIT..LIMIT] = one_of { -1, 1 };
        }
        action Step() {
            requires x < LIMIT;
            modifies x;
            x += 1;
        }
        invariant InRange: mag(x) <= LIMIT;
        "#,
    )
    .expect("write temp jaq");

    let out = Command::new(bin())
        .args(["export", tmp_jaq.to_str().unwrap(), "--format", "smv"])
        .output()
        .expect("export smv");
    let _ = std::fs::remove_file(&tmp_jaq);
    assert!(
        out.status.success(),
        "stderr: {}",
        String::from_utf8_lossy(&out.stderr)
    );
    let smv = String::from_utf8_lossy(&out.stdout);
    assert!(smv.contains("((s_x = -1)) | ((s_x = 1))"), "expected disjunctive INIT, got:\n{smv}");
    assert!(smv.contains("abs((s_x))"), "expected abs() in SMV, got:\n{smv}");
}

#[test]
fn cli_export_smv_supports_stage_b_region_set_filter_and_sum() {
    let tmp_jaq = std::env::temp_dir().join("jaquay_test_stage_b.jaq");
    std::fs::write(
        &tmp_jaq,
        r#"
        enum Gem { Ruby, Jade }
        region Start, Vault;
        state {
            loc: region = Start;
            seen: set<Region> = {Start};
            bag: set<Gem> = {Ruby};
            price: map<Gem, int[1..3]> = { Ruby: 2, Jade: 3 };
        }
        navmap {
            edge Start <-> Vault when true;
        }
        action Mark() {
            requires true;
            modifies seen;
            seen = seen union {loc};
        }
        invariant TotalVal: sum(filter(bag, g => price[g] >= 2), g => price[g]) >= 2;
        invariant StartSeen: Start in seen;
        "#,
    )
    .expect("write temp jaq");

    let out = Command::new(bin())
        .args(["export", tmp_jaq.to_str().unwrap(), "--format", "smv"])
        .output()
        .expect("export smv");
    let _ = std::fs::remove_file(&tmp_jaq);
    assert!(
        out.status.success(),
        "stderr: {}",
        String::from_utf8_lossy(&out.stderr)
    );
    let smv = String::from_utf8_lossy(&out.stdout);
    assert!(smv.contains("s_seen__Start : boolean;"), "expected RegionSet SMV var:\n{smv}");
    assert!(smv.contains("INVARSPEC NAME spec_TotalVal"), "expected TotalVal spec:\n{smv}");
    assert!(smv.contains("INVARSPEC NAME spec_StartSeen"), "expected StartSeen spec:\n{smv}");
}

#[test]
fn cli_export_smv_supports_stage_c_ctl_and_nested_ltl() {
    let tmp_jaq = std::env::temp_dir().join("jaquay_test_stage_c.jaq");
    std::fs::write(
        &tmp_jaq,
        r#"
        state {
            s: int[0..2] = 0;
        }
        action Step() {
            requires s < 2;
            modifies s;
            s += 1;
        }
        ctl NextOne: EX (s == 1);
        ctl AllNextPos: AX (s >= 1);
        ctl ReleaseTwo: A [ (s == 1) R (s <= 2) ];
        temporal Recurrence: []<> (s == 2);
        temporal NextStep: next (s == 1);
        temporal ReleaseLtl: (s == 1) release (s <= 2);
        "#,
    )
    .expect("write temp jaq");

    let out = Command::new(bin())
        .args(["export", tmp_jaq.to_str().unwrap(), "--format", "smv"])
        .output()
        .expect("export smv");
    let _ = std::fs::remove_file(&tmp_jaq);
    assert!(
        out.status.success(),
        "stderr: {}",
        String::from_utf8_lossy(&out.stderr)
    );
    let smv = String::from_utf8_lossy(&out.stdout);
    assert!(smv.contains("CTLSPEC NAME spec_NextOne := (EX "), "expected EX in SMV:\n{smv}");
    assert!(smv.contains("CTLSPEC NAME spec_AllNextPos := (AX "), "expected AX in SMV:\n{smv}");
    assert!(smv.contains("CTLSPEC NAME spec_ReleaseTwo :="), "expected AR in SMV:\n{smv}");
    assert!(smv.contains("LTLSPEC NAME spec_Recurrence := (G (F ("), "expected G F in SMV:\n{smv}");
    assert!(smv.contains("LTLSPEC NAME spec_NextStep := (X ("), "expected X in SMV:\n{smv}");
    assert!(smv.contains("LTLSPEC NAME spec_ReleaseLtl :=") && smv.contains(" V "), "expected Release (V) in SMV:\n{smv}");
}

#[test]
fn cli_export_smv_supports_stage_d_records_and_lists() {
    let tmp_jaq = std::env::temp_dir().join("jaquay_test_stage_d.jaq");
    std::fs::write(
        &tmp_jaq,
        r#"
        record Hero { hp: int[0..3], ok: bool }
        state {
            hero: Hero = one_of { { hp: 1, ok: true }, { hp: 2, ok: false } };
            bag: list<int[0..2], 2> = [1];
        }
        action Push() {
            requires len(bag) < 2;
            modifies bag, hero.hp;
            bag = append(bag, 2);
            hero.hp = min(3, hero.hp + 1);
        }
        invariant BagBound: len(bag) <= 2 && contains(bag, 1);
        invariant HeroAlive: hero.hp >= 1;
        "#,
    )
    .expect("write temp jaq");

    let out = Command::new(bin())
        .args(["export", tmp_jaq.to_str().unwrap(), "--format", "smv"])
        .output()
        .expect("export smv");
    let _ = std::fs::remove_file(&tmp_jaq);
    assert!(
        out.status.success(),
        "stderr: {}",
        String::from_utf8_lossy(&out.stderr)
    );
    let smv = String::from_utf8_lossy(&out.stdout);
    assert!(smv.contains("s_hero__hp : 0..3;"), "expected sanitized record field var:\n{smv}");
    assert!(smv.contains("s_bag__len : 0..2;"), "expected list len var:\n{smv}");
    assert!(smv.contains("s_bag__0 : 0..2;"), "expected list slot var:\n{smv}");
    assert!(smv.contains("INVARSPEC NAME spec_BagBound"), "expected BagBound spec:\n{smv}");
    assert!(smv.contains("INVARSPEC NAME spec_HeroAlive"), "expected HeroAlive spec:\n{smv}");
}
