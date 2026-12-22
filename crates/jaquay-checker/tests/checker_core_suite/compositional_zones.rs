// Integration & negative tests for Stage 2 Compositional Assume-Guarantee Zone Contracts (I-R3).

use jaquay_checker::{CheckConfig, check_program, check_zones};
use jaquay_ir::compile_program;
use jaquay_lang::parse_program;
use std::path::PathBuf;

fn repo_path(rel: &str) -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("../..")
        .join(rel)
}

fn compile_str(src: &str) -> jaquay_ir::CompiledProgram {
    let ast = parse_program(src).expect("parse zone");
    compile_program(&ast).expect("compile zone")
}

#[test]
fn three_act_linked_zones_verify_compositionally_with_additive_state_space() {
    let z1 = compile_str(&std::fs::read_to_string(repo_path("examples/linked_acts/act1_outskirts.jaq")).unwrap());
    let z2 = compile_str(&std::fs::read_to_string(repo_path("examples/linked_acts/act2_catacombs.jaq")).unwrap());
    let z3 = compile_str(&std::fs::read_to_string(repo_path("examples/linked_acts/act3_citadel.jaq")).unwrap());

    // Deliberately pass out-of-order to verify topological sort resolves Act1 -> Act2 -> Act3!
    let rep = check_zones(&[z3, z1, z2], CheckConfig { max_states: 50_000 });
    assert!(rep.acyclic, "errors: {:?}", rep.errors);
    assert!(rep.overall_pass, "compositional check failed: {rep:#?}");
    assert_eq!(
        rep.topological_order,
        vec!["Act1_Outskirts", "Act2_Catacombs", "Act3_Citadel"]
    );
    assert_eq!(rep.zones.len(), 3);
    assert_eq!(rep.links.len(), 2);
    assert!(rep.links.iter().all(|l| l.passed));
    assert!(
        (rep.total_additive_states as u128) < rep.estimated_monolithic_product_states,
        "compositional additive states ({}) must be strictly smaller than product ({})",
        rep.total_additive_states,
        rep.estimated_monolithic_product_states
    );
}

#[test]
fn compositional_rejects_broken_guarantee_link_fail_closed() {
    let z1_broken = r#"
zone ActA {
    exports { has_key, gold };
    assumes_on_entry: true;
    exit_when: has_key;
    guarantees_on_exit: has_key;
    transitions_to: ActB;
}
region R1;
state {
    loc: region = R1;
    has_key: bool = false;
    gold: int[0..1] = 0;
}
action GrabKey() {
    requires !has_key;
    modifies has_key;
    has_key = true;
}
"#;
    let z2 = r#"
zone ActB {
    imports { has_key, gold };
    assumes_on_entry: has_key && gold >= 1;
    exit_when: done;
    guarantees_on_exit: done;
}
region R2;
state {
    loc: region = R2;
    has_key: bool = true;
    gold: int[0..1] = 1;
    done: bool = false;
}
action Finish() {
    requires !done && gold >= 1;
    modifies done;
    done = true;
}
no_softlock Winnable: AG (!done => EF done);
"#;

    let rep = check_zones(
        &[compile_str(z1_broken), compile_str(z2)],
        CheckConfig { max_states: 10_000 },
    );
    assert!(rep.acyclic);
    assert!(!rep.overall_pass, "broken ActA -> ActB gold link MUST fail closed");
    assert_eq!(rep.links.len(), 1);
    assert!(!rep.links[0].passed);
    assert!(
        rep.links[0].detail.contains("assumes_on_entry"),
        "{}",
        rep.links[0].detail
    );
}

#[test]
fn compositional_rejects_circular_zone_dependencies_fail_closed() {
    let za = r#"
zone ZoneA {
    exports { flag };
    imports { flag };
    assumes_on_entry: true;
    exit_when: flag;
    guarantees_on_exit: flag;
    transitions_to: ZoneB;
}
region A;
state { loc: region = A; flag: bool = true; }
"#;
    let zb = r#"
zone ZoneB {
    exports { flag };
    imports { flag };
    assumes_on_entry: true;
    exit_when: flag;
    guarantees_on_exit: flag;
    transitions_to: ZoneA;
}
region B;
state { loc: region = B; flag: bool = true; }
"#;

    let rep = check_zones(
        &[compile_str(za), compile_str(zb)],
        CheckConfig { max_states: 10_000 },
    );
    assert!(!rep.acyclic, "circular zones must set acyclic=false");
    assert!(!rep.overall_pass, "circular assume-guarantee must fail closed per I-R3");
    assert!(rep.errors.iter().any(|e| e.contains("circular")));
}

#[test]
fn compositional_rejects_unsatisfiable_assumes_and_unreachable_exit() {
    let vacuous = r#"
zone Vacuous {
    imports { x };
    assumes_on_entry: x > 5;
    exit_when: x == 0;
}
region R;
state { loc: region = R; x: int[0..2] = 0; }
"#;
    let rep_vac = check_zones(&[compile_str(vacuous)], CheckConfig { max_states: 1000 });
    assert!(!rep_vac.overall_pass);
    assert!(rep_vac.errors.iter().any(|e| e.contains("unsatisfiable")));

    let dead_exit = r#"
zone DeadExit {
    assumes_on_entry: true;
    exit_when: done;
    guarantees_on_exit: done;
}
region R;
state { loc: region = R; done: bool = false; }
"#;
    let rep_dead = check_zones(&[compile_str(dead_exit)], CheckConfig { max_states: 1000 });
    assert!(!rep_dead.overall_pass);
    assert!(!rep_dead.zones[0].exit_reachable);
}

#[test]
fn compositional_matches_monolithic_verdict_on_equivalent_stitched_game() {
    // Small 2-zone system where Act 1 grants key and Act 2 unlocks door with key
    let z1 = compile_str(
        r#"
zone Z1 {
    exports { key };
    assumes_on_entry: true;
    exit_when: key;
    guarantees_on_exit: key;
    transitions_to: Z2;
}
region Hall;
state { loc: region = Hall; key: bool = false; }
action FindKey() { requires !key; modifies key; key = true; }
no_softlock ReachExit: AG (!key => EF key);
"#,
    );
    let z2 = compile_str(
        r#"
zone Z2 {
    imports { key };
    assumes_on_entry: key;
    exit_when: won;
    guarantees_on_exit: won;
}
region Vault;
state { loc: region = Vault; key: bool = true; won: bool = false; }
action Unlock() { requires key && !won; modifies won; won = true; }
no_softlock AlwaysWin: AG (!won => EF won);
"#,
    );
    let mono = compile_str(
        r#"
region Hall, Vault;
state { loc: region = Hall; key: bool = false; won: bool = false; }
navmap { edge Hall -> Vault when key; }
action FindKey() { requires at(Hall) && !key; modifies key; key = true; }
action Unlock() { requires at(Vault) && key && !won; modifies won; won = true; }
no_softlock AlwaysWin: AG (!won => EF won);
"#,
    );

    let comp_rep = check_zones(&[z1, z2], CheckConfig { max_states: 1000 });
    let mono_rep = check_program(&mono, CheckConfig { max_states: 1000 });
    assert_eq!(comp_rep.overall_pass, mono_rep.overall_pass);
    assert!(comp_rep.overall_pass);
}

#[test]
fn compositional_rejects_intra_zone_softlock_even_when_exit_exists_and_no_manual_ctl() {
    // Regression test for Composition.lean::compositional_noSoftlock hypothesis `hExitA`:
    // Act1 CAN reach exit_when (`has_key`), AND declares NO manual `no_softlock` property,
    // but `BurnBridge` traps the player in a state that can NEVER reach `exit_when`.
    // Previously `compose.rs` only checked `!exit_states.is_empty()` and falsely passed!
    let z1_softlock = compile_str(
        r#"
zone Act1_Trap {
    exports { has_key };
    assumes_on_entry: true;
    exit_when: has_key;
    guarantees_on_exit: has_key;
    transitions_to: Act2_Goal;
}
region Hall;
state {
    loc: region = Hall;
    has_key: bool = false;
    burned: bool = false;
}
action GrabKey() {
    requires !has_key && !burned;
    modifies has_key;
    has_key = true;
}
action BurnBridge() {
    requires !has_key && !burned;
    modifies burned;
    burned = true;
}
"#,
    );
    let z2 = compile_str(
        r#"
zone Act2_Goal {
    imports { has_key };
    assumes_on_entry: has_key;
    exit_when: won;
    guarantees_on_exit: won;
}
region Vault;
state {
    loc: region = Vault;
    has_key: bool = true;
    won: bool = false;
}
action Win() {
    requires has_key && !won;
    modifies won;
    won = true;
}
no_softlock Winnable: AG (!won => EF won);
"#,
    );

    let rep = check_zones(&[z1_softlock, z2], CheckConfig { max_states: 1000 });
    assert!(rep.acyclic);
    assert!(
        !rep.overall_pass,
        "non-terminal zone with intra-zone softlock MUST fail closed (violates hExitA)"
    );
    assert!(!rep.zones[0].all_states_can_exit);
    assert!(!rep.zones[0].exit_reachable);
    assert!(
        rep.zones[0].exit_guarantee_detail.contains("hExitA"),
        "expected hExitA diagnostic, got: {}",
        rep.zones[0].exit_guarantee_detail
    );
}
