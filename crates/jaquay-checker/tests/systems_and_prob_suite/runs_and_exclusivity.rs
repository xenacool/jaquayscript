use jaquay_checker::{
    CheckConfig, CheckOptions, RunsConfig, SymbolicConfig, Verdict, audit_runs, check_program,
    check_program_slice, check_program_symbolic,
};
use jaquay_ir::compile_program;
use jaquay_lang::parse_program;
use std::collections::BTreeSet;

fn compile(src: &str) -> jaquay_ir::CompiledProgram {
    let ast = parse_program(src).expect("program parses");
    compile_program(&ast).expect("program compiles")
}

#[test]
fn two_exclusive_factions_plus_shared_relic_exact_two_runs_and_replayed_witnesses() {
    let src = r#"
enum Allegiance { Unpledged, Guild, Watch }
region Square, Vault;
state {
    loc: region = Square;
    allegiance: Allegiance = Unpledged;
    has_relic: bool = false;
}
navmap {
    edge Square <-> Vault when true;
}
action PledgeGuild() {
    requires at(Square) && allegiance == Unpledged;
    modifies allegiance;
    allegiance = Guild;
}
action PledgeWatch() {
    requires at(Square) && allegiance == Unpledged;
    modifies allegiance;
    allegiance = Watch;
}
action ClaimRelic() {
    requires at(Vault) && !has_relic;
    modifies has_relic;
    has_relic = true;
}
tag GuildEnding = allegiance == Guild;
tag WatchEnding = allegiance == Watch;
tag VaultRelic = has_relic;

mutually_exclusive FactionsExclusive: (GuildEnding, WatchEnding);
co_reachable GuildAndRelic: (GuildEnding, VaultRelic);
co_reachable WatchAndRelic: (WatchEnding, VaultRelic);
"#;
    let prog = compile(src);

    // Explicit & symbolic parity on `mutually_exclusive` and `co_reachable` properties.
    let exp = check_program(&prog, CheckConfig::default());
    let sym = check_program_symbolic(&prog, SymbolicConfig::default()).expect("sym ok");
    assert!(exp.overall_pass, "explicit should pass: {:?}", exp.properties);
    assert!(sym.overall_pass, "symbolic should pass: {:?}", sym.properties);
    assert_eq!(exp.properties.len(), 3);
    assert_eq!(sym.properties.len(), 3);

    // `audit_runs` exact 2-run minimum cover + 1 conflict edge.
    let rep = audit_runs(&prog, RunsConfig::default(), None).expect("runs ok");
    assert!(!rep.truncated);
    assert!(rep.overall_pass);
    assert!(rep.exact_cover);
    assert_eq!(rep.reachable_target_count, 3);
    assert_eq!(rep.conflicts.len(), 1);
    assert_eq!(rep.conflicts[0].target_a, "GuildEnding");
    assert_eq!(rep.conflicts[0].target_b, "WatchEnding");
    assert_eq!(rep.clique_lower_bound, 2);
    assert_eq!(rep.min_runs, Some(2));
    assert_eq!(rep.playthroughs.len(), 2);

    let mut covered_union = BTreeSet::new();
    for run in &rep.playthroughs {
        assert!(run.trace_replayed, "run witness must replay cleanly");
        assert!(!run.trace.is_empty());
        for t in &run.covered_targets {
            covered_union.insert(t.clone());
        }
    }
    assert_eq!(
        covered_union,
        BTreeSet::from([
            "GuildEnding".to_string(),
            "WatchEnding".to_string(),
            "VaultRelic".to_string()
        ])
    );
}

#[test]
fn sequential_order_only_co_reachable_passes_both_backends_in_one_run() {
    // Stage 1 and Stage 2 NEVER hold simultaneously (`stage == 1 && stage == 2` is false),
    // yet a single run visits Stage 1 then Stage 2!
    let src = r#"
region Keep;
state {
    loc: region = Keep;
    stage: int[0..2] = 0;
}
action EnterStage1() { requires stage == 0; modifies stage; stage = 1; }
action EnterStage2() { requires stage == 1; modifies stage; stage = 2; }
tag StageOne = stage == 1;
tag StageTwo = stage == 2;
co_reachable (StageOne, StageTwo);
mutually_exclusive BadExclusive: (StageOne, StageTwo);
"#;
    let prog = compile(src);
    let exp = check_program(&prog, CheckConfig::default());
    let sym = check_program_symbolic(&prog, SymbolicConfig::default()).expect("sym ok");

    assert_eq!(exp.properties[0].verdict, Verdict::Pass);
    assert_eq!(sym.properties[0].verdict, Verdict::Pass);
    assert!(exp.properties[0].trace_replayed);
    assert_eq!(exp.properties[1].verdict, Verdict::Fail);
    assert_eq!(sym.properties[1].verdict, Verdict::Fail);
    assert!(exp.properties[1].trace_replayed);

    let rep = audit_runs(&prog, RunsConfig::default(), None).expect("runs ok");
    assert_eq!(rep.conflicts.len(), 0);
    assert_eq!(rep.min_runs, Some(1));
    assert!(rep.playthroughs[0].trace_replayed);
    assert_eq!(rep.playthroughs[0].covered_targets.len(), 2);
}

#[test]
fn accidental_exclusivity_three_way_clique_slice_unsup_and_truncation_fail_closed() {
    // Accidental lock bug: doing QuestA flips `door_sealed`, locking out QuestB!
    let buggy = r#"
region Courtyard;
state {
    loc: region = Courtyard;
    door_sealed: bool = false;
    quest_a: bool = false;
    quest_b: bool = false;
    faction: int[0..3] = 0;
}
action DoQuestA() {
    requires !quest_a && !quest_b;
    modifies quest_a, door_sealed;
    quest_a = true;
    door_sealed = true;
}
action DoQuestB() {
    requires !quest_b && !door_sealed && !quest_a;
    modifies quest_b, door_sealed;
    quest_b = true;
    door_sealed = true;
}
action PickFaction(f: int[1..3]) {
    requires faction == 0;
    modifies faction;
    faction = f;
}
tag QuestA = quest_a;
tag QuestB = quest_b;
tag F1 = faction == 1;
tag F2 = faction == 2;
tag F3 = faction == 3;
slice AbstractDoor { abstract door_sealed; }
co_reachable BothQuests: (QuestA, QuestB);
"#;
    let prog_bug = compile(buggy);
    let exp_bug = check_program(&prog_bug, CheckConfig::default());
    let sym_bug = check_program_symbolic(&prog_bug, SymbolicConfig::default()).expect("sym bug ok");
    assert_eq!(exp_bug.properties[0].verdict, Verdict::Fail);
    assert_eq!(sym_bug.properties[0].verdict, Verdict::Fail);

    // Slice returns UnsupportedInSlice (never false Pass!).
    let slice_rep =
        check_program_slice(&prog_bug, "AbstractDoor", CheckOptions::default()).expect("slice ok");
    assert_eq!(
        slice_rep.properties[0].report.verdict,
        Verdict::UnsupportedInSlice
    );

    // Fix accidental conflict -> `co_reachable` passes in both explicit & symbolic!
    let fixed = buggy
        .replace("requires !quest_a && !quest_b;", "requires !quest_a;")
        .replace("requires !quest_b && !door_sealed && !quest_a;", "requires !quest_b;");
    let prog_fix = compile(&fixed);
    let exp_fix = check_program(&prog_fix, CheckConfig::default());
    let sym_fix = check_program_symbolic(&prog_fix, SymbolicConfig::default()).expect("sym fix ok");
    assert_eq!(exp_fix.properties[0].verdict, Verdict::Pass);
    assert_eq!(sym_fix.properties[0].verdict, Verdict::Pass);
    assert!(exp_fix.properties[0].trace_replayed);

    // 3-way mutually exclusive faction clique (`F1, F2, F3`) -> exact `min_runs == 3`!
    let rep_fix = audit_runs(&prog_fix, RunsConfig::default(), None).expect("runs fix ok");
    assert_eq!(rep_fix.clique_lower_bound, 3);
    assert_eq!(rep_fix.min_runs, Some(3));
    assert!(rep_fix.exact_cover);
    assert!(rep_fix.playthroughs.iter().all(|r| r.trace_replayed));

    // Truncated exploration fails closed (`min_runs = None`, `overall_pass = false`).
    let rep_trunc = audit_runs(&prog_fix, RunsConfig { max_states: 2 }, None).expect("trunc ok");
    assert!(rep_trunc.truncated);
    assert_eq!(rep_trunc.min_runs, None);
    assert!(!rep_trunc.overall_pass);
}
