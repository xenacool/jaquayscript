use jaquay_checker::{
    CheckConfig, SymbolicConfig, check_program, check_program_symbolic,
    compute_reaction_matrix_explicit, compute_reaction_matrix_symbolic,
};
use jaquay_ir::compile_program;
use jaquay_lang::parse_program;

/// 5-axis NavMap + Yarn CRPG world:
///   faction:        { Neutral, Guild, Rebels }      (3)
///   boss_alive:     { false, true }                 (2)
///   betrayed_guide: { false, true }                 (2)
///   relic:          { Unclaimed, Stolen, Returned } (3)
///   alarm_lvl:      { 0, 1, 2 }                     (3)
/// Static Cartesian product = 3 * 2 * 2 * 3 * 3 = 108 combinations.
/// Reachable combinations at CouncilHall are strictly pruned by world causality:
///   - Only Guild route can kill the boss (`!boss_alive => faction == Guild && alarm_lvl >= 1`).
///   - Only Rebels route can betray the guide (`betrayed_guide => faction == Rebels`).
///   - Relic can be Returned only if !betrayed_guide; Stolen only raises alarm_lvl >= 1.
fn five_axis_world_source(extra_arms: &str, omit_rebel_stolen: bool) -> String {
    let rebel_stolen_arm = if omit_rebel_stolen {
        ""
    } else {
        r#"
<<case (Rebels, true, true, Stolen, 2)>>
    Council: "You betrayed your guide and stole the relic under red alert!"
    <<set council_outcome = Chaos>>
"#
    };

    format!(
        r#"
region Hub, Vault, CouncilHall;

enum Faction {{ Neutral, Guild, Rebels }}
enum Relic {{ Unclaimed, Stolen, Returned }}
enum Outcome {{ Pending, GuildVictory, RebelPact, Chaos, Stalemate }}

state {{
    location: region = Hub;
    faction: Faction = Neutral;
    boss_alive: bool = true;
    betrayed_guide: bool = false;
    relic: Relic = Unclaimed;
    alarm_lvl: int[0..2] = 0;
    council_outcome: Outcome = Pending;
}}

navmap {{
    edge Hub <-> Vault;
    edge Hub <-> CouncilHall when faction != Neutral;
}}

action JoinGuild() {{
    requires location == Hub && faction == Neutral;
    modifies faction;
    faction = Guild;
}}

action JoinRebels() {{
    requires location == Hub && faction == Neutral;
    modifies faction;
    faction = Rebels;
}}

action SlayBoss() {{
    requires location == Vault && faction == Guild && boss_alive && relic == Unclaimed;
    modifies boss_alive, alarm_lvl;
    boss_alive = false;
    alarm_lvl = 1;
}}

action ReturnRelic() {{
    requires location == Vault && !betrayed_guide && relic == Unclaimed && (faction == Guild || faction == Rebels);
    modifies relic;
    relic = Returned;
}}

action BetrayAndSteal() {{
    requires location == Vault && faction == Rebels && !betrayed_guide && relic == Unclaimed;
    modifies betrayed_guide, relic, alarm_lvl;
    betrayed_guide = true;
    relic = Stolen;
    alarm_lvl = 2;
}}

title: CouncilSummons
location: CouncilHall
requires: council_outcome == Pending
modifies: council_outcome
---
<<match (faction, boss_alive, betrayed_guide, relic, alarm_lvl) exhaustive_reachable>>
<<case (Guild, true, false, Unclaimed, 0)>>
    Council: "Guild envoy arrived empty-handed."
    <<set council_outcome = Stalemate>>
<<case (Guild, true, false, Returned, 0)>>
    Council: "Guild returned the relic peacefully."
    <<set council_outcome = GuildVictory>>
<<case (Guild, false, false, Unclaimed, 1)>>
    Council: "Guild slew the warden without recovering the relic."
    <<set council_outcome = Stalemate>>
<<case (Guild, false, false, Returned, 1)>>
    Council: "Guild slew the warden and returned the relic!"
    <<set council_outcome = GuildVictory>>
<<case (Rebels, true, false, Unclaimed, 0)>>
    Council: "Rebels arrived with nothing to bargain."
    <<set council_outcome = Stalemate>>
<<case (Rebels, true, false, Returned, 0)>>
    Council: "Rebels returned the relic in good faith."
    <<set council_outcome = RebelPact>>
{rebel_stolen_arm}{extra_arms}
<<endmatch>>
===

invariant CausalAlarm: alarm_lvl == 2 => (faction == Rebels && betrayed_guide && relic == Stolen);
invariant CausalBoss: !boss_alive => (faction == Guild && alarm_lvl == 1);
reachable GuildWin: council_outcome == GuildVictory;
reachable RebelWin: council_outcome == RebelPact;
no_softlock CanAlwaysReachCouncil: AG (EF (council_outcome != Pending));
"#
    )
}

#[test]
fn five_variable_exhaustive_reachable_yarn_match_passes_explicit_and_symbolic() {
    let src = five_axis_world_source("", false);
    let ast = parse_program(&src).expect("parse 5-axis spec");
    let prog = compile_program(&ast).expect("compile 5-axis spec");
    assert_eq!(prog.reaction_tables.len(), 1);
    assert_eq!(prog.reaction_tables[0].arms.len(), 7);

    let exp = check_program(&prog, CheckConfig { max_states: 50_000 });
    assert!(exp.overall_pass, "explicit failed: {:#?}\n{:#?}", exp.runtime_errors, exp.properties);
    assert!(
        exp.unreachable_match_arms.is_empty(),
        "expected 0 dead arms, got {:?}",
        exp.unreachable_match_arms
    );

    let sym = check_program_symbolic(&prog, SymbolicConfig::default()).expect("symbolic ROBBD");
    assert!(sym.overall_pass, "symbolic failed: {:#?}\n{:#?}", sym.runtime_errors, sym.properties);
    assert_eq!(sym.reachable_states_exact, Some(exp.states_explored as u128));
    assert!(
        sym.unreachable_match_arms.is_empty(),
        "expected 0 symbolic dead arms, got {:?}",
        sym.unreachable_match_arms
    );
}

#[test]
fn missing_one_reachable_5_tuple_fails_closed_with_replayed_trace_in_both_backends() {
    let src = five_axis_world_source("", true);
    let ast = parse_program(&src).expect("parse");
    let prog = compile_program(&ast).expect("compile");

    let exp = check_program(&prog, CheckConfig { max_states: 50_000 });
    assert!(!exp.overall_pass, "missing reachable tuple must fail closed");
    assert!(!exp.runtime_errors.is_empty(), "expected UncoveredMatch runtime error");
    let err = &exp.runtime_errors[0];
    assert!(
        err.detail.contains("UncoveredMatch")
            && err.detail.contains("(Rebels, true, true, Stolen, 2)"),
        "expected exact missing 5-tuple in detail, got: {}",
        err.detail
    );
    assert!(err.trace_replayed, "explicit counterexample trace must replay cleanly");
    assert!(!err.trace.is_empty());

    let sym = check_program_symbolic(&prog, SymbolicConfig::default()).expect("symbolic ROBBD");
    assert!(!sym.overall_pass, "symbolic must also fail closed on missing reachable tuple");
    assert!(!sym.runtime_errors.is_empty());
    let serr = &sym.runtime_errors[0];
    assert!(
        serr.detail.contains("UncoveredMatch")
            && serr.detail.contains("(Rebels, true, true, Stolen, 2)"),
        "expected exact missing 5-tuple in symbolic detail, got: {}",
        serr.detail
    );
    assert!(serr.trace_replayed, "symbolic counterexample trace must replay cleanly");
}

#[test]
fn impossible_arm_is_flagged_as_dead_arm_identically_in_explicit_and_symbolic() {
    let impossible = r#"
<<case (Guild, true, true, Stolen, 2)>>
    Council: "Impossible Guild betrayal!"
    <<set council_outcome = Chaos>>
"#;
    let src = five_axis_world_source(impossible, false);
    let ast = parse_program(&src).expect("parse");
    let prog = compile_program(&ast).expect("compile");

    let exp = check_program(&prog, CheckConfig { max_states: 50_000 });
    assert!(exp.overall_pass);
    assert_eq!(exp.unreachable_match_arms.len(), 1);
    assert!(
        exp.unreachable_match_arms[0].contains("(Guild, true, true, Stolen, 2)"),
        "unexpected dead arm label: {:?}",
        exp.unreachable_match_arms
    );

    let sym = check_program_symbolic(&prog, SymbolicConfig::default()).expect("symbolic");
    assert!(sym.overall_pass);
    assert_eq!(
        sym.unreachable_match_arms, exp.unreachable_match_arms,
        "explicit and symbolic dead-arm diagnostics must agree bit-for-bit"
    );
}

#[test]
fn exhaustive_reachable_forbids_default_catch_all_at_compile_time() {
    let bad_action = r#"
region R;
enum A { X, Y }
state { location: region = R; a: A = X; b: bool = false; out: int[0..2] = 0; }
action Step() {
    modifies out;
    match (a, b) exhaustive_reachable {
        (X, false) => { out = 1; },
        _ => { out = 2; }
    }
}
"#;
    let err = compile_program(&parse_program(bad_action).unwrap()).unwrap_err();
    assert!(err.to_string().contains("exhaustive_reachable"), "{err}");

    let bad_yarn = r#"
region R;
enum A { X, Y }
state { location: region = R; a: A = X; b: bool = false; out: int[0..2] = 0; }
title: Talk
location: R
modifies: out
---
<<match (a, b) exhaustive_reachable>>
<<case (X, false)>>
    <<set out = 1>>
<<default>>
    <<set out = 2>>
<<endmatch>>
===
"#;
    let err2 = compile_program(&parse_program(bad_yarn).unwrap()).unwrap_err();
    assert!(err2.to_string().contains("exhaustive_reachable"), "{err2}");
}

#[test]
fn tuple_match_in_pure_expr_and_action_stmts_with_wildcards() {
    let src = r#"
region Hub;
enum Side { Light, Dark }
state {
    location: region = Hub;
    side: Side = Light;
    has_key: bool = false;
    rank: int[0..1] = 0;
    score: int[0..10] = 0;
}

pure def bonus(s: Side, k: bool, r: int[0..1]) -> int =
    match (s, k, r) {
        (Light, true, _) => 5,
        (Dark, true, 1) => 8,
        (Dark, true, 0) => 4,
        (_, false, _) => 1,
    };

action ToggleKey() {
    requires !has_key && score == 0;
    modifies has_key;
    has_key = true;
}

action SwitchDark() {
    requires side == Light && !has_key && score == 0;
    modifies side, rank;
    side = Dark;
    rank = 1;
}

action Score() {
    modifies score;
    match (side, has_key, rank) exhaustive_reachable {
        (Light, false, 0) => { score = bonus(side, has_key, rank); },
        (Light, true, 0) => { score = bonus(side, has_key, rank); },
        (Dark, false, 1) => { score = bonus(side, has_key, rank); },
        (Dark, true, 1) => { score = bonus(side, has_key, rank); },
    }
}

invariant ScoreMatchesBonus: score == 0 || score == bonus(side, has_key, rank);
reachable MaxBonus: score == 8;
"#;
    let prog = compile_program(&parse_program(src).unwrap()).unwrap();
    let exp = check_program(&prog, CheckConfig { max_states: 10_000 });
    assert!(exp.overall_pass, "{:#?}\n{:#?}", exp.runtime_errors, exp.properties);
    assert!(exp.unreachable_match_arms.is_empty());

    let sym = check_program_symbolic(&prog, SymbolicConfig::default()).unwrap();
    assert!(sym.overall_pass);
    assert!(sym.unreachable_match_arms.is_empty());
    assert_eq!(sym.reachable_states_exact, Some(exp.states_explored as u128));
}

#[test]
fn reaction_matrix_explicit_and_symbolic_agree_bit_for_bit() {
    let src = five_axis_world_source("", false);
    let ast = parse_program(&src).expect("parse");
    let prog = compile_program(&ast).expect("compile");

    let vars: Vec<String> = vec![
        "faction".into(),
        "boss_alive".into(),
        "betrayed_guide".into(),
        "relic".into(),
        "alarm_lvl".into(),
    ];

    // 1. Scoped to CouncilSummons entry point (exactly 7 reachable 5-tuples out of 108!)
    let exp_node = compute_reaction_matrix_explicit(
        &prog,
        &vars,
        Some("CouncilSummons"),
        None,
        None,
        CheckConfig { max_states: 50_000 },
    )
    .expect("explicit node matrix");
    let sym_node = compute_reaction_matrix_symbolic(
        &prog,
        &vars,
        Some("CouncilSummons"),
        None,
        None,
        SymbolicConfig::default(),
    )
    .expect("symbolic node matrix");

    assert_eq!(exp_node.cartesian_total, Some(108));
    assert_eq!(sym_node.cartesian_total, Some(108));
    assert_eq!(exp_node.reachable_count, 7);
    assert_eq!(sym_node.reachable_count, 7);

    let exp_tuples: Vec<&Vec<String>> = exp_node.entries.iter().map(|e| &e.tuple).collect();
    let sym_tuples: Vec<&Vec<String>> = sym_node.entries.iter().map(|e| &e.tuple).collect();
    assert_eq!(exp_tuples, sym_tuples, "explicit and ROBBD node matrices must match exactly");
    for e in exp_node.entries.iter().chain(sym_node.entries.iter()) {
        assert!(e.trace_replayed, "witness for {:?} failed kernel replay", e.tuple);
        assert!(e.trace.len() >= 2, "CouncilSummons cannot be reached in 0 steps");
    }

    // 2. Full world projection (includes Neutral start state -> 8 reachable 5-tuples out of 108)
    let exp_all = compute_reaction_matrix_explicit(
        &prog,
        &vars,
        None,
        None,
        None,
        CheckConfig { max_states: 50_000 },
    )
    .expect("explicit full matrix");
    let sym_all = compute_reaction_matrix_symbolic(
        &prog,
        &vars,
        None,
        None,
        None,
        SymbolicConfig::default(),
    )
    .expect("symbolic full matrix");

    assert_eq!(exp_all.reachable_count, 8);
    let exp_all_t: Vec<&Vec<String>> = exp_all.entries.iter().map(|e| &e.tuple).collect();
    let sym_all_t: Vec<&Vec<String>> = sym_all.entries.iter().map(|e| &e.tuple).collect();
    assert_eq!(exp_all_t, sym_all_t);
    for e in exp_all.entries.iter().chain(sym_all.entries.iter()) {
        assert!(e.trace_replayed);
    }
}
