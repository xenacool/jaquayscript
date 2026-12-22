use jaquay_checker::{
    CheckConfig, SymbolicConfig, Verdict, check_program, check_program_symbolic,
};
use jaquay_ir::{EffectArg, TransitionLabel, compile_program, step_all_enabled};
use jaquay_lang::{ParseError, parse_program, parse_program_file};
use std::fs;
use std::path::PathBuf;
use std::sync::atomic::{AtomicU64, Ordering};

static TEMP_DIR_SEQ: AtomicU64 = AtomicU64::new(0);

fn make_temp_dir(tag: &str) -> PathBuf {
    let seq = TEMP_DIR_SEQ.fetch_add(1, Ordering::Relaxed);
    let dir = std::env::temp_dir().join(format!(
        "jaquay_inc_amb_{tag}_{}_{}",
        std::process::id(),
        seq
    ));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).unwrap();
    dir
}

#[test]
fn multi_file_includes_nested_and_diamond_dedup() {
    let dir = make_temp_dir("diamond");
    let sub = dir.join("sub");
    fs::create_dir_all(&sub).unwrap();

    fs::write(
        sub.join("shared.jaq"),
        r#"
enum Mood { Calm, Tense }
state {
    location: region = Plaza;
    mood: Mood = Calm;
}
"#,
    )
    .unwrap();

    fs::write(
        sub.join("actions.jaq"),
        r#"
include "shared.jaq";
action Provoke() {
    requires location == Plaza && mood == Calm;
    modifies mood;
    mood = Tense;
}
"#,
    )
    .unwrap();

    fs::write(
        sub.join("npcs.jaq"),
        r#"
include "shared.jaq";

ambient title: GuardBarks
location: Plaza
---
<<match (mood) exhaustive_reachable>>
    <<case (Calm)>>
        Guard: "Quiet shift today."
        <<emit Bark("calm")>>
    <<case (Tense)>>
        Guard: "Keep your hands where I can see them."
        <<emit Bark("tense")>>
<<endmatch>>
===
"#,
    )
    .unwrap();

    let root_path = dir.join("world.jaq");
    fs::write(
        &root_path,
        r#"
region Plaza;
include "sub/actions.jaq";
include "sub/npcs.jaq";

reachable CanTense: mood == Tense;
"#,
    )
    .unwrap();

    let ast = parse_program_file(&root_path).expect("diamond includes should parse cleanly");
    let prog = compile_program(&ast).expect("compiled program should succeed");
    let rep = check_program(&prog, CheckConfig { max_states: 1000 });
    assert!(rep.overall_pass, "expected pass, got: {rep:#?}");
    assert!(rep.unreachable_nodes.is_empty());
    assert!(rep.unreachable_match_arms.is_empty());

    let sym = check_program_symbolic(&prog, SymbolicConfig::default()).unwrap();
    assert!(sym.overall_pass);
    assert!(sym.unreachable_match_arms.is_empty());

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn include_error_diagnostics_cycle_missing_syntax_and_absolute_path() {
    let dir = make_temp_dir("errors");

    // 1. Cycle detection: a.jaq -> b.jaq -> a.jaq
    fs::write(dir.join("a.jaq"), "region A;\ninclude \"b.jaq\";\n").unwrap();
    fs::write(dir.join("b.jaq"), "include \"a.jaq\";\n").unwrap();
    let err = parse_program_file(&dir.join("a.jaq")).unwrap_err();
    let msg = err.to_string();
    assert!(
        msg.to_lowercase().contains("circular"),
        "expected circular include error, got: {msg}"
    );

    // 2. Missing included file reports file:line
    fs::write(
        dir.join("missing.jaq"),
        "region M;\ninclude \"does_not_exist.jaq\";\n",
    )
    .unwrap();
    let err = parse_program_file(&dir.join("missing.jaq")).unwrap_err();
    assert!(
        matches!(err, ParseError::FileSyntax { line: 2, .. }),
        "expected FileSyntax at line 2, got: {err:?}"
    );

    // 3. Syntax error inside included file reports included filename and line
    fs::write(dir.join("bad_sub.jaq"), "\n\nstate { broken\n").unwrap();
    fs::write(dir.join("caller.jaq"), "region C;\ninclude \"bad_sub.jaq\";\n").unwrap();
    let err = parse_program_file(&dir.join("caller.jaq")).unwrap_err();
    match err {
        ParseError::FileSyntax { file, line, .. } => {
            assert!(
                file.ends_with("bad_sub.jaq"),
                "expected bad_sub.jaq, got: {file}"
            );
            assert!(line >= 3, "expected line >= 3, got: {line}");
        }
        other => panic!("expected FileSyntax, got: {other:?}"),
    }

    // 4. Absolute path rejection
    fs::write(
        dir.join("abs.jaq"),
        "region Abs;\ninclude \"/etc/hosts\";\n",
    )
    .unwrap();
    let err = parse_program_file(&dir.join("abs.jaq")).unwrap_err();
    assert!(
        err.to_string().to_lowercase().contains("relative"),
        "expected relative path error, got: {err}"
    );

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn ambient_nodes_reject_all_state_mutations_and_tracking_at_compile_time() {
    let base = r#"
region Square;
state {
    location: region = Square;
    gold: int[0..10] = 2;
    flag: bool = false;
}
action Bump() {
    requires location == Square && gold < 10;
    modifies gold;
    gold = gold + 1;
}
title: StoryNode
location: Square
modifies: flag
---
<<set flag = true>>
Story: "Hello."
===
"#;

    let bad_snippets = [
        (
            "modifies header",
            r#"
ambient title: BadMod
location: Square
modifies: flag
---
NPC: "Hi."
===
"#,
        ),
        (
            "ambient: true with <<set>>",
            r#"
title: BadSet
ambient: true
location: Square
---
<<set flag = true>>
NPC: "Hi."
===
"#,
        ),
        (
            "<<do>> action",
            r#"
ambient title: BadDo
location: Square
---
<<do Bump>>
===
"#,
        ),
        (
            "<<once>> choice",
            r#"
ambient title: BadOnce
location: Square
---
-> Ask once <<once>>
    NPC: "Only once."
===
"#,
        ),
        (
            "<<red_check>>",
            r#"
ambient title: BadRed
location: Square
---
-> Try <<red_check Persuade>>
    <<pass>>
        NPC: "Passed."
    <<fail>>
        NPC: "Failed."
    <<endcheck>>
===
"#,
        ),
        (
            "<<white_check>>",
            r#"
ambient title: BadWhite
location: Square
---
-> Inspect <<white_check Inspect on gold>>
    <<pass>>
        NPC: "Found it."
    <<fail>>
        NPC: "Nothing yet."
    <<endcheck>>
===
"#,
        ),
        (
            "<<jump>> to non-ambient",
            r#"
ambient title: BadJump
location: Square
---
<<jump StoryNode>>
===
"#,
        ),
        (
            "<<detour>> to non-ambient",
            r#"
ambient title: BadDetour
location: Square
---
<<detour StoryNode>>
===
"#,
        ),
        (
            "visited(Ambient)",
            r#"
ambient title: ObsAmb
location: Square
---
NPC: "Pure chatter."
===
reachable SawAmb: visited(ObsAmb);
"#,
        ),
        (
            "visit_count(Ambient)",
            r#"
ambient title: ObsCnt
location: Square
---
NPC: "Pure chatter."
===
invariant NeverMany: visit_count(ObsCnt) < 5;
"#,
        ),
        (
            "at_node(Ambient)",
            r#"
ambient title: ObsAt
location: Square
---
NPC: "Pure chatter."
===
reachable InAmb: at_node(ObsAt);
"#,
        ),
    ];

    for (label, snippet) in bad_snippets {
        let src = format!("{base}\n{snippet}");
        let ast = parse_program(&src).unwrap_or_else(|e| panic!("[{label}] failed to parse: {e}"));
        let err = compile_program(&ast)
            .expect_err(&format!("[{label}] MUST be rejected at compile time"));
        assert!(
            err.to_string().to_lowercase().contains("ambient"),
            "[{label}] error should mention ambient: {err}"
        );
    }
}

#[test]
fn ambient_nodes_add_zero_states_and_zero_bdd_bits_while_auditing_match_arms_and_live_play() {
    let base_src = r#"
region Square, Docks;
enum Faction { Guild, Crown }
state {
    location: region = Square;
    faction: Faction = Guild;
    renown: int[0..3] = 0;
    talked: bool = false;
}
navmap {
    edge Square <-> Docks;
}
action GainRenown() {
    requires location == Docks && renown < 2;
    modifies renown;
    renown = renown + 1;
}
title: Envoy
location: Square
requires: !talked
modifies: faction, talked
---
Envoy: "Who do you back?"
-> Back the Guild
    <<set faction = Guild>>
    <<set talked = true>>
-> Back the Crown
    <<set faction = Crown>>
    <<set talked = true>>
===
invariant BoundedRenown: renown <= 2;
reachable MaxRenown: renown == 2;
"#;

    let ambient_addon = r#"
ambient title: Crier
location: Square
---
<<match (faction, renown) exhaustive_reachable>>
    <<case (Guild, 0)>>
        Crier: "Guild newcomers at the square!"
        <<emit CrierTone("guild_low", renown)>>
    <<case (Guild, 1)>>
        Crier: "Guild rising!"
    <<case (Guild, 2)>>
        Crier: "Guild champion!"
    <<case (Crown, 0)>>
        Crier: "Crown loyalist!"
    <<case (Crown, 1)>>
        Crier: "Crown rising!"
    <<case (Crown, 2)>>
        Crier: "Crown champion!"
    <<case (Crown, 3)>>
        Crier: "Impossible dead arm!"
<<endmatch>>
-> Ask for lore
    <<detour LoreHelper>>
    <<jump Crier>>
-> Check rumor <<check Rumor>>
    <<pass>>
        Crier: "You heard correctly."
    <<fail>>
        Crier: "Just tavern smoke."
    <<endcheck>>
-> Leave
    Crier: "Safe travels."
===

title: LoreHelper
ambient: true
---
Crier: "The docks are east of the square."
<<emit LoreShown(renown)>>
===

ambient title: Dockhand
location: Docks
requires: renown >= 1
---
Dockhand: "Good to see a known face, renown {renown}."
===
"#;

    let base_prog = compile_program(&parse_program(base_src).unwrap()).unwrap();
    let full_src = format!("{base_src}\n{ambient_addon}");
    let full_prog = compile_program(&parse_program(&full_src).unwrap()).unwrap();

    // Explicit BFS: exact same state & transition counts!
    let base_exp = check_program(&base_prog, CheckConfig { max_states: 10_000 });
    let full_exp = check_program(&full_prog, CheckConfig { max_states: 10_000 });
    assert!(base_exp.overall_pass);
    assert!(full_exp.overall_pass, "full explicit failed: {full_exp:#?}");
    assert_eq!(
        full_exp.states_explored, base_exp.states_explored,
        "ambient nodes must add 0 explicit states"
    );
    assert_eq!(
        full_exp.transitions_explored, base_exp.transitions_explored,
        "ambient nodes must add 0 explicit transitions"
    );
    assert!(
        full_exp.unreachable_nodes.is_empty(),
        "all ambient nodes should be audited: {:?}",
        full_exp.unreachable_nodes
    );
    assert!(
        full_exp.unreachable_choices.is_empty(),
        "all ambient choices/passive checks should be audited: {:?}",
        full_exp.unreachable_choices
    );
    assert_eq!(
        full_exp.unreachable_match_arms.len(),
        1,
        "exact 1 dead match arm expected: {:?}",
        full_exp.unreachable_match_arms
    );
    assert!(full_exp.unreachable_match_arms[0].contains("(Crown, 3)"));

    // Symbolic ROBBD: exact same state_bits & reachable_states_exact AND exact same dead arm!
    let base_sym = check_program_symbolic(&base_prog, SymbolicConfig::default()).unwrap();
    let full_sym = check_program_symbolic(&full_prog, SymbolicConfig::default()).unwrap();
    assert!(base_sym.overall_pass);
    assert!(full_sym.overall_pass, "full symbolic failed: {full_sym:#?}");
    assert_eq!(
        full_sym.state_bits, base_sym.state_bits,
        "ambient nodes must allocate 0 BDD state bits"
    );
    assert_eq!(
        full_sym.reachable_states_exact, base_sym.reachable_states_exact,
        "ambient nodes must add 0 symbolic reachable states"
    );
    assert_eq!(
        full_sym.unreachable_match_arms, full_exp.unreachable_match_arms,
        "symbolic and explicit dead ambient match arms must match exactly"
    );

    // Live playback via step_all_enabled works and leaves WorldState unchanged on exit!
    let init = full_prog.initial_state();
    let crier_id = full_prog
        .nodes
        .iter()
        .find(|n| n.title == "Crier")
        .unwrap()
        .id;
    let enter = step_all_enabled(&full_prog, &init)
        .into_iter()
        .find(|s| {
            matches!(
                s.label,
                TransitionLabel::EnterDialogue { node_id, .. } if node_id == crier_id
            )
        })
        .expect("live runtime must allow entering ambient node Crier");
    assert_eq!(enter.emitted_effects.len(), 1);
    assert_eq!(enter.emitted_effects[0].name, "CrierTone");
    assert_eq!(
        enter.emitted_effects[0].args,
        vec![EffectArg::Str("guild_low".into()), EffectArg::Int(0)]
    );
    // Choose "Ask for lore" (detours to LoreHelper and loops back to Crier)
    let lore_step = step_all_enabled(&full_prog, &enter.next_state)
        .into_iter()
        .find(|s| {
            matches!(
                s.label,
                TransitionLabel::ChooseDialogue { choice_idx: 0, .. }
            )
        })
        .expect("choice 0 should be enabled");
    assert!(lore_step.emitted_effects.iter().any(|e| e.name == "LoreShown"));
    // Choose "Leave" (choice_idx 2) -> exits ambient dialogue cleanly back to init WorldState!
    let exit_step = step_all_enabled(&full_prog, &lore_step.next_state)
        .into_iter()
        .find(|s| {
            matches!(
                s.label,
                TransitionLabel::ChooseDialogue { choice_idx: 2, .. }
            )
        })
        .expect("choice 2 (Leave) should be enabled");
    assert_eq!(
        exit_step.next_state, init,
        "exiting ambient dialogue must restore exact original WorldState"
    );
}

#[test]
fn ambient_runtime_violation_caught_in_both_explicit_and_symbolic_with_replayed_trace() {
    let src = r#"
region Hall;
state {
    location: region = Hall;
    rank: int[0..2] = 0;
}
action Promote() {
    requires location == Hall && rank < 2;
    modifies rank;
    rank = rank + 1;
}
ambient title: Herald
location: Hall
---
-> Inspect banner
    <<match (rank) exhaustive_reachable>>
        <<case (0)>>
            Herald: "Novice."
        <<case (1)>>
            Herald: "Journeyman."
    <<endmatch>>
-> Dismiss
    Herald: "Farewell."
===
"#;

    let prog = compile_program(&parse_program(src).unwrap()).unwrap();

    let exp = check_program(&prog, CheckConfig { max_states: 1000 });
    assert!(!exp.overall_pass);
    assert_eq!(exp.runtime_errors.len(), 1);
    assert_eq!(exp.runtime_errors[0].verdict, Verdict::Fail);
    assert!(
        exp.runtime_errors[0].detail.contains("UncoveredMatch"),
        "expected UncoveredMatch, got: {}",
        exp.runtime_errors[0].detail
    );
    assert!(
        exp.runtime_errors[0].trace_replayed,
        "explicit ambient counterexample trace must replay cleanly"
    );

    let sym = check_program_symbolic(&prog, SymbolicConfig::default()).unwrap();
    assert!(!sym.overall_pass);
    assert_eq!(sym.runtime_errors.len(), 1);
    assert_eq!(sym.runtime_errors[0].verdict, Verdict::Fail);
    assert!(
        sym.runtime_errors[0].detail.contains("UncoveredMatch"),
        "expected UncoveredMatch in symbolic, got: {}",
        sym.runtime_errors[0].detail
    );
    assert!(
        sym.runtime_errors[0].trace_replayed,
        "symbolic ambient counterexample trace must replay cleanly"
    );
}
