//! Severe verification suite for Issue #1: first-class compositional slicing and sound variable
//! abstraction (`slice` / `abstract`).
//!
//! Tests:
//! 1. Differential soundness oracle across adversarial models (0 false-positive safety proofs,
//!    0 missed real safety bugs).
//! 2. Deadlock-totality trap (`AF` over deadlocking concrete state must be `UnsupportedInSlice`).
//! 3. Non-stutter `transition_invariant` trap (abstracted-only action must remain a stutter edge).
//! 4. Atomic Yarn `<<if abstract>>` branching (must not split single transitions).
//! 5. Direct RHS dataflow leak (`concrete = f(abstract)`) fails closed with `SliceError::DataflowLeak`.
//! 6. Concrete replay confirmation: real counterexamples get `confirmed_concrete == Some(true)`,
//!    spurious abstract counterexamples get `confirmed_concrete == Some(false)`, and spurious
//!    `reachable` witnesses are never promoted to `Pass`.
//! 7. >2M-state open-world RPG spec that truncates explicit BFS at `max_states = 5_000` yet proves
//!    > multiple declared slices exhaustively from one canonical `.jaq` file via `check_all_slices`.

use jaquay_checker::{
    CheckConfig, CheckOptions, SliceError, Verdict, check_all_slices, check_program,
    check_program_slice,
};
use jaquay_ir::compile_program;
use jaquay_lang::parse_program;

fn compile(src: &str) -> jaquay_ir::CompiledProgram {
    let ast = parse_program(src).expect("parse ok");
    compile_program(&ast).expect("compile ok")
}

#[test]
fn deadlock_totality_trap_and_non_stutter_transition_invariant_are_sound() {
    let src = r#"
        region Hub;
        state {
            loc: region = Hub;
            x: int[0..3] = 0;
            a: bool = false;
        }
        action Win() {
            requires a;
            modifies x;
            x = 1;
        }
        action FlipA() {
            modifies a;
            a = !a;
        }
        // In concrete model, FlipA leaves x' == x -> AlwaysInc FAILS concretely.
        // If slice dropped FlipA instead of keeping stutter, AlwaysInc would falsely PASS!
        transition_invariant AlwaysInc: x' > x;
        invariant XBounded: x <= 1;
        // Deadlock trap: remove FlipA? Even with FlipA, test a second spec without FlipA below.
        ctl EventuallyOne: AF (x == 1);
        no_softlock CanWin: AG EF (x == 1);
        deadlock_free NoDeadlock;
        slice AbstractA {
            abstract a;
        }
    "#;
    let prog = compile(src);
    let concrete = check_program(&prog, CheckConfig::default());
    let sliced = check_program_slice(&prog, "AbstractA", CheckOptions::default()).unwrap();

    // Non-stutter transition invariant MUST fail on both concrete and slice, confirmed concrete!
    let c_inc = concrete
        .properties
        .iter()
        .find(|p| p.name == "AlwaysInc")
        .unwrap();
    let s_inc = sliced
        .properties
        .iter()
        .find(|p| p.report.name == "AlwaysInc")
        .unwrap();
    assert_eq!(c_inc.verdict, Verdict::Fail);
    assert_eq!(s_inc.report.verdict, Verdict::Fail);
    assert_eq!(s_inc.confirmed_concrete, Some(true));

    // Universal invariant over retained x passes on both!
    let s_bnd = sliced
        .properties
        .iter()
        .find(|p| p.report.name == "XBounded")
        .unwrap();
    assert_eq!(s_bnd.report.verdict, Verdict::Pass);
    assert!(s_bnd.preserved_by_slice);

    // AF, no_softlock (AG EF), and deadlock_free MUST be UnsupportedInSlice (never false Pass!).
    for name in ["EventuallyOne", "CanWin", "NoDeadlock"] {
        let sp = sliced
            .properties
            .iter()
            .find(|p| p.report.name == name)
            .unwrap();
        assert_eq!(
            sp.report.verdict,
            Verdict::UnsupportedInSlice,
            "property '{name}' must not be claimed preserved by over-approximate slice"
        );
        assert!(!sp.preserved_by_slice);
    }

    // Pure deadlock-totality trap: `a` is NEVER set to true, so concrete state deadlocks at x=0
    // and `AF (x == 1)` is FALSE concretely, while relaxing `requires a` would make `AF (x == 1)`
    // appear TRUE in M_abs! Our Safety-ACTL gate MUST mark it UnsupportedInSlice!
    let deadlock_trap = r#"
        region Hub;
        state {
            loc: region = Hub;
            x: int[0..1] = 0;
            a: bool = false;
        }
        action UnlockWin() {
            requires a && x == 0;
            modifies x;
            x = 1;
        }
        ctl TrapAF: AF (x == 1);
        reachable CanReachWin: x == 1;
        slice AbstractA {
            abstract a;
        }
    "#;
    let dp = compile(deadlock_trap);
    let dc = check_program(&dp, CheckConfig::default());
    let ds = check_program_slice(&dp, "AbstractA", CheckOptions::default()).unwrap();

    assert_eq!(dc.properties[0].verdict, Verdict::Fail); // AF fails concretely (deadlock at x=0)
    assert_eq!(ds.properties[0].report.verdict, Verdict::UnsupportedInSlice);
    // And CanReachWin is concretely unreachable, so spurious abstract witness MUST NOT become Pass!
    assert_eq!(dc.properties[1].verdict, Verdict::Fail);
    assert_eq!(ds.properties[1].report.verdict, Verdict::UnsupportedInSlice);
    assert_eq!(ds.properties[1].confirmed_concrete, Some(false));
}

#[test]
fn atomic_yarn_if_over_abstract_var_preserves_transition_invariant_soundness() {
    // Concrete dialogue executes `x += 1; <<if bonus>> <<set x += 1>> <<endif>>` in ONE atomic step.
    // When `bonus` is true, x jumps by +2, violating `StepAtMostOne: x' <= x + 1`.
    // If slicing turned `<<if bonus>>` into a pause Choice, the transition would split into two
    // +1 transitions and FALSELY PASS `StepAtMostOne`! Atomic `NondetBranch` must catch it!
    let src = r#"
        region Hub;
        state {
            loc: region = Hub;
            x: int[0..4] = 0;
            bonus: bool = true;
        }
        transition_invariant StepAtMostOne: x' <= x + 1;
        invariant XInBounds: x <= 4;
        slice AbstractBonus {
            abstract bonus;
        }

        title: TalkNPC
        location: Hub
        requires: x <= 2
        modifies: x
        ---
        NPC: Let me adjust your score.
        <<set x += 1>>
        <<if bonus>>
            <<set x += 1>>
        <<endif>>
        ===
    "#;
    let prog = compile(src);
    let concrete = check_program(&prog, CheckConfig::default());
    let sliced = check_program_slice(&prog, "AbstractBonus", CheckOptions::default()).unwrap();

    assert_eq!(concrete.properties[0].verdict, Verdict::Fail);
    assert_eq!(sliced.properties[0].report.verdict, Verdict::Fail);
    assert_eq!(sliced.properties[0].confirmed_concrete, Some(true));
    assert_eq!(sliced.properties[1].report.verdict, Verdict::Pass);
}

#[test]
fn dataflow_leak_fails_closed() {
    let src = r#"
        region Hub;
        state {
            loc: region = Hub;
            score: int[0..10] = 0;
            secret_bonus: int[0..5] = 2;
        }
        action CopyBonus() {
            modifies score;
            score = secret_bonus;
        }
        invariant ScoreOk: score <= 10;
        slice BadSlice {
            abstract secret_bonus;
        }
    "#;
    let prog = compile(src);
    let err = check_program_slice(&prog, "BadSlice", CheckOptions::default())
        .expect_err("direct RHS dataflow from abstracted var into concrete var must fail closed");
    match err {
        SliceError::DataflowLeak {
            slice,
            concrete_var,
            abstracted_vars,
            ..
        } => {
            assert_eq!(slice, "BadSlice");
            assert_eq!(concrete_var, "score");
            assert_eq!(abstracted_vars, vec!["secret_bonus".to_string()]);
        }
        other => panic!("expected DataflowLeak, got {other:?}"),
    }
}

#[test]
fn spurious_vs_confirmed_counterexamples_and_witnesses() {
    let src = r#"
        region Hub;
        state {
            loc: region = Hub;
            gate_open: bool = false;
            danger: bool = false;
            real_bug: bool = false;
            a: bool = false;
        }
        // In concrete spec, `a` is ALWAYS false, so SpuriousDanger can NEVER fire concretely,
        // while RealBugAction ALWAYS can fire concretely!
        action SpuriousDanger() {
            requires a;
            modifies danger;
            danger = true;
        }
        action OpenGate() {
            requires !gate_open;
            modifies gate_open;
            gate_open = true;
        }
        action TriggerRealBug() {
            requires gate_open;
            modifies real_bug;
            real_bug = true;
        }
        invariant NeverDanger: !danger;
        invariant NeverRealBug: !real_bug;
        reachable GateCanOpen: gate_open;
        reachable DangerReachable: danger;
        slice AbstractA {
            abstract a;
        }
    "#;
    let prog = compile(src);
    let concrete = check_program(&prog, CheckConfig::default());
    let sliced = check_program_slice(&prog, "AbstractA", CheckOptions::default()).unwrap();

    // NeverDanger holds concretely, fails SPURIOUSLY in slice -> confirmed_concrete == Some(false)
    assert_eq!(concrete.properties[0].verdict, Verdict::Pass);
    assert_eq!(sliced.properties[0].report.verdict, Verdict::Fail);
    assert_eq!(sliced.properties[0].confirmed_concrete, Some(false));
    assert!(sliced.properties[0].report.detail.contains("potentially spurious"));

    // NeverRealBug fails concretely AND in slice -> confirmed_concrete == Some(true)
    assert_eq!(concrete.properties[1].verdict, Verdict::Fail);
    assert_eq!(sliced.properties[1].report.verdict, Verdict::Fail);
    assert_eq!(sliced.properties[1].confirmed_concrete, Some(true));
    assert!(sliced.properties[1].report.detail.contains("CONFIRMED"));

    // GateCanOpen is genuinely reachable -> concrete replay confirms witness -> Pass!
    assert_eq!(sliced.properties[2].report.verdict, Verdict::Pass);
    assert_eq!(sliced.properties[2].confirmed_concrete, Some(true));
    assert!(sliced.properties[2].report.trace_replayed);

    // DangerReachable is spurious-only -> NOT promoted to Pass!
    assert_eq!(
        sliced.properties[3].report.verdict,
        Verdict::UnsupportedInSlice
    );
    assert_eq!(sliced.properties[3].confirmed_concrete, Some(false));
}

#[test]
fn differential_soundness_oracle_across_32_random_programs() {
    // Deterministic SplitMix64 generator building 32 diverse concrete models with 4 vars (2
    // retained, 2 abstracted), nav edges, actions, `if` branches, and 6 properties covering
    // invariants, transition invariants, Safety-ACTL (`AG`, `AX`, `!EF`), and liveness (`AF`).
    // Hard-Core soundness invariant:
    //   1. Whenever slice says `Pass` on ANY property, concrete MUST say `Pass` (0 false positives!).
    //   2. Whenever concrete says `Fail` on a slice-preserved safety property, slice MUST say `Fail`!
    let mut seed: u64 = 0x511C_E001_CAFE_BABEu64;
    let mut next_u64 = || -> u64 {
        seed = seed.wrapping_add(0x9E37_79B9_7F4A_7C15);
        let mut z = seed;
        z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
        z ^ (z >> 31)
    };

    let mut total_preserved_passes = 0usize;
    let mut total_concrete_fails_caught = 0usize;

    for case in 0..32 {
        let req1 = match next_u64() % 4 {
            0 => "a1",
            1 => "!a1 && c1 < 3",
            2 => "c1 < 2",
            _ => "a2 < 2",
        };
        let req2 = match next_u64() % 3 {
            0 => "a2 > 0 && c1 >= 1",
            1 => "c2 == false",
            _ => "a1 || c1 == 2",
        };
        let cond_if = if next_u64() % 2 == 0 { "a1" } else { "a2 == 1" };
        let inc_amt = if next_u64() % 2 == 0 { 1 } else { 2 };
        let bad_branch = if next_u64() % 3 == 0 {
            "c1 = 3;"
        } else {
            "c2 = true;"
        };
        let inv_bound = 2 + (next_u64() % 2); // 2 or 3

        let src = format!(
            r#"
            region R0;
            region R1;
            state {{
                loc: region = R0;
                c1: int[0..3] = 0;
                c2: bool = false;
                a1: bool = false;
                a2: int[0..2] = 0;
            }}
            navmap {{
                edge R0 <-> R1 when a1 || c1 >= 1;
            }}
            action ToggleA() {{
                modifies a1, a2;
                a1 = !a1;
                if a2 < 2 {{ a2 += 1; }}
            }}
            action StepC() {{
                requires {req1};
                modifies c1, c2;
                if {cond_if} {{
                    if c1 + {inc_amt} <= 3 {{ c1 += {inc_amt}; }}
                }} else {{
                    {bad_branch}
                }}
            }}
            action FinishC() {{
                requires {req2};
                modifies c2;
                c2 = true;
            }}
            invariant C1Bound: c1 <= {inv_bound};
            invariant C2ImpliesC1: !c2 || c1 >= 0;
            transition_invariant C1Monotone: c1' >= c1;
            ctl SafeAG: AG (c1 <= {inv_bound});
            ctl NegEF: !EF (c1 > {inv_bound});
            ctl LivenessAF: AF c2;
            reachable ReachC2: c2;
            slice S {{
                abstract a1, a2;
            }}
        "#
        );

        let prog = compile(&src);
        let conc = check_program(&prog, CheckConfig { max_states: 10_000 });
        assert!(!conc.truncated, "case {case} concrete should not truncate");
        let sliced =
            check_program_slice(&prog, "S", CheckOptions::default()).expect("valid slice");
        assert!(!sliced.truncated, "case {case} slice should not truncate");

        for (cp, sp) in conc.properties.iter().zip(sliced.properties.iter()) {
            assert_eq!(cp.name, sp.report.name);
            // SOUNDNESS LAW 1: Zero false-positive passes!
            if sp.report.verdict == Verdict::Pass {
                assert_eq!(
                    cp.verdict, Verdict::Pass,
                    "SOUNDNESS VIOLATION in case {case} on '{}': slice said PASS but concrete said {:?}",
                    cp.name, cp.verdict
                );
                total_preserved_passes += 1;
            }
            // SOUNDNESS LAW 2: Zero missed bugs on preserved safety properties!
            if sp.preserved_by_slice && cp.verdict == Verdict::Fail && cp.kind != "reachable" {
                assert_eq!(
                    sp.report.verdict, Verdict::Fail,
                    "SOUNDNESS VIOLATION in case {case} on '{}': concrete FAILED but preserved slice said {:?}",
                    cp.name, sp.report.verdict
                );
                total_concrete_fails_caught += 1;
            }
            // Liveness AF must ALWAYS be UnsupportedInSlice
            if cp.name == "LivenessAF" {
                assert_eq!(sp.report.verdict, Verdict::UnsupportedInSlice);
            }
        }
    }

    assert!(
        total_preserved_passes >= 50,
        "oracle should exercise substantial passing safety properties, got {total_preserved_passes}"
    );
    assert!(
        total_concrete_fails_caught >= 5,
        "oracle should exercise substantial failing safety bugs, got {total_concrete_fails_caught}"
    );
}

#[test]
fn open_world_million_state_spec_truncates_explicit_but_proves_slices_exhaustively() {
    // 8 regions * 2^6 tools (64) * 2^6 levers (64) * 2^6 thoughts (64) * 4 story stages
    // = 8,388,608 concrete states! Explicit BFS at max_states = 5_000 truncates (BoundedUnknown),
    // while two slices declared in the SAME canonical `.jaq` file verify exhaustively in < 50ms!
    let src = r#"
        enum Tool { Torch, Crowbar, Rope, Lockpick, Compass, Lantern }
        enum Lever { L1, L2, L3, L4, L5, L6 }
        enum Thought { Stoic, Cynic, Mystic, Tactician, Sleuth, Bard }
        region Plaza;
        region Harbor;
        region Docks;
        region Alley;
        region Archive;
        region Chapel;
        region Spire;
        region Vault;

        state {
            loc: region = Plaza;
            story_stage: int[0..3] = 0;
            vault_sealed: bool = true;
            tools: set<Tool> = {};
            levers: set<Lever> = {};
            thoughts: set<Thought> = {};
        }

        navmap {
            edge Plaza <-> Harbor;
            edge Harbor <-> Docks;
            edge Plaza <-> Alley;
            edge Alley <-> Archive;
            edge Plaza <-> Chapel;
            edge Chapel <-> Spire;
            edge Spire <-> Vault when !vault_sealed;
        }

        action FindTool(t: Tool) {
            requires !(t in tools);
            modifies tools;
            tools = tools union {t};
        }

        action PullLever(l: Lever) {
            requires !(l in levers);
            modifies levers;
            levers = levers union {l};
        }

        action Internalize(th: Thought) {
            requires !(th in thoughts);
            modifies thoughts;
            thoughts = thoughts union {th};
        }

        action AdvanceStory() {
            requires story_stage < 2;
            modifies story_stage;
            story_stage += 1;
        }

        action UnsealVault() {
            requires story_stage == 2 && at(Spire) && vault_sealed && (Crowbar in tools || L1 in levers);
            modifies vault_sealed;
            vault_sealed = false;
        }

        action CompleteQuest() {
            requires at(Vault) && !vault_sealed && story_stage == 2;
            modifies story_stage;
            story_stage = 3;
        }

        invariant VaultRequiresAct2: !vault_sealed => story_stage >= 2;
        invariant CompletionRequiresVaultOpen: story_stage == 3 => !vault_sealed;
        transition_invariant StoryNeverRegresses: story_stage' >= story_stage;
        invariant ToolCountBounded: card(tools) <= 6;

        slice CoreNarrative {
            abstract tools, levers, thoughts;
        }

        slice ToolsOnly {
            abstract loc, story_stage, vault_sealed, levers, thoughts;
        }
    "#;

    let prog = compile(src);

    // 1. Concrete explicit BFS hits the 5,000-state cap and fails closed (BoundedUnknown).
    let concrete = check_program(&prog, CheckConfig { max_states: 5_000 });
    assert!(
        concrete.truncated,
        "unpruned 8M-state spec should truncate at max_states=5000"
    );
    assert!(!concrete.overall_pass);

    // 2. Both declared slices verify exhaustively from the single canonical `.jaq` file!
    let reports = check_all_slices(
        &prog,
        CheckOptions {
            max_states: 5_000,
            use_symmetry: true,
            use_por: false,
        },
    )
    .expect("slices valid");
    assert_eq!(reports.len(), 2);

    let core = &reports[0];
    assert_eq!(core.slice_name, "CoreNarrative");
    assert!(!core.truncated);
    assert!(core.overall_pass, "CoreNarrative slice failed: {core:#?}");
    assert!(
        core.states_explored < 100,
        "expected tiny projected state space (<100), got {}",
        core.states_explored
    );
    assert_eq!(core.abstracted_vars, vec!["tools", "levers", "thoughts"]);
    // Core safety invariants pass; ToolCountBounded (references abstracted `tools`) is UnsupportedInSlice
    assert_eq!(core.properties[0].report.verdict, Verdict::Pass);
    assert_eq!(core.properties[1].report.verdict, Verdict::Pass);
    assert_eq!(core.properties[2].report.verdict, Verdict::Pass);
    assert_eq!(
        core.properties[3].report.verdict,
        Verdict::UnsupportedInSlice
    );

    let tools = &reports[1];
    assert_eq!(tools.slice_name, "ToolsOnly");
    assert!(!tools.truncated);
    assert!(tools.overall_pass, "ToolsOnly slice failed: {tools:#?}");
    assert_eq!(tools.states_explored, 64); // exact 2^6 tool subsets!
    assert_eq!(tools.properties[3].report.verdict, Verdict::Pass);
}

#[test]
fn slice_skips_uncovered_match_when_scrutinee_abstracted_but_keeps_when_retained() {
    // Issues #23 / #24:
    // - Regular dialogue node `Herald`, ambient read-only node `AmbientEcho`, and action `ReactAction`
    //   all use `match (...) exhaustive_reachable` over `(stage, faction)`.
    // - `CoreSlice` abstracts `faction` (intersecting match scrutinees): must PASS with
    //   `UncoveredMatch` skipped and logged in BOTH `skipped_assertions` and `over_approximations`.
    // - `RetainedBroken` (in the second program) retains all scrutinees of a non-exhaustive match
    //   while abstracting only `noise`: must STILL FAIL with `UncoveredMatch` (Invariant S2).
    let src = r#"
        region Hall;
        enum Faction { Guild, Crown }

        state {
            loc: region = Hall;
            stage: int[0..2] = 0;
            faction: Faction = Guild;
            acted: bool = false;
            talked: bool = false;
        }

        action SwitchFaction() {
            requires stage == 0 && faction == Guild;
            modifies faction;
            faction = Crown;
        }

        action ReactAction() {
            requires !acted;
            modifies acted, stage;
            match (stage, faction) exhaustive_reachable {
                (0, Guild) => { stage = 1; acted = true; }
                (0, Crown) => { stage = 1; acted = true; }
                (1, Guild) => { stage = 2; acted = true; }
                (1, Crown) => { stage = 2; acted = true; }
                (2, _) => { acted = true; }
            }
        }

        title: Herald
        location: Hall
        requires: !talked
        modifies: talked
        ---
        <<match (stage, faction) exhaustive_reachable>>
        <<case (0, Guild)>>
            Herald: "Early guild."
        <<case (0, Crown)>>
            Herald: "Early crown."
        <<case (1, _)>>
            Herald: "Mid stage."
        <<case (2, _)>>
            Herald: "Late stage."
        <<endmatch>>
        <<set talked = true>>
        ===

        title: AmbientEcho
        location: Hall
        ambient: true
        ---
        <<match (stage, faction) exhaustive_reachable>>
        <<case (0, Guild)>>
            Echo: "Quiet guild hall."
        <<case (0, Crown)>>
            Echo: "Quiet crown hall."
        <<case (1, _)>>
            Echo: "Busy hall."
        <<case (2, _)>>
            Echo: "Final hall."
        <<endmatch>>
        ===

        invariant StageBounded: stage >= 0 && stage <= 2;

        slice CoreStageOnly {
            abstract faction;
        }
    "#;

    let prog = compile(src);
    let concrete = check_program(&prog, CheckConfig { max_states: 5_000 });
    assert!(concrete.overall_pass, "concrete program must pass: {concrete:#?}");

    let rep = check_program_slice(&prog, "CoreStageOnly", CheckOptions::default())
        .expect("slice valid");
    assert!(
        rep.overall_pass,
        "slice abstracting match scrutinee must not trigger spurious UncoveredMatch: {rep:#?}"
    );
    assert!(
        rep.runtime_errors.is_empty(),
        "expected zero runtime errors in CoreStageOnly, got: {:?}",
        rep.runtime_errors
    );
    // All 3 tables (action ReactAction, dialogue Herald, ambient AmbientEcho) must be logged
    // in both `skipped_assertions` and `over_approximations`.
    let skipped_uncovered: Vec<&String> = rep
        .skipped_assertions
        .iter()
        .filter(|s| s.contains("UncoveredMatch"))
        .collect();
    assert_eq!(
        skipped_uncovered.len(),
        3,
        "expected 3 skipped UncoveredMatch entries (action + dialogue + ambient), got: {:?}",
        rep.skipped_assertions
    );
    let overapprox_uncovered: Vec<&String> = rep
        .over_approximations
        .iter()
        .filter(|s| s.contains("UncoveredMatch"))
        .collect();
    assert_eq!(
        overapprox_uncovered.len(),
        3,
        "expected 3 over_approximations UncoveredMatch entries, got: {:?}",
        rep.over_approximations
    );

    // Negative / non-vacuity test (Invariant S2):
    // When a slice retains ALL scrutinees of a non-exhaustive `exhaustive_reachable` match
    // (abstracting only an unrelated `noise` var), `UncoveredMatch` MUST still be caught!
    let broken_src = r#"
        region Hall;
        enum Faction { Guild, Crown }

        state {
            loc: region = Hall;
            faction: Faction = Guild;
            noise: int[0..3] = 0;
            done: bool = false;
        }

        action BumpNoise() {
            requires noise < 3;
            modifies noise;
            noise = noise + 1;
        }

        action FlipFaction() {
            requires faction == Guild;
            modifies faction;
            faction = Crown;
        }

        action BrokenActionMatch() {
            requires !done;
            modifies done;
            match (faction) exhaustive_reachable {
                Guild => { done = true; }
                // Missing Crown arm!
            }
        }

        title: BrokenDialogueMatch
        location: Hall
        requires: !done
        modifies: done
        ---
        <<match (faction) exhaustive_reachable>>
        <<case Guild>>
            Guard: "Guild only."
        <<endmatch>>
        <<set done = true>>
        ===

        invariant AlwaysOk: true;

        slice KeepFactionAbstractNoise {
            abstract noise;
        }
    "#;

    let broken_prog = compile(broken_src);
    let broken_rep =
        check_program_slice(&broken_prog, "KeepFactionAbstractNoise", CheckOptions::default())
            .expect("slice valid");
    assert!(
        !broken_rep.overall_pass,
        "slice retaining match scrutinee MUST still catch real UncoveredMatch!"
    );
    assert!(
        broken_rep
            .runtime_errors
            .iter()
            .any(|e| e.detail.contains("UncoveredMatch")),
        "expected UncoveredMatch runtime error when scrutinee is retained, got: {:?}",
        broken_rep.runtime_errors
    );
    assert!(
        broken_rep
            .skipped_assertions
            .iter()
            .all(|s| !s.contains("UncoveredMatch")),
        "must not skip UncoveredMatch when all scrutinees are retained: {:?}",
        broken_rep.skipped_assertions
    );
}
