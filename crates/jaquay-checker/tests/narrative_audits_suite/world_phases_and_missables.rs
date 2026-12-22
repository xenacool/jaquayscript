//! Phase-2 severe verification oracles for Issue #26:
//! - Ordered enum comparisons (`<`, `<=`, `>`, `>=`) in explicit & `--symbolic` ROBBD
//! - `phase` declarations (shorthand enums, existing vars, integer threshold cascades)
//! - `missable_after(<cond>)` intentional-missable contracts (pre-window reachability,
//!   accidental pre-window lockout detection, strict vs advisory closure, explicit ↔ symbolic parity)
//! - World-phase mutation deltas, cosmetic-only phase boundary detection, monotonicity verification,
//!   unannotated accidental-missable lockout detection, and honest slicing (`UnsupportedInSlice`).

use jaquay_checker::{
    BlindspotConfig, CheckOptions, SymbolicConfig, Verdict, audit_blindspots,
    audit_phases_explicit, audit_phases_symbolic, check_all_slices, check_program_symbolic,
    check_program_with_options,
};
use jaquay_ir::{CompiledProgram, compile_program};
use jaquay_lang::parse_program;

fn compile_src(src: &str) -> CompiledProgram {
    let ast = parse_program(src).unwrap_or_else(|e| panic!("parse failed: {e}"));
    compile_program(&ast).unwrap_or_else(|e| panic!("compile failed: {e}"))
}

// ===========================================================================
// 1. Accidental pre-window lockout vs intentional missable_after (explicit ↔ symbolic)
// ===========================================================================

#[test]
fn missable_after_catches_accidental_pre_window_lockout_and_passes_when_fixed() {
    // BUG: `PullLever` can fire during `Dusk` (BEFORE `BloodMoon`), accidentally sealing the door
    // to `ChapelNpc` before the declared `missable_after(world_phase >= BloodMoon)` window!
    let buggy_src = r#"
region Plaza, Chapel;

state {
    loc: region = Plaza;
    lever_pulled: bool = false;
    blessed: bool = false;
    ended: bool = false;
}

phase world_phase { Dusk, BloodMoon };

navmap {
    edge Plaza <-> Chapel when !lever_pulled && world_phase < BloodMoon;
}

action PullLever() {
    requires at(Plaza) && !lever_pulled && !ended;
    modifies lever_pulled;
    lever_pulled = true;
}

action TriggerBloodMoon() {
    requires at(Plaza) && world_phase == Dusk && !ended;
    modifies world_phase;
    world_phase = BloodMoon;
}

action Finish() {
    requires world_phase == BloodMoon && !ended;
    modifies ended;
    ended = true;
}

title: ChapelNpc
location: Chapel
requires: world_phase < BloodMoon && !blessed && !ended
modifies: blessed
---
Keeper: Blessings upon you.
<<set blessed = true>>
===

missable_after(world_phase >= BloodMoon) strict ChapelNpc unless (ended);
missable_after(world_phase >= BloodMoon) BlessingQuest: blessed unless (ended);
"#;

    let prog_bug = compile_src(buggy_src);
    let exp_bug = check_program_with_options(&prog_bug, CheckOptions::default());
    let sym_bug = check_program_symbolic(&prog_bug, SymbolicConfig::default()).unwrap();

    for (backend, props) in [("explicit", &exp_bug.properties), ("symbolic", &sym_bug.properties)] {
        for pname in ["ChapelNpc", "BlessingQuest"] {
            let p = props.iter().find(|r| r.name == pname).unwrap();
            assert_eq!(
                p.verdict,
                Verdict::Fail,
                "{backend}: {pname} MUST fail on accidental pre-BloodMoon lockout"
            );
            assert!(
                p.trace_replayed,
                "{backend}: {pname} counterexample must independently replay"
            );
            assert!(
                p.trace.iter().any(|s| s.action.contains("PullLever")),
                "{backend}: counterexample should show PullLever causing lockout: {:?}",
                p.trace
            );
        }
    }

    // FIX: remove `!lever_pulled` from the Chapel door so ChapelNpc only closes at BloodMoon.
    let fixed_src = buggy_src.replace(
        "edge Plaza <-> Chapel when !lever_pulled && world_phase < BloodMoon;",
        "edge Plaza <-> Chapel when world_phase < BloodMoon;",
    );
    let prog_fix = compile_src(&fixed_src);
    let exp_fix = check_program_with_options(&prog_fix, CheckOptions::default());
    let sym_fix = check_program_symbolic(&prog_fix, SymbolicConfig::default()).unwrap();
    assert!(exp_fix.overall_pass, "fixed explicit must pass: {exp_fix:#?}");
    assert!(sym_fix.overall_pass, "fixed symbolic must pass: {sym_fix:#?}");

    // Fail-closed truncation check (I-Phase2): tiny max_states must yield BoundedUnknown.
    let trunc = check_program_with_options(
        &prog_fix,
        CheckOptions {
            max_states: 2,
            use_symmetry: false,
            use_por: false,
        },
    );
    assert!(!trunc.overall_pass);
    assert!(
        trunc
            .properties
            .iter()
            .all(|p| p.verdict == Verdict::BoundedUnknown)
    );
}

#[test]
fn missable_after_strict_closure_vs_advisory_and_vacuity() {
    // `ChapelNpc` does NOT actually close after `BloodMoon` (still enterable during `BloodMoon`).
    // -> Non-strict passes with advisory receipt; `strict` FAILS with replayed CE!
    // -> `DeadNpc` (never reachable before `BloodMoon`) fails vacuity in both explicit & symbolic!
    let src = r#"
region Plaza;
state { loc: region = Plaza; done: bool = false; }
phase world_phase { Dusk, BloodMoon };

action AdvancePhase() {
    requires world_phase == Dusk;
    modifies world_phase;
    world_phase = BloodMoon;
}

title: AlwaysOpenNpc
location: Plaza
---
Npc: Still here even during the Blood Moon!
===

title: DeadNpc
location: Plaza
requires: false
---
Ghost: Never reachable.
===

missable_after(world_phase >= BloodMoon) AlwaysOpenNpc;
missable_after(world_phase >= BloodMoon) strict StrictCheck: !in_dialogue && at(Plaza);
missable_after(world_phase >= BloodMoon) DeadNpc;
"#;
    let prog = compile_src(src);
    let exp = check_program_with_options(&prog, CheckOptions::default());
    let sym = check_program_symbolic(&prog, SymbolicConfig::default()).unwrap();

    for (backend, props) in [("explicit", &exp.properties), ("symbolic", &sym.properties)] {
        let open = props.iter().find(|p| p.name == "AlwaysOpenNpc").unwrap();
        let strict = props.iter().find(|p| p.name == "StrictCheck").unwrap();
        let dead = props.iter().find(|p| p.name == "DeadNpc").unwrap();

        assert_eq!(open.verdict, Verdict::Pass, "{backend}: advisory should pass");
        assert!(open.detail.contains("advisory"));

        assert_eq!(strict.verdict, Verdict::Fail, "{backend}: strict closure must fail");
        assert!(strict.trace_replayed, "{backend}: strict CE must replay");

        assert_eq!(dead.verdict, Verdict::Fail, "{backend}: vacuous missable must fail");
        assert!(dead.detail.contains("vacuous"));
    }
}

// ===========================================================================
// 2. Unannotated accidental-missable lockout detection (`--audit-phases`)
// ===========================================================================

#[test]
fn audit_phases_flags_unannotated_lockout_and_clears_once_annotated() {
    let unannotated_src = r#"
region Square;
state { loc: region = Square; ended: bool = false; }
phase world_phase { Dusk, BloodMoon };

action TriggerBloodMoon() {
    requires world_phase == Dusk && !ended;
    modifies world_phase;
    world_phase = BloodMoon;
}

action EndGame() {
    requires world_phase == BloodMoon && !ended;
    modifies ended;
    ended = true;
}

title: SideMerchant
location: Square
requires: world_phase == Dusk && !ended
---
Merchant: Buy my lantern before the Blood Moon!
===
"#;
    let prog_unann = compile_src(unannotated_src);
    let exp_unann = audit_phases_explicit(&prog_unann, CheckOptions::default());
    let sym_unann =
        audit_phases_symbolic(&prog_unann, SymbolicConfig::default(), CheckOptions::default());

    for (label, rep) in [("explicit", &exp_unann), ("symbolic", &sym_unann)] {
        assert!(!rep.overall_pass, "{label}: unannotated lockout must fail phase audit");
        assert_eq!(rep.unannotated_lockouts.len(), 1);
        assert_eq!(rep.unannotated_lockouts[0].node, "SideMerchant");
        assert!(rep.unannotated_lockouts[0].trace_replayed);
    }

    // Annotate `SideMerchant` with `missable_after` -> audit clears to PASS!
    let annotated_src = format!(
        "{unannotated_src}\nmissable_after(world_phase >= BloodMoon) strict SideMerchant unless (ended);\n"
    );
    let prog_ann = compile_src(&annotated_src);
    let exp_ann = audit_phases_explicit(&prog_ann, CheckOptions::default());
    let sym_ann =
        audit_phases_symbolic(&prog_ann, SymbolicConfig::default(), CheckOptions::default());
    assert!(exp_ann.overall_pass, "explicit annotated must pass: {exp_ann:#?}");
    assert!(sym_ann.overall_pass, "symbolic annotated must pass: {sym_ann:#?}");
    assert!(exp_ann.unannotated_lockouts.is_empty());
}

// ===========================================================================
// 3. Cosmetic-only world phase detection, monotonicity, & threshold cascades
// ===========================================================================

#[test]
fn phase_mutation_audit_detects_cosmetic_boundary_monotonicity_violation_and_thresholds() {
    // Dawn -> Dusk changes NOTHING (cosmetic-only!).
    // Dusk -> BloodMoon opens SecretVault edge AND mutates Watcher actor.
    let src = r#"
region Hub, SecretVault;
state { loc: region = Hub; insight: int[0..50] = 0; }

phase world_phase { Dawn, Dusk, BloodMoon };
phase insight thresholds (15, 40);

actor Watcher { home: Hub; status: Alive; stationary: true; }

navmap {
    edge Hub <-> SecretVault when world_phase >= BloodMoon;
}

action AdvanceToDusk() {
    requires world_phase == Dawn;
    modifies world_phase;
    world_phase = Dusk;
}

action AdvanceToBloodMoon() {
    requires world_phase == Dusk;
    modifies world_phase, Watcher;
    world_phase = BloodMoon;
    Watcher.status = Hostile;
}

action Study15() {
    requires insight == 0;
    modifies insight;
    insight = 20;
}

action Study40() {
    requires insight == 20;
    modifies insight;
    insight = 45;
}

ambient title: MildWhispers
location: Hub
requires: insight >= 15 && insight < 40
---
Voices: Mild whispers.
===

ambient title: EldritchChorus
location: Hub
requires: insight >= 40
---
Voices: The chorus awakens!
===
"#;
    let prog = compile_src(src);
    let audit = audit_phases_explicit(&prog, CheckOptions::default());
    assert!(audit.overall_pass, "expected monotonic pass: {audit:#?}");

    // `world_phase`: Dawn -> Dusk MUST be cosmetic_only == true; Dusk -> BloodMoon MUST be false!
    let wp = audit
        .phase_mutations
        .iter()
        .find(|p| p.var_name == "world_phase")
        .unwrap();
    assert!(wp.monotonic_pass);
    assert_eq!(wp.boundaries.len(), 2);
    assert!(
        wp.boundaries[0].cosmetic_only,
        "Dawn -> Dusk must be flagged cosmetic-only: {:?}",
        wp.boundaries[0]
    );
    assert!(!wp.boundaries[1].cosmetic_only);
    assert!(!wp.boundaries[1].nav_edges_opened.is_empty());
    assert_eq!(wp.boundaries[1].actors_changed, vec!["Watcher"]);
    assert_eq!(wp.cosmetic_boundaries, vec!["world_phase: Dawn -> Dusk"]);

    // `insight` threshold cascade: `< 15 -> 15..39` opens MildWhispers; `15..39 -> >= 40` swaps to EldritchChorus!
    let ins = audit
        .phase_mutations
        .iter()
        .find(|p| p.var_name == "insight")
        .unwrap();
    assert_eq!(ins.bands.len(), 3);
    assert_eq!(ins.boundaries.len(), 2);
    assert!(!ins.boundaries[0].cosmetic_only);
    assert!(!ins.boundaries[1].cosmetic_only);
    assert!(ins.boundaries[0].nodes_opened.contains(&"MildWhispers".to_string()));
    assert!(ins.boundaries[1].nodes_opened.contains(&"EldritchChorus".to_string()));

    // `jaquay blindspots` also surfaces `phase_audits` with identical cosmetic boundary!
    let bs = audit_blindspots(&prog, BlindspotConfig::default(), None, None).unwrap();
    assert_eq!(bs.phase_audits.len(), 2);
    assert_eq!(
        bs.phase_audits[0].cosmetic_boundaries,
        vec!["world_phase: Dawn -> Dusk"]
    );

    // Non-monotonic regression probe: adding `RegressPhase` (BloodMoon -> Dusk) MUST fail monotonicity!
    let regress_src = format!(
        "{src}\naction RegressPhase() {{ requires world_phase == BloodMoon; modifies world_phase; world_phase = Dusk; }}\n"
    );
    let prog_reg = compile_src(&regress_src);
    let exp_reg = audit_phases_explicit(&prog_reg, CheckOptions::default());
    let sym_reg =
        audit_phases_symbolic(&prog_reg, SymbolicConfig::default(), CheckOptions::default());
    for (label, rep) in [("explicit", &exp_reg), ("symbolic", &sym_reg)] {
        assert!(!rep.overall_pass, "{label}: phase regression must fail");
        let wp_r = rep
            .phase_mutations
            .iter()
            .find(|p| p.var_name == "world_phase")
            .unwrap();
        assert!(!wp_r.monotonic_pass, "{label}: monotonic_pass must be false");
        assert!(wp_r.monotonic_trace_replayed);
    }
}

// ===========================================================================
// 4. Honest slicing & negative compile-time validation
// ===========================================================================

#[test]
fn missable_after_is_unsupported_in_slice_and_bad_decls_fail_compile() {
    let slice_src = r#"
region Hub;
state { loc: region = Hub; noise: bool = false; done: bool = false; }
phase world_phase { Dusk, BloodMoon };
action FlipNoise() { modifies noise; noise = !noise; }
action Advance() { requires world_phase == Dusk; modifies world_phase; world_phase = BloodMoon; }
action DoSide() { requires world_phase == Dusk && !done; modifies done; done = true; }
slice NoNoise { abstract noise; }
invariant Ok: world_phase >= Dusk;
missable_after(world_phase >= BloodMoon) Side: done;
"#;
    let prog = compile_src(slice_src);
    let slices = check_all_slices(&prog, CheckOptions::default()).unwrap();
    assert_eq!(slices.len(), 1);
    let m = slices[0]
        .properties
        .iter()
        .find(|p| p.report.name == "Side")
        .unwrap();
    assert_eq!(m.report.verdict, Verdict::UnsupportedInSlice);
    assert!(!m.preserved_by_slice);

    let bad_specs = [
        // 1. Only 1 variant in shorthand phase
        ("one_variant_phase", "phase p { OnlyOne };"),
        // 2. Non-ascending integer thresholds
        (
            "unsorted_thresholds",
            "state { x: int[0..50] = 0; }\nphase x thresholds (30, 15);",
        ),
        // 3. Threshold out of range
        (
            "oob_threshold",
            "state { x: int[0..50] = 0; }\nphase x thresholds (0, 20);",
        ),
        // 4. Symmetric enum declared as ordered phase
        (
            "symmetric_enum_phase",
            "symmetric enum Tok { A, B }\nstate { t: Tok = A; }\nphase t;",
        ),
        // 5. missable_after targeting unknown dialogue node
        (
            "unknown_missable_node",
            "state { flag: bool = false; }\nmissable_after(flag) GhostNode;",
        ),
        // 6. missable_after with non-bool lockout condition
        (
            "non_bool_after",
            "state { x: int[0..3] = 0; done: bool = false; }\nmissable_after(x) P: done;",
        ),
    ];

    for (label, src) in bad_specs {
        let failed = match parse_program(src) {
            Err(_) => true,
            Ok(ast) => compile_program(&ast).is_err(),
        };
        assert!(failed, "negative case '{label}' MUST be rejected!");
    }
}
