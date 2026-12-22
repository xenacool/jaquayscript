//! Dual-Polarity Specification & Property Mutation Audit + Dead-Content Diagnostics.
//!
//! Directly counters Hillel Wayne's "weak/vacuous properties" trap (Formal Methods Theater):
//! every property in `examples/mini_jaquays/dungeon.jaq` and `examples/clockwork_tower/tower.jaq`
//! is verified in BOTH polarities:
//!   1. Positive polarity: clean specs pass 100% with 0 runtime errors and 0 dead nodes/actions/choices.
//!   2. Negative polarity: targeted real-world game-design mutations (dropped door guards, removed
//!      weak-fairness assumptions, one-way stair/dumbwaiter traps, broken `decreases` measures,
//!      removed item rewards, weakened resource checks, broken transition invariants) MUST flip the
//!      SPECIFIC expected property from `Pass` to `Fail` with a kernel-replayed counterexample
//!      (`trace_replayed == true`, Hard-Core Invariant I5).

use jaquay_checker::{CheckConfig, CheckReport, PropertyReport, Verdict, check_program};
use jaquay_ir::compile_program;
use jaquay_lang::parse_program;

const DUNGEON_SRC: &str = include_str!("../../../../examples/mini_jaquays/dungeon.jaq");
const TOWER_SRC: &str = include_str!("../../../../examples/clockwork_tower/tower.jaq");

fn check_src(src: &str) -> CheckReport {
    let ast = parse_program(src).expect("spec should parse");
    let prog = compile_program(&ast).expect("spec should compile");
    check_program(&prog, CheckConfig::default())
}

fn mutate_once(src: &str, target: &str, replacement: &str) -> String {
    assert!(
        src.contains(target),
        "mutation target not found in spec:\n  target: {target:?}"
    );
    let mutated = src.replacen(target, replacement, 1);
    assert_ne!(src, mutated, "mutation must change spec source");
    mutated
}

fn prop<'a>(rep: &'a CheckReport, name: &str) -> &'a PropertyReport {
    rep.properties
        .iter()
        .find(|p| p.name == name)
        .unwrap_or_else(|| panic!("property '{name}' not found in report: {rep:#?}"))
}

fn assert_killed(rep: &CheckReport, prop_name: &str) -> PropertyReport {
    assert!(
        !rep.overall_pass,
        "mutant must fail overall_pass (expected kill on '{prop_name}')"
    );
    let p = prop(rep, prop_name).clone();
    assert_eq!(
        p.verdict,
        Verdict::Fail,
        "expected property '{prop_name}' to flip Pass -> Fail, got: {p:#?}"
    );
    assert!(
        p.trace_replayed,
        "counterexample for '{prop_name}' must be kernel-replayed (I5): {p:#?}"
    );
    p
}

fn assert_runtime_killed(rep: &CheckReport, expected_substring: &str) -> PropertyReport {
    assert!(
        !rep.overall_pass,
        "mutant must fail overall_pass with runtime error containing '{expected_substring}'"
    );
    assert!(
        !rep.runtime_errors.is_empty(),
        "expected runtime error containing '{expected_substring}', got none: {rep:#?}"
    );
    let err = rep.runtime_errors[0].clone();
    assert_eq!(err.verdict, Verdict::Fail);
    assert!(
        err.detail.contains(expected_substring),
        "expected runtime error detail containing '{expected_substring}', got: {}",
        err.detail
    );
    assert!(
        err.trace_replayed,
        "runtime violation counterexample must be kernel-replayed (I5): {err:#?}"
    );
    assert!(!err.trace.is_empty(), "runtime violation must include trace");
    err
}

// ===========================================================================
// 1. Positive Polarity Baselines (Clean Specs Pass with Zero Dead Content)
// ===========================================================================

#[test]
fn baseline_dungeon_and_tower_pass_with_zero_dead_content() {
    let dungeon = check_src(DUNGEON_SRC);
    assert!(dungeon.overall_pass, "clean dungeon.jaq must pass: {dungeon:#?}");
    assert!(dungeon.runtime_errors.is_empty());
    assert!(dungeon.properties.iter().all(|p| p.verdict == Verdict::Pass && p.trace_replayed));
    assert!(
        dungeon.unreachable_nodes.is_empty(),
        "unexpected dead nodes: {:?}",
        dungeon.unreachable_nodes
    );
    assert!(
        dungeon.unreachable_actions.is_empty(),
        "unexpected dead actions: {:?}",
        dungeon.unreachable_actions
    );
    assert!(
        dungeon.unreachable_choices.is_empty(),
        "unexpected dead choices: {:?}",
        dungeon.unreachable_choices
    );

    let tower = check_src(TOWER_SRC);
    assert!(tower.overall_pass, "clean tower.jaq must pass: {tower:#?}");
    assert_eq!(tower.states_explored, 7236);
    assert!(tower.runtime_errors.is_empty());
    assert!(tower.properties.iter().all(|p| p.verdict == Verdict::Pass && p.trace_replayed));
    assert!(
        tower.unreachable_nodes.is_empty(),
        "unexpected dead nodes: {:?}",
        tower.unreachable_nodes
    );
    assert!(
        tower.unreachable_actions.is_empty(),
        "unexpected dead actions: {:?}",
        tower.unreachable_actions
    );
    assert!(
        tower.unreachable_choices.is_empty(),
        "unexpected dead choices: {:?}",
        tower.unreachable_choices
    );
}

// ===========================================================================
// 2. Negative Polarity Mutants — examples/mini_jaquays/dungeon.jaq
// ===========================================================================

#[test]
fn mutant_dungeon_drop_vault_door_guard_kills_vault_guarded() {
    // Designer forgets `!guard_alive` on the Vault door nav edge.
    let src = mutate_once(
        DUNGEON_SRC,
        "edge Courtyard <-> Vault when lever_pulled && !guard_alive && (Key in inv);",
        "edge Courtyard <-> Vault when lever_pulled && (Key in inv);",
    );
    let rep = check_src(&src);
    let killed = assert_killed(&rep, "VaultGuarded");
    assert!(!killed.trace.is_empty());
    assert!(
        killed.trace.last().unwrap().state_summary.contains("loc=Vault"),
        "counterexample must reach Vault with guard still alive: {:?}",
        killed.trace
    );
}

#[test]
fn mutant_dungeon_one_way_vault_trap_kills_hub_returnability_and_deadlock_free() {
    // Designer makes Courtyard -> Vault one-way and removes the Vault -> Entry escape chute.
    let src = mutate_once(
        DUNGEON_SRC,
        "edge Courtyard <-> Vault when lever_pulled && !guard_alive && (Key in inv);",
        "edge Courtyard -> Vault when lever_pulled && !guard_alive && (Key in inv);",
    );
    let src = mutate_once(&src, "edge Vault -> Entry when true;", "");
    let rep = check_src(&src);
    let hub = assert_killed(&rep, "AlwaysCanReturnToEntry");
    assert!(!hub.trace.is_empty());
    let dl = assert_killed(&rep, "NeverStuck");
    assert!(!dl.trace.is_empty());
}

#[test]
fn mutant_dungeon_remove_key_reward_kills_reachability_and_anti_softlock() {
    // Designer forgets to add `Key` to `inv` when solving the rune puzzle.
    let src = mutate_once(DUNGEON_SRC, "inv = inv union {Key};", "");
    let rep = check_src(&src);
    assert_killed(&rep, "CanClaimRelic");
    let softlock = assert_killed(&rep, "AlwaysWinnable");
    assert!(!softlock.trace.is_empty());
    // VaultKeeper becomes dead content too!
    assert!(rep.unreachable_nodes.contains(&"VaultKeeper".to_string()));
    assert!(
        rep.unreachable_choices
            .contains(&"VaultKeeper -> Claim the relic".to_string())
    );
}

#[test]
fn mutant_dungeon_weaken_gold_check_kills_bounds_contract() {
    // Designer lowers starting gold to 2 and drops the `<<if gold >= 5>>` guard on Claim the relic.
    let src = mutate_once(DUNGEON_SRC, "gold: int[0..100] = 5;", "gold: int[0..100] = 2;");
    let src = mutate_once(&src, "gold +|= 5;", "");
    let src = mutate_once(&src, "<<set gold +|= 5>>", "");
    let src = mutate_once(
        &src,
        "-> Claim the relic <<if gold >= 5>> <<once>>",
        "-> Claim the relic <<once>>",
    );
    let rep = check_src(&src);
    assert_runtime_killed(&rep, "BoundsOverflow");
}

#[test]
fn mutant_dungeon_break_vault_keeper_ensures_kills_contract() {
    // Designer accidentally adds gold instead of subtracting it, breaking `ensures: gold <= old(gold)`.
    let src = mutate_once(DUNGEON_SRC, "<<set gold -= 5>>", "<<set gold += 5>>");
    let rep = check_src(&src);
    assert_runtime_killed(&rep, "EnsuresFailed");
}

#[test]
fn mutant_dungeon_lose_relic_kills_transition_invariant() {
    // Designer adds a careless reset of `has_relic` inside `PullLever` (or `ShrineSage`), violating `has_relic => has_relic'`.
    let src = mutate_once(
        DUNGEON_SRC,
        "modifies: gold\n---\nSage: Welcome",
        "modifies: gold, has_relic\n---\n<<set has_relic = false>>\nSage: Welcome",
    );
    let rep = check_src(&src);
    let killed = assert_killed(&rep, "RelicNeverLost");
    assert!(!killed.trace.is_empty());
}

#[test]
fn mutant_dungeon_drop_lore_detour_kills_lore_reachability_and_flags_dead_node() {
    // Designer deletes `<<detour AncientHistory>>` from ShrineSage.
    let src = mutate_once(DUNGEON_SRC, "<<detour AncientHistory>>", "");
    let rep = check_src(&src);
    assert_killed(&rep, "CanHearAncientLore");
    assert_eq!(rep.unreachable_nodes, vec!["AncientHistory"]);
}

// ===========================================================================
// 3. Negative Polarity Mutants — examples/clockwork_tower/tower.jaq
// ===========================================================================

#[test]
fn mutant_tower_remove_weak_fairness_kills_winding_progress_with_lasso() {
    // Removing `weak_fair(WindClock::Solved)` allows the engine to jam WindClock infinitely.
    let src = mutate_once(
        TOWER_SRC,
        "temporal WindingProgress: weak_fair(WindClock::Solved) => ((at(Clockworks) && !clock_wound) ~> (clock_wound || !at(Clockworks)));",
        "temporal WindingProgress: ((at(Clockworks) && !clock_wound) ~> (clock_wound || !at(Clockworks)));",
    );
    let rep = check_src(&src);
    let killed = assert_killed(&rep, "WindingProgress");
    assert!(!killed.trace.is_empty(), "lasso must have a stem trace");
    assert!(
        !killed.cycle.is_empty(),
        "unfair liveness failure must produce a non-empty lasso cycle"
    );
    assert!(
        killed.cycle.iter().any(|s| s.action.contains("WindClock::Jammed")),
        "expected WindClock::Jammed in fair cycle: {:?}",
        killed.cycle
    );
}

#[test]
fn mutant_tower_one_way_stair_trap_kills_hub_returnability_and_anti_softlock() {
    // Turning the grand staircase `Atrium <-> Gallery` into a one-way drop traps a player who
    // ascends without the Brass gear (cannot wind the clock to open the Belfry lift, cannot return
    // to Atrium or Workshop).
    let src = mutate_once(
        TOWER_SRC,
        "edge Atrium <-> Gallery when levers[Stair];",
        "edge Atrium -> Gallery when levers[Stair];",
    );
    let rep = check_src(&src);
    let softlock = assert_killed(&rep, "AlwaysWinnable");
    assert!(!softlock.trace.is_empty());
    let hub = assert_killed(&rep, "AlwaysReturnToAtrium");
    assert!(!hub.trace.is_empty());
}

#[test]
fn mutant_tower_one_way_dumbwaiter_trap_kills_anti_softlock_and_hub_returnability() {
    // Turning `Workshop <-> Library` into a one-way lift traps players who ride up without raising
    // the Stair portcullis and drop through the Clockworks grate into Gallery.
    let src = mutate_once(
        TOWER_SRC,
        "edge Workshop <-> Library when Copper in gears;",
        "edge Workshop -> Library when Copper in gears;",
    );
    let rep = check_src(&src);
    let softlock = assert_killed(&rep, "AlwaysWinnable");
    assert!(!softlock.trace.is_empty());
    let hub = assert_killed(&rep, "AlwaysReturnToAtrium");
    assert!(!hub.trace.is_empty());
}

#[test]
fn mutant_tower_drop_belfry_clock_guard_kills_belfry_invariant() {
    // Designer drops the `clock_wound` gate on the Belfry hatch.
    let src = mutate_once(
        TOWER_SRC,
        "edge Clockworks <-> Belfry when clock_wound;",
        "edge Clockworks <-> Belfry when true;",
    );
    let rep = check_src(&src);
    let killed = assert_killed(&rep, "BelfryNeedsWoundClock");
    assert!(!killed.trace.is_empty());
}

#[test]
fn mutant_tower_drop_sentry_door_guard_kills_library_access_invariant() {
    // Designer forgets `!sentry_active` on `Gallery <-> Library`.
    let src = mutate_once(
        TOWER_SRC,
        "edge Gallery <-> Library when !sentry_active;",
        "edge Gallery <-> Library when true;",
    );
    let rep = check_src(&src);
    let killed = assert_killed(&rep, "LibraryAccessEarned");
    assert!(!killed.trace.is_empty());
}

#[test]
fn mutant_tower_remove_silver_gear_reward_kills_winnability_and_flags_dead_actions() {
    // Designer forgets to grant the Silver gear in Librarian's riddle.
    let src = mutate_once(TOWER_SRC, "<<set gears = gears union {Silver}>>\n        <<assert Silver in gears>>", "");
    let rep = check_src(&src);
    assert_killed(&rep, "CanRingBell");
    assert_killed(&rep, "AlwaysWinnable");
    assert!(rep.unreachable_actions.contains(&"WindClock::Solved".to_string()));
    assert!(rep.unreachable_actions.contains(&"WindClock::Jammed".to_string()));
    assert!(rep.unreachable_actions.contains(&"RingBell".to_string()));
}

#[test]
fn mutant_tower_break_sentry_hp_flag_kills_consistency_invariant() {
    // Designer sets sentry_hp = 0 on the killing blow but forgets `sentry_active = false`.
    let src = mutate_once(TOWER_SRC, "sentry_active = false;", "");
    let rep = check_src(&src);
    let killed = assert_killed(&rep, "SentryHpConsistent");
    assert!(!killed.trace.is_empty());
}

#[test]
fn mutant_tower_consume_gear_on_ring_bell_kills_gears_never_lost_transition_invariant() {
    // Designer removes Brass gear when ringing the bell, violating `gears subset gears'`.
    let src = mutate_once(
        TOWER_SRC,
        "action RingBell() {\n    requires at(Belfry) && clock_wound && !bell_rung;\n    modifies bell_rung;\n    ensures bell_rung;\n    bell_rung = true;",
        "action RingBell() {\n    requires at(Belfry) && clock_wound && !bell_rung;\n    modifies bell_rung, gears;\n    ensures bell_rung;\n    bell_rung = true;\n    gears = gears diff {Brass};",
    );
    let rep = check_src(&src);
    let killed = assert_killed(&rep, "GearsNeverLost");
    assert!(!killed.trace.is_empty());
}

#[test]
fn mutant_tower_weaken_oil_check_kills_bounds_contract() {
    // Designer starts with 0 oil and weakens WindClock by dropping `&& oil >= 1`.
    let src = mutate_once(TOWER_SRC, "oil: int[0..3] = 1;", "oil: int[0..3] = 0;");
    let src = mutate_once(
        &src,
        "requires at(Clockworks) && !clock_wound && (Brass in gears) && (Silver in gears) && oil >= 1;",
        "requires at(Clockworks) && !clock_wound && (Brass in gears) && (Silver in gears);",
    );
    let rep = check_src(&src);
    assert_runtime_killed(&rep, "BoundsOverflow");
}

// ===========================================================================
// 4. Dialogue Termination (`decreases`) Dual-Polarity Mutation
// ===========================================================================

const BARGAIN_LOOP: &str = r#"
region Bazaar;
state {
    loc: region = Bazaar;
    patience: int[0..3] = 3;
    deal_struck: bool = false;
}

title: Haggle
location: Bazaar
decreases: patience
modifies: patience, deal_struck
---
Broker: Patience remaining: {patience}.
-> Counter-offer <<if patience > 0 && !deal_struck>>
    <<set patience -= 1>>
    <<jump Haggle>>
-> Accept deal <<if !deal_struck>>
    <<set deal_struck = true>>
    Broker: Pleasure doing business.
-> Walk away
    Broker: Another time.
===

reachable CanStrikeDeal: deal_struck;
invariant PatienceNonNegative: patience >= 0;
"#;

#[test]
fn mutant_break_decreases_measure_kills_termination_contract() {
    // Positive polarity: clean spec passes with strictly decreasing loop measure.
    let clean = check_src(BARGAIN_LOOP);
    assert!(clean.overall_pass, "clean bargain loop must pass: {clean:#?}");
    assert!(clean.unreachable_choices.is_empty());

    // Negative polarity: designer forgets `<<set patience -= 1>>` before looping back.
    let broken = mutate_once(BARGAIN_LOOP, "<<set patience -= 1>>", "");
    let rep = check_src(&broken);
    let err = assert_runtime_killed(&rep, "DecreasesFailed");
    assert!(
        err.trace.iter().any(|s| s.action.contains("Counter-offer")),
        "counterexample must point to the non-decreasing choice: {:?}",
        err.trace
    );
}

// ===========================================================================
// 5. Dead-Content Diagnostics (unreachable_actions & unreachable_choices)
// ===========================================================================

#[test]
fn dead_actions_and_dead_host_branches_are_detected() {
    let src = r#"
enum DuelOutcome { Win, Surrender }
region Arena;
state {
    loc: region = Arena;
    gold: int[0..10] = 5;
    won: bool = false;
}

action DeadAction() {
    requires gold > 10;
    modifies won;
    won = true;
}

host action Duel() -> DuelOutcome {
    requires !won;
    modifies won;
    match outcome {
        Win => { won = true; }
        Surrender => { assume false; }
    }
}

action Gamble() {
    requires won;
    modifies gold;
    nondet {
        SmallWin => { gold +|= 1; }
        ImpossibleJackpot => { assume false; }
    }
}

action DialogueHelper() {
    requires false;
    modifies gold;
    gold +|= 1;
}

title: Announcer
location: Arena
modifies: gold
---
Announcer: Welcome!
<<do DialogueHelper>>
===
"#;
    let rep = check_src(src);
    assert!(rep.overall_pass, "dead-content diagnostics do not fail overall_pass: {rep:#?}");
    assert_eq!(
        rep.unreachable_actions,
        vec!["DeadAction", "Duel::Surrender", "Gamble::ImpossibleJackpot"],
        "DialogueHelper fired via <<do>> must NOT be flagged; dead action + dead branches must be"
    );
    assert!(rep.unreachable_nodes.is_empty());
    assert!(rep.unreachable_choices.is_empty());
}

#[test]
fn dead_dialogue_choices_including_impossible_guards_and_nested_choices_are_detected() {
    let src = r#"
region Market;
state {
    loc: region = Market;
    gold: int[0..10] = 5;
}

title: Merchant
location: Market
modifies: gold
---
Merchant: Wares for sale!
-> Buy golden crown <<if gold >= 50>>
    Merchant: Sold!
-> Browse curios
    Merchant: Anything catch your eye?
    -> Buy invisible cloak <<if gold < 0>>
        Merchant: Here you go.
    -> Never mind
        Merchant: Suit yourself.
-> Leave
    Merchant: Safe travels.
===
"#;
    let rep = check_src(src);
    assert!(rep.overall_pass, "dead-choice diagnostic does not fail overall_pass: {rep:#?}");
    assert!(rep.unreachable_nodes.is_empty());
    assert!(rep.unreachable_actions.is_empty());
    assert_eq!(
        rep.unreachable_choices,
        vec![
            "Merchant -> Buy golden crown",
            "Merchant -> Buy invisible cloak",
        ]
    );
}

#[test]
fn check_report_serde_backwards_compatible_without_new_fields() {
    // Legacy JSON CheckReport lacking `unreachable_actions` and `unreachable_choices` must
    // still deserialize cleanly via `#[serde(default)]`.
    let legacy_json = r#"{
        "states_explored": 1,
        "transitions_explored": 0,
        "truncated": false,
        "max_states": 100000,
        "assumptions": [],
        "runtime_errors": [],
        "properties": [],
        "overall_pass": true,
        "unreachable_nodes": []
    }"#;
    let parsed: CheckReport =
        serde_json::from_str(legacy_json).expect("legacy CheckReport JSON must deserialize");
    assert!(parsed.unreachable_actions.is_empty());
    assert!(parsed.unreachable_choices.is_empty());
}
