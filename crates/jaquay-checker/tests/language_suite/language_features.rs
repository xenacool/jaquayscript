//! End-to-end tests for the JaquayScript language upgrades: total maps, parameterized actions,
//! `choose`, `visit_count`, runtime `decreases` checking, inline `match`, `until`/`weak_until`,
//! and the unreachable-dialogue diagnostic. Every counterexample must replay (I5).

use jaquay_checker::{CheckConfig, CheckReport, PropertyReport, Verdict, check_program};
use jaquay_ir::{
    CompiledProgram, TransitionLabel, compile_program, execute_specific_action_with_args,
    step_all_enabled,
};
use jaquay_lang::parse_program;

fn compile(src: &str) -> CompiledProgram {
    let ast = parse_program(src).expect("spec should parse");
    compile_program(&ast).expect("spec should compile")
}

fn compile_err(src: &str) -> String {
    let ast = parse_program(src).expect("spec should parse");
    compile_program(&ast)
        .expect_err("spec must be rejected at compile time")
        .to_string()
}

fn check(src: &str) -> CheckReport {
    check_program(&compile(src), CheckConfig { max_states: 100_000 })
}

fn prop<'a>(rep: &'a CheckReport, name: &str) -> &'a PropertyReport {
    rep.properties
        .iter()
        .find(|p| p.name == name)
        .unwrap_or_else(|| panic!("property {name} missing: {rep:#?}"))
}

fn assert_pass(rep: &CheckReport, name: &str) {
    let p = prop(rep, name);
    assert_eq!(p.verdict, Verdict::Pass, "{name} should pass: {p:#?}");
    assert!(p.trace_replayed, "{name}: witness must replay");
}

fn assert_fail(rep: &CheckReport, name: &str) -> PropertyReport {
    let p = prop(rep, name).clone();
    assert_eq!(p.verdict, Verdict::Fail, "{name} should fail: {p:#?}");
    assert!(p.trace_replayed, "{name}: counterexample must replay (I5)");
    p
}

// ---------------------------------------------------------------------------
// Regression: shipped examples
// ---------------------------------------------------------------------------

#[test]
fn shipped_examples_keep_their_verdicts() {
    let clean = check(include_str!("../../../../examples/mini_jaquays/dungeon.jaq"));
    assert!(clean.overall_pass, "{clean:#?}");
    assert!(clean.unreachable_nodes.is_empty(), "{:?}", clean.unreachable_nodes);
    let buggy = check(include_str!(
        "../../../../examples/mini_jaquays/dungeon_softlock_bug.jaq"
    ));
    assert!(!buggy.overall_pass);
    assert_fail(&buggy, "AlwaysWinnable");
}

// ---------------------------------------------------------------------------
// Total maps + parameterized actions
// ---------------------------------------------------------------------------

const LEVERS: &str = r#"
enum Lever { A, B, C }
region Hall;
state {
    loc: region = Hall;
    levers: map<Lever, bool> = { A: false, _: false };
    pulls: int[0..3] = 0;
}
action PullLever(l: Lever) {
    requires !levers[l];
    modifies levers, pulls;
    ensures levers == old(levers) with [l := true];
    ensures pulls == old(pulls) + 1;
    levers[l] = true;
    pulls += 1;
}
action Wait() {
    requires !(forall l in Lever :: levers[l]);
}
invariant PullsCountLevers: pulls == count l in Lever :: levers[l];
reachable AllPulled: forall l in Lever :: levers[l];
reachable ExactlyAandC: levers == { A: true, B: false, C: true };
ctl CanAlwaysFinish: AG EF (forall l in Lever :: levers[l]);
temporal NoFairnessFails: eventually (forall l in Lever :: levers[l]);
temporal FairPulling: weak_fair(PullLever) => eventually (forall l in Lever :: levers[l]);
temporal OnlyAFairFails: weak_fair(PullLever(A)) => eventually (forall l in Lever :: levers[l]);
temporal EachFair: weak_fair(PullLever(A)) && weak_fair(PullLever(B)) && weak_fair(PullLever(C)) => eventually (forall l in Lever :: levers[l]);
"#;

#[test]
fn maps_and_parameterized_actions_verify() {
    let ir = compile(LEVERS);
    let init = ir.initial_state();
    let steps = step_all_enabled(&ir, &init);
    let pulls: Vec<String> = steps
        .iter()
        .filter(|s| matches!(s.label, TransitionLabel::Action { action_id: 0, .. }))
        .map(|s| ir.format_label(&s.label))
        .collect();
    assert_eq!(pulls, ["PullLever(A)", "PullLever(B)", "PullLever(C)"]);

    let rep = check(LEVERS);
    assert!(rep.runtime_errors.is_empty(), "{:#?}", rep.runtime_errors);
    assert_eq!(rep.states_explored, 8, "2^3 lever maps, pulls determined");
    assert_pass(&rep, "PullsCountLevers");
    assert_pass(&rep, "AllPulled");
    let exact = prop(&rep, "ExactlyAandC");
    assert_eq!(exact.verdict, Verdict::Pass);
    assert!(exact.trace.iter().any(|s| s.action == "PullLever(C)"));
    assert!(exact.trace.last().unwrap().state_summary.contains("levers={A: true, B: false, C: true}"));
    assert_pass(&rep, "CanAlwaysFinish");
    assert_fail(&rep, "NoFairnessFails");
    assert_pass(&rep, "FairPulling");
    let only_a = assert_fail(&rep, "OnlyAFairFails");
    assert!(!only_a.cycle.is_empty());
    assert_pass(&rep, "EachFair");
}

#[test]
fn host_api_executes_parameterized_actions_with_domain_checks() {
    let ir = compile(LEVERS);
    let init = ir.initial_state();
    let b = jaquay_ir::Value::Enum(1);
    let step = execute_specific_action_with_args(&ir, &init, 0, &[b], None).unwrap();
    assert!(step.violation.is_none());
    assert_eq!(ir.format_label(&step.label), "PullLever(B)");
    // Pulling B again violates `requires`; out-of-domain and wrong-arity args are rejected.
    assert!(execute_specific_action_with_args(&ir, &step.next_state, 0, &[b], None).is_err());
    assert!(
        execute_specific_action_with_args(&ir, &init, 0, &[jaquay_ir::Value::Enum(7)], None)
            .is_err()
    );
    assert!(execute_specific_action_with_args(&ir, &init, 0, &[], None).is_err());
}

#[test]
fn map_entry_bounds_are_kernel_checked() {
    let src = r#"
enum Slot { X, Y }
region R;
state { loc: region = R; charge: map<Slot, int[0..2]> = { X: 0, Y: 2 }; }
action Charge(s: Slot) { modifies charge; charge[s] += 1; }
"#;
    let rep = check(src);
    assert!(!rep.overall_pass);
    assert_eq!(rep.runtime_errors.len(), 1);
    let err = &rep.runtime_errors[0];
    assert!(err.detail.contains("BoundsOverflow") && err.detail.contains("charge[Y]"), "{err:#?}");
    assert!(err.trace_replayed);

    let saturating = r#"
enum Slot { X, Y }
region R;
state { loc: region = R; charge: map<Slot, int[0..2]> = { X: 0, Y: 2 }; }
action Charge(s: Slot) { modifies charge; charge[s] +|= 1; }
reachable Full: charge == { X: 2, Y: 2 };
invariant InRange: forall s in Slot :: charge[s] >= 0 && charge[s] <= 2;
"#;
    let rep = check(saturating);
    assert!(rep.overall_pass, "{rep:#?}");
    assert_eq!(rep.states_explored, 3);
}

#[test]
fn map_static_checks_reject_bad_programs() {
    let partial = r#"
enum Lever { A, B }
region R;
state { loc: region = R; m: map<Lever, bool> = { A: true }; }
"#;
    assert!(compile_err(partial).contains("not total"));

    let variants: Vec<String> = (0..33).map(|i| format!("V{i}")).collect();
    let too_wide = format!(
        "enum Big {{ {} }}\nregion R;\nstate {{ loc: region = R; m: map<Big, int[0..3]> = {{ _: 0 }}; }}\n",
        variants.join(", ")
    );
    assert!(compile_err(&too_wide).contains("64 bits"));

    let wrong_key = r#"
enum Lever { A, B }
enum Other { Z }
region R;
state { loc: region = R; m: map<Lever, bool> = { _: false }; }
invariant Bad: m[Z];
"#;
    assert!(compile_err(wrong_key).contains("map key"));

    let no_ctx = r#"
enum Lever { A, B }
region R;
state { loc: region = R; m: map<Lever, bool> = { _: false }; }
invariant Bad: { A: true, B: true } == { A: true, B: true };
"#;
    assert!(compile_err(no_ctx).contains("map-typed context"));
}

// ---------------------------------------------------------------------------
// choose
// ---------------------------------------------------------------------------

const RESCUE: &str = r#"
enum Hero { Ann, Bo, Cy }
region Camp;
state {
    loc: region = Camp;
    saved: map<Hero, bool> = { _: false };
}
action Rescue() {
    requires exists h in Hero :: !saved[h];
    modifies saved;
    choose h in Hero where !saved[h] {
        saved[h] = true;
        emit HeroSaved;
    }
}
reachable OnlyCySaved: saved == { Ann: false, Bo: false, Cy: true };
reachable AllSaved: forall h in Hero :: saved[h];
deadlock_free NoStuck unless forall h in Hero :: saved[h];
"#;

#[test]
fn choose_explores_every_witness_with_replayable_picks() {
    let ir = compile(RESCUE);
    let steps = step_all_enabled(&ir, &ir.initial_state());
    let labels: Vec<String> = steps.iter().map(|s| ir.format_label(&s.label)).collect();
    assert_eq!(
        labels,
        ["Rescue [choose Ann]", "Rescue [choose Bo]", "Rescue [choose Cy]"]
    );
    assert!(steps.iter().all(|s| s.emitted_events == ["HeroSaved"]));

    let rep = check(RESCUE);
    assert!(rep.overall_pass, "{rep:#?}");
    assert_eq!(rep.states_explored, 8);
    let only_cy = prop(&rep, "OnlyCySaved");
    assert!(only_cy.trace_replayed);
    assert!(only_cy.trace.iter().any(|s| s.action == "Rescue [choose Cy]"));
}

#[test]
fn choose_without_witness_fails_closed_unless_else() {
    let unguarded = RESCUE.replace("    requires exists h in Hero :: !saved[h];\n", "");
    let rep = check(&unguarded);
    assert!(!rep.overall_pass);
    assert_eq!(rep.runtime_errors.len(), 1);
    assert!(rep.runtime_errors[0].detail.contains("ChooseNoWitness"));
    assert!(rep.runtime_errors[0].trace_replayed);

    let with_else = unguarded.replace(
        "        emit HeroSaved;\n    }\n",
        "        emit HeroSaved;\n    } else {\n        emit NobodyLeft;\n    }\n",
    );
    let rep = check(&with_else);
    assert!(rep.runtime_errors.is_empty(), "{:#?}", rep.runtime_errors);
}

// ---------------------------------------------------------------------------
// visit_count
// ---------------------------------------------------------------------------

const GREETER: &str = r#"
region Plaza;
state { loc: region = Plaza; }

title: Greeter
location: Plaza
requires: true
modifies:
---
<<if visit_count(Greeter) >= 3>>
Greeter: You again! Visit number {visit_count(Greeter)}.
<<else>>
Greeter: Welcome, newcomer.
<<endif>>
===

reachable ThirdVisit: visit_count(Greeter) == 3;
reachable Saturated: visit_count(Greeter) == 255;
invariant Bounded: visit_count(Greeter) >= 0 && visit_count(Greeter) <= 255;
"#;

#[test]
fn visit_count_is_a_saturating_bounded_counter() {
    let ir = compile(GREETER);
    assert!(ir.nodes[0].counts_visits);
    let mut st = ir.initial_state();
    let mut last_line = String::new();
    for _ in 0..4 {
        let step = step_all_enabled(&ir, &st)
            .into_iter()
            .find(|s| matches!(s.label, TransitionLabel::EnterDialogue { .. }))
            .unwrap();
        assert!(step.violation.is_none());
        last_line = step.dialogue_lines[0].text.clone();
        st = step.next_state;
    }
    assert_eq!(last_line, "You again! Visit number 4.");

    let rep = check(GREETER);
    assert!(rep.overall_pass, "{rep:#?}");
    assert_eq!(rep.states_explored, 256, "counts 0..=255 then saturate");
    assert_pass(&rep, "ThirdVisit");
    assert_pass(&rep, "Saturated");
}

// ---------------------------------------------------------------------------
// decreases
// ---------------------------------------------------------------------------

const SHOP: &str = r#"
region Market;
state { loc: region = Market; gold: int[0..3] = 3; }

title: Shop
location: Market
decreases: gold
modifies: gold
---
Merchant: You have {gold} gold.
-> Buy a trinket <<if gold > 0>>
    <<set gold -= 1>>
    <<jump Shop>>
-> Leave
    Merchant: Farewell.
===

reachable Broke: gold == 0;
"#;

#[test]
fn decreasing_dialogue_loop_passes() {
    let ir = compile(SHOP);
    assert_eq!(ir.nodes[0].loop_group, Some(0));
    let rep = check(SHOP);
    assert!(rep.overall_pass, "{rep:#?}");
}

#[test]
fn non_decreasing_dialogue_loop_is_caught_with_replayed_trace() {
    let looping = SHOP.replace(
        "-> Leave\n",
        "-> Just browsing\n    <<jump Shop>>\n-> Leave\n",
    );
    let rep = check(&looping);
    assert!(!rep.overall_pass);
    assert_eq!(rep.runtime_errors.len(), 1);
    let err = &rep.runtime_errors[0];
    assert!(err.detail.contains("DecreasesFailed"), "{err:#?}");
    assert!(err.trace_replayed);
    assert!(err.trace.iter().any(|s| s.action.contains("Just browsing")));
}

#[test]
fn loop_members_must_all_declare_decreases() {
    let src = r#"
region Market;
state { loc: region = Market; gold: int[0..3] = 3; }

title: Ping
location: Market
decreases: gold
modifies: gold
---
<<jump Pong>>
===

title: Pong
modifies: gold
---
<<set gold -= 1>>
<<jump Ping>>
===
"#;
    assert!(compile_err(src).contains("declares no `decreases:`"));
}

#[test]
fn detour_loop_decreases_is_checked_and_restored_on_return() {
    // Countdown detours into itself while `n` strictly decreases; the depth stays <= 3 < 4.
    let src = r#"
region Den;
state { loc: region = Den; n: int[0..3] = 3; }

title: Countdown
location: Den
decreases: n
modifies: n
---
<<if n > 1>>
<<set n -= 1>>
<<detour Countdown>>
<<endif>>
Echo: n is {n}.
===

reachable Bottom: n == 1;
"#;
    let rep = check(src);
    assert!(rep.overall_pass, "{rep:#?}");
}

// ---------------------------------------------------------------------------
// match expressions
// ---------------------------------------------------------------------------

const INN: &str = r#"
enum Mood { Calm, Angry, Sad }
region Inn;
state { loc: region = Inn; mood: Mood = Angry; score: int[0..10] = 0; }
action Soothe() {
    requires mood != Calm;
    modifies mood;
    mood = match mood { Angry => Sad, Sad => Calm, Calm => Calm };
}

title: Innkeeper
location: Inn
modifies: score
---
Innkeeper: Mood level {match mood { Calm => 1, Angry => 3, _ => 2 }} today.
<<set score = match mood { Calm => 10, _ => 0 }>>
===

reachable CalmScore: score == 10;
invariant ScoreShape: score == 0 || score == 10;
"#;

#[test]
fn inline_match_expressions_evaluate_and_render() {
    let ir = compile(INN);
    let enter = step_all_enabled(&ir, &ir.initial_state())
        .into_iter()
        .find(|s| matches!(s.label, TransitionLabel::EnterDialogue { .. }))
        .unwrap();
    assert_eq!(enter.dialogue_lines[0].text, "Mood level 3 today.");
    let rep = check(INN);
    assert!(rep.overall_pass, "{rep:#?}");
}

#[test]
fn non_exhaustive_match_is_rejected() {
    let bad = INN.replace("Sad => Calm, Calm => Calm", "Sad => Calm");
    assert!(compile_err(&bad).contains("non-exhaustive"));
}

// ---------------------------------------------------------------------------
// until / weak_until
// ---------------------------------------------------------------------------

const GATE: &str = r#"
region Gate;
state { loc: region = Gate; has_key: bool = false; door_open: bool = false; }
action GetKey() { requires !has_key; modifies has_key; has_key = true; }
action OpenDoor() { requires has_key && !door_open; modifies door_open; door_open = true; }
action Loiter() { requires !door_open; }
temporal ClosedUntilKey: !door_open weak_until has_key;
temporal KeyEventually: !door_open until has_key;
temporal KeyEventuallyFair: weak_fair(GetKey) => (!door_open until has_key);
"#;

#[test]
fn until_and_weak_until_verdicts() {
    let rep = check(GATE);
    assert_pass(&rep, "ClosedUntilKey");
    let strong = assert_fail(&rep, "KeyEventually");
    assert!(!strong.cycle.is_empty(), "strong until fails via a Loiter lasso");
    assert!(strong.cycle.iter().all(|s| s.action == "Loiter"));
    assert_pass(&rep, "KeyEventuallyFair");

    let leaky = GATE.replace("requires has_key && !door_open;", "requires !door_open;");
    let rep = check(&leaky);
    let weak = assert_fail(&rep, "ClosedUntilKey");
    assert!(weak.trace.iter().any(|s| s.action == "OpenDoor"));
    assert!(weak.cycle.is_empty(), "weak until fails on a finite prefix");
}

// ---------------------------------------------------------------------------
// Unreachable dialogue diagnostic, <<do Action(args)>>, region params
// ---------------------------------------------------------------------------

#[test]
fn unreachable_dialogue_nodes_are_reported() {
    let src = r#"
region A, B;
state { loc: region = A; }

title: Hermit
location: B
modifies:
---
Hermit: Nobody ever finds me.
===

title: Guide
location: A
modifies:
---
Guide: Hello.
===
"#;
    let rep = check(src);
    assert_eq!(rep.unreachable_nodes, ["Hermit"]);
    assert!(rep.overall_pass, "diagnostic does not fail the run");
}

#[test]
fn dialogue_do_with_args_and_region_parameters() {
    let src = r#"
enum Lever { A, B }
region Hall, Tower;
state { loc: region = Hall; levers: map<Lever, bool> = { _: false }; }
action PullLever(l: Lever) {
    requires at(Hall) && !levers[l] && (l == A || levers[A]);
    modifies levers;
    levers[l] = true;
}
action Teleport(r: region) {
    requires !at(r);
    modifies loc;
    loc = r;
}

title: Butler
location: Tower
modifies: levers
---
Butler: Allow me.
<<do PullLever(B)>>
===

reachable BPulledInTower: at(Tower) && levers[B] && !levers[A];
"#;
    let rep = check(src);
    assert!(rep.overall_pass, "{rep:#?}");
    let w = prop(&rep, "BPulledInTower");
    assert!(w.trace.iter().any(|s| s.action == "Teleport(Tower)"));
    assert!(w.trace.iter().any(|s| s.action == "Talk(Butler)"));
}

#[test]
fn compiled_ir_with_new_features_round_trips_through_json() {
    for src in [LEVERS, RESCUE, GREETER, SHOP, INN, GATE] {
        let ir = compile(src);
        let json = serde_json::to_string(&ir).unwrap();
        let back: CompiledProgram = serde_json::from_str(&json).unwrap();
        assert_eq!(ir, back);
    }
}
