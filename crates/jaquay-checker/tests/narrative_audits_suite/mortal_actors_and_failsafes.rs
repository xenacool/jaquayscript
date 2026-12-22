//! Phase-2 severe verification oracles for Issue #25:
//! - Mortal actor entities (`actor`, `Actor`, `ActorStatus`, `alive`, `dead`, `hostile`,
//!   `captured`, `present`, `in_party`, `kill`, `move_actor`, `recruit`, `dismiss`)
//! - Adversarial killable-NPC failsafe verification (`failsafe_completable`, `--audit-failsafes`,
//!   SPOF isolation + correlated murderhobo, explicit ↔ `--symbolic` ROBBD parity, replayed CEs)
//! - Companion/party interjection hooks (`<<interject>>`, `<<interject_slot>>`, top-level
//!   `interject:`), zero-state-cost invariant (I-Interject1), `once` parity, `tags` / `stats` /
//!   `blindspots` audit accuracy (I-Interject2), and negative compile-time purity probes.

use jaquay_checker::{
    BlindspotConfig, CheckOptions, FailsafeActorStatus, StatsConfig, SymbolicConfig,
    TagReactionKind, TagsConfig, Verdict, analyze_program_stats, audit_blindspots,
    audit_failsafes_explicit, audit_failsafes_symbolic, audit_tags, check_all_slices,
    check_program_symbolic, check_program_with_options,
};
use jaquay_ir::{CompiledProgram, TransitionLabel, compile_program, step_all_enabled};
use jaquay_lang::parse_program;

fn compile_src(src: &str) -> CompiledProgram {
    let ast = parse_program(src).unwrap_or_else(|e| panic!("parse failed: {e}"));
    compile_program(&ast).unwrap_or_else(|e| panic!("compile failed: {e}"))
}

// ===========================================================================
// 1. Actor semantics, Party Liveness (I-Actor2), explicit ↔ symbolic ↔ slices
// ===========================================================================

#[test]
fn mortal_actors_semantics_and_explicit_symbolic_slice_parity() {
    let src = r#"
region Camp, Ruins;

state {
    loc: region = Camp;
    relic: bool = false;
    done: bool = false;
}

actor Vespera {
    home: Camp;
    status: Alive;
    disposition: int[-3..3] = 0;
    companion: true;
    in_party: true;
    killable: true;
}

actor Greirat {
    home: Camp;
    status: Alive;
    killable: true;
}

actor Statue {
    home: Ruins;
    status: Alive;
    killable: false;
    stationary: true;
}

navmap {
    edge Camp <-> Ruins when true;
}

action SendGreirat() {
    requires alive(Greirat) && Greirat.loc == Camp && !done;
    modifies Greirat;
    move_actor(Greirat, Ruins);
}

action StrikeActor(a: Actor) {
    requires present(a) && !done;
    modifies Actor;
    kill(a);
}

action DismissShadow() {
    requires in_party(Vespera) && !done;
    modifies Vespera;
    dismiss(Vespera);
}

action RecruitShadow() {
    requires !in_party(Vespera) && present(Vespera) && !done;
    modifies Vespera;
    recruit(Vespera);
}

action PraiseShadow() {
    requires present(Vespera) && Vespera.disposition < 3 && !done;
    modifies Vespera.disposition;
    Vespera.disposition += 1;
}

action Finish() {
    requires at(Ruins) && !done;
    modifies relic, done;
    relic = true;
    done = true;
}

slice AbstractGreirat {
    abstract Greirat;
}

invariant PartyAlwaysAlive: forall a in Actor :: in_party(a) => alive(a);
invariant StationaryPinned: Statue.loc == Ruins;
reachable GreiratMoved: Greirat.loc == Ruins && alive(Greirat);
reachable VesperaSlainNotInParty: dead(Vespera) && !in_party(Vespera);
failsafe_completable RelicSafe: goal (done) unless (done) actors (Greirat) max_kills 1;
"#;
    let prog = compile_src(src);

    // Explicit check (exact, no symmetry/POR)
    let exp = check_program_with_options(
        &prog,
        CheckOptions {
            max_states: 50_000,
            use_symmetry: false,
            use_por: false,
        },
    );
    assert!(exp.overall_pass, "explicit check failed: {exp:#?}");

    // Symbolic ROBBD parity
    let sym = check_program_symbolic(&prog, SymbolicConfig::default())
        .expect("symbolic ROBBD must succeed");
    assert!(sym.overall_pass, "symbolic check failed: {sym:#?}");
    assert_eq!(
        sym.reachable_states_exact,
        Some(exp.states_explored as u128),
        "exact reachable state count must match between explicit and symbolic ROBBD"
    );

    // Compositional slice: `abstract Greirat` succeeds without DataflowLeak, proves safety
    // invariants over retained actors, and honestly marks `failsafe_completable` UnsupportedInSlice.
    let slices = check_all_slices(&prog, CheckOptions::default()).expect("slices must compile");
    assert_eq!(slices.len(), 1);
    let s = &slices[0];
    assert!(s.overall_pass, "slice failed: {s:#?}");
    let fs_slice = s
        .properties
        .iter()
        .find(|p| p.report.name == "RelicSafe")
        .expect("RelicSafe in slice");
    assert_eq!(fs_slice.report.verdict, Verdict::UnsupportedInSlice);
    assert!(!fs_slice.preserved_by_slice);
}

// ===========================================================================
// 2. Adversarial killable-NPC failsafe mutation oracle (I-Failsafe1)
// ===========================================================================

const UNGUARDED_QUEST_SPEC: &str = r#"
region Town, Shrine;

state {
    loc: region = Town;
    has_key: bool = false;
    quest_done: bool = false;
    ended: bool = false;
}

actor Questgiver {
    home: Town;
    status: Alive;
    killable: true;
}

actor Bystander {
    home: Town;
    status: Alive;
    killable: true;
    stationary: true;
}

navmap {
    edge Town <-> Shrine when true;
}

action GetKeyFromNpc() {
    requires present(Questgiver) && !has_key && !ended;
    modifies has_key;
    has_key = true;
}

action CompleteAtShrine() {
    requires at(Shrine) && has_key && !ended;
    modifies quest_done, ended;
    quest_done = true;
    ended = true;
}

no_softlock BaseCompletable: AG (!ended => EF quest_done);
failsafe_completable MainFailsafe:
    goal (quest_done)
    unless (ended)
    adversary (Dead, Hostile)
    strike (anywhere)
    max_kills 1;
"#;

#[test]
fn failsafe_mutation_catches_spof_and_passes_once_fallback_added() {
    // Mutation A: unguarded Questgiver -> MUST fail in both explicit & symbolic, naming Questgiver
    // as SPOF (while Bystander is Safe), with independently replayed counterexample.
    let prog_bug = compile_src(UNGUARDED_QUEST_SPEC);

    let exp_bug = check_program_with_options(&prog_bug, CheckOptions::default());
    assert!(!exp_bug.overall_pass);
    let fs_exp = exp_bug
        .properties
        .iter()
        .find(|p| p.name == "MainFailsafe")
        .unwrap();
    assert_eq!(fs_exp.verdict, Verdict::Fail);
    assert!(fs_exp.trace_replayed, "SPOF counterexample must replay");
    assert!(
        fs_exp.detail.contains("Questgiver"),
        "detail must name Questgiver: {}",
        fs_exp.detail
    );

    let sym_bug = check_program_symbolic(&prog_bug, SymbolicConfig::default()).unwrap();
    assert!(!sym_bug.overall_pass);
    let fs_sym = sym_bug
        .properties
        .iter()
        .find(|p| p.name == "MainFailsafe")
        .unwrap();
    assert_eq!(fs_sym.verdict, Verdict::Fail);
    assert!(fs_sym.trace_replayed, "symbolic SPOF counterexample must replay");

    // Rich audit report confirms Questgiver == SPOF and Bystander == Safe in both engines.
    let audit_exp = audit_failsafes_explicit(&prog_bug, CheckOptions::default());
    let audit_sym = audit_failsafes_symbolic(&prog_bug, SymbolicConfig::default());
    assert!(!audit_exp.overall_pass);
    assert!(!audit_sym.overall_pass);
    assert_eq!(audit_exp.properties[0].spof_actors, vec!["Questgiver"]);
    assert_eq!(audit_exp.properties[0].safe_actors, vec!["Bystander"]);
    assert_eq!(audit_sym.properties[0].spof_actors, vec!["Questgiver"]);
    assert_eq!(audit_sym.properties[0].safe_actors, vec!["Bystander"]);

    // Mutation B: add corpse/fallback path covering both Dead & Hostile -> BOTH engines flip to Pass!
    let fixed_src = format!(
        "{UNGUARDED_QUEST_SPEC}\n\
action RecoverFallbackKey() {{\n\
    requires at(Questgiver.loc) && !alive(Questgiver) && !has_key && !ended;\n\
    modifies has_key;\n\
    has_key = true;\n\
}}\n"
    );
    let prog_fix = compile_src(&fixed_src);
    let exp_fix = check_program_with_options(&prog_fix, CheckOptions::default());
    assert!(exp_fix.overall_pass, "fixed explicit must pass: {exp_fix:#?}");
    let sym_fix = check_program_symbolic(&prog_fix, SymbolicConfig::default()).unwrap();
    assert!(sym_fix.overall_pass, "fixed symbolic must pass: {sym_fix:#?}");

    // Fail-closed truncation check (I-Failsafe1): tiny max_states must yield BoundedUnknown, NEVER Pass!
    let trunc_audit = audit_failsafes_explicit(
        &prog_fix,
        CheckOptions {
            max_states: 2,
            use_symmetry: false,
            use_por: false,
        },
    );
    assert!(!trunc_audit.overall_pass);
    assert_eq!(trunc_audit.properties[0].verdict, Verdict::BoundedUnknown);
    assert!(trunc_audit.properties[0]
        .findings
        .iter()
        .all(|f| f.status == FailsafeActorStatus::BoundedUnknown));
}

#[test]
fn failsafe_correlated_two_npc_spof_and_strike_mode_discriminator() {
    // Questgiver has a live stand-in Deputy, but NO corpse clue.
    // -> Passes `max_kills 1` (killing either alone leaves the other alive).
    // -> FAILS `max_kills 2` and `max_kills all` (killing BOTH softlocks the quest!).
    let correlated_src = r#"
region Hub;

state {
    loc: region = Hub;
    done: bool = false;
}

actor Questgiver { home: Hub; status: Alive; }
actor Deputy { home: Hub; status: Alive; }

action CompleteViaQuestgiver() {
    requires present(Questgiver) && !done;
    modifies done;
    done = true;
}

action CompleteViaDeputy() {
    requires !alive(Questgiver) && present(Deputy) && !done;
    modifies done;
    done = true;
}

failsafe_completable SingleSafe:
    goal (done)
    unless (done)
    adversary (Dead)
    max_kills 1;

failsafe_completable PairVulnerable:
    goal (done)
    unless (done)
    adversary (Dead)
    max_kills 2;
"#;
    let prog = compile_src(correlated_src);
    let exp = check_program_with_options(&prog, CheckOptions::default());
    let sym = check_program_symbolic(&prog, SymbolicConfig::default()).unwrap();

    for (label, props) in [("explicit", &exp.properties), ("symbolic", &sym.properties)] {
        let p1 = props.iter().find(|p| p.name == "SingleSafe").unwrap();
        let p2 = props.iter().find(|p| p.name == "PairVulnerable").unwrap();
        assert_eq!(p1.verdict, Verdict::Pass, "{label}: SingleSafe must pass");
        assert_eq!(p2.verdict, Verdict::Fail, "{label}: PairVulnerable must fail");
        assert!(p2.trace_replayed, "{label}: PairVulnerable CE must replay");
    }

    // `strike when_present` vs `strike anywhere` discriminator:
    // Hermit lives in Vault behind a gate that only opens once `has_pass` is true.
    // Once player enters Vault they can either talk to Hermit or kill Hermit; if Hermit dies
    // BEFORE the player ever gets `has_pass` (offscreen `strike anywhere`), the player cannot even
    // reach Vault because `GetPass` requires `alive(Hermit)`!
    // Under `strike when_present`, Hermit cannot be struck until player is ALREADY in Vault (has_pass==true),
    // where a Vault chest provides a fallback!
    let strike_src = r#"
region Camp, Vault;

state {
    loc: region = Camp;
    has_pass: bool = false;
    done: bool = false;
}

actor Hermit { home: Vault; status: Alive; stationary: true; }

navmap {
    edge Camp <-> Vault when has_pass;
}

action EarnPass() {
    requires at(Camp) && alive(Hermit) && !has_pass && !done;
    modifies has_pass;
    has_pass = true;
}

action TalkHermit() {
    requires present(Hermit) && !done;
    modifies done;
    done = true;
}

action LootVaultChest() {
    requires at(Vault) && !alive(Hermit) && !done;
    modifies done;
    done = true;
}

failsafe_completable OffscreenVulnerable:
    goal (done)
    unless (done)
    adversary (Dead)
    strike (anywhere)
    max_kills 1;

failsafe_completable EncounterSafe:
    goal (done)
    unless (done)
    adversary (Dead)
    strike (when_present)
    max_kills 1;
"#;
    let sprog = compile_src(strike_src);
    let sexp = check_program_with_options(&sprog, CheckOptions::default());
    let ssym = check_program_symbolic(&sprog, SymbolicConfig::default()).unwrap();
    for (label, props) in [("explicit", &sexp.properties), ("symbolic", &ssym.properties)] {
        let off = props.iter().find(|p| p.name == "OffscreenVulnerable").unwrap();
        let enc = props.iter().find(|p| p.name == "EncounterSafe").unwrap();
        assert_eq!(off.verdict, Verdict::Fail, "{label}: OffscreenVulnerable must fail");
        assert_eq!(enc.verdict, Verdict::Pass, "{label}: EncounterSafe must pass");
    }
}

#[test]
fn audit_failsafes_synthesizes_from_no_softlock_when_no_explicit_property() {
    // Spec has mortal actor + `no_softlock`, NO explicit `failsafe_completable`:
    // `audit_failsafes_explicit` and `audit_failsafes_symbolic` must automatically audit it!
    let src = r#"
region Square;
state { loc: region = Square; won: bool = false; }
actor Guide { home: Square; status: Alive; }
action AskGuide() {
    requires present(Guide) && !won;
    modifies won;
    won = true;
}
no_softlock CanWin: AG (!won => EF won);
"#;
    let prog = compile_src(src);
    let exp = audit_failsafes_explicit(&prog, CheckOptions::default());
    let sym = audit_failsafes_symbolic(&prog, SymbolicConfig::default());
    assert!(!exp.overall_pass);
    assert!(!sym.overall_pass);
    assert!(exp.properties[0].synthesized_from_no_softlock);
    assert_eq!(exp.properties[0].spof_actors, vec!["Guide"]);
    assert_eq!(sym.properties[0].spof_actors, vec!["Guide"]);
}

// ===========================================================================
// 3. Companion Interjections: Zero-State-Cost (I-Interject1) & Exact Audits (I-Interject2)
// ===========================================================================

#[test]
fn companion_interjections_zero_state_cost_priority_once_and_audits() {
    let base_src = r#"
region Camp, Hall;

state {
    loc: region = Camp;
    betrayed: bool = false;
    sealed: bool = false;
}

actor Vespera {
    home: Camp;
    status: Alive;
    companion: true;
    in_party: true;
}

actor Corvus {
    home: Camp;
    status: Alive;
    companion: true;
    in_party: true;
}

tag BetrayedTag = betrayed;
tag NeverTrueTag = betrayed && !betrayed;

navmap {
    edge Camp <-> Hall when true;
}

action Betray() {
    requires at(Camp) && !betrayed && !sealed;
    modifies betrayed;
    betrayed = true;
}

title: CouncilScene
location: Hall
requires: !sealed
modifies: sealed
---
Lord: Let the vote commence. #line:lord_vote
<<set sealed = true>>
===

invariant Sound: true;
"#;

    let with_interjections_src = r#"
region Camp, Hall;

state {
    loc: region = Camp;
    betrayed: bool = false;
    sealed: bool = false;
}

actor Vespera {
    home: Camp;
    status: Alive;
    companion: true;
    in_party: true;
}

actor Corvus {
    home: Camp;
    status: Alive;
    companion: true;
    in_party: true;
}

tag BetrayedTag = betrayed;
tag NeverTrueTag = betrayed && !betrayed;

navmap {
    edge Camp <-> Hall when true;
}

action Betray() {
    requires at(Camp) && !betrayed && !sealed;
    modifies betrayed;
    betrayed = true;
}

title: CouncilScene
location: Hall
requires: !sealed
modifies: sealed
---
Lord: Let the vote commence. #line:lord_vote
<<interject Vespera when BetrayedTag>>
    Vespera: You broke your word before walking in here. #line:vp_betrayed
    <<emit CompanionReact("Vespera", "betrayed")>>
<<endinterject>>
<<interject Corvus when NeverTrueTag>>
    Corvus: This interjection should be proven dead! #line:corvus_dead
<<endinterject>>
<<interject_slot PriorityBanter max 1>>
<<set sealed = true>>
===

interject: Vespera
at: PriorityBanter
when: BetrayedTag
---
Vespera: Priority slot: Vespera wins when betrayed. #line:slot_vp
===

interject: Corvus
at: PriorityBanter
---
Corvus: Priority slot: Corvus speaks only when Vespera did not. #line:slot_corvus
===

invariant Sound: true;
"#;

    let base_prog = compile_src(base_src);
    let ij_prog = compile_src(with_interjections_src);

    // Hard-Core Invariant I-Interject1: ZERO state vars, ZERO once bits, ZERO extra states!
    assert_eq!(base_prog.vars.len(), ij_prog.vars.len());
    assert_eq!(base_prog.once_choice_count, ij_prog.once_choice_count);

    let exp_base = check_program_with_options(
        &base_prog,
        CheckOptions {
            max_states: 10_000,
            use_symmetry: false,
            use_por: false,
        },
    );
    let exp_ij = check_program_with_options(
        &ij_prog,
        CheckOptions {
            max_states: 10_000,
            use_symmetry: false,
            use_por: false,
        },
    );
    assert_eq!(
        exp_base.states_explored, exp_ij.states_explored,
        "non-once interjections MUST add 0 explicit reachable states (I-Interject1)"
    );
    let sym_base = check_program_symbolic(&base_prog, SymbolicConfig::default()).unwrap();
    let sym_ij = check_program_symbolic(&ij_prog, SymbolicConfig::default()).unwrap();
    assert_eq!(sym_base.state_bits, sym_ij.state_bits);
    assert_eq!(sym_base.reachable_states_exact, sym_ij.reachable_states_exact);

    // Explicit ↔ Symbolic parity on dead companion interjection!
    assert_eq!(
        exp_ij.unreachable_interjections,
        vec!["CouncilScene :: Corvus".to_string()]
    );
    assert_eq!(
        sym_ij.unreachable_interjections,
        exp_ij.unreachable_interjections
    );

    // `jaquay tags` surfaces companion interjection reactions for `BetrayedTag`!
    let tags_rep = audit_tags(&ij_prog, TagsConfig::default()).unwrap();
    let betrayed_tag = tags_rep
        .tags
        .iter()
        .find(|t| t.name == "BetrayedTag")
        .unwrap();
    assert!(!betrayed_tag.zero_reactions);
    assert!(
        betrayed_tag.reacting_interjections.iter().any(|r| {
            r.actor == "Vespera"
                && r.node == "CouncilScene"
                && r.kind == TagReactionKind::Direct
                && r.reachable
        }),
        "Vespera's direct interjection on BetrayedTag must appear: {:?}",
        betrayed_tag.reacting_interjections
    );

    // `jaquay stats` computes exact SIVI bounds `0 <= L_min <= P_min <= P_policy <= P_max <= U_max <= 1`
    let stats_rep =
        analyze_program_stats(&ij_prog, StatsConfig::default(), None, None, &[]).unwrap();
    assert_eq!(stats_rep.interjection_masses.len(), 4);
    for ij in &stats_rep.interjection_masses {
        assert!(ij.mdp_min_hit_prob.lo <= ij.policy_hit_prob.hi + 1e-7);
        assert!(ij.policy_hit_prob.lo <= ij.mdp_max_hit_prob.hi + 1e-7);
    }
    let dead_corvus = &stats_rep.interjection_masses[1];
    assert!(dead_corvus.dead);
    assert_eq!(dead_corvus.mdp_max_hit_prob.hi, 0.0);

    let sh_inline = &stats_rep.interjection_masses[0];
    assert!(!sh_inline.dead);
    assert!(sh_inline.policy_hit_prob.mid() > 0.0);
    assert!((sh_inline.mdp_max_hit_prob.mid() - 1.0).abs() < 1e-6);

    // `jaquay blindspots` flags the dead Corvus interjection first.
    let bs_rep = audit_blindspots(&ij_prog, BlindspotConfig::default(), None, None).unwrap();
    assert_eq!(bs_rep.interjection_blindspots.len(), 4);
    assert!(bs_rep.interjection_blindspots[0].dead);
    assert_eq!(bs_rep.interjection_blindspots[0].actor, "Corvus");

    // Operational semantics check: verify `max 1` priority slot fires ONLY Vespera when betrayed!
    let s0 = ij_prog.initial_state();
    let s1 = step_all_enabled(&ij_prog, &s0)
        .into_iter()
        .find(|s| matches!(s.label, TransitionLabel::Action { action_id: 0, .. }))
        .expect("Betray action enabled")
        .next_state;
    let s2 = step_all_enabled(&ij_prog, &s1)
        .into_iter()
        .find(|s| matches!(s.label, TransitionLabel::Move { to: 1, .. }))
        .expect("Move to Hall enabled")
        .next_state;
    let council_step = step_all_enabled(&ij_prog, &s2)
        .into_iter()
        .find(|s| matches!(s.label, TransitionLabel::EnterDialogue { node_id: 0, .. }))
        .expect("Enter CouncilScene enabled");
    let lines: Vec<String> = council_step
        .dialogue_lines
        .iter()
        .map(|l| l.text.clone())
        .collect();
    assert!(lines.iter().any(|t| t.contains("Vespera wins when betrayed")));
    assert!(
        !lines
            .iter()
            .any(|t| t.contains("Corvus speaks only when Vespera did not")),
        "max 1 priority slot must suppress lower-priority Corvus when Vespera fired: {lines:?}"
    );
}

#[test]
fn companion_interjection_once_fires_exactly_once_explicit_symbolic_and_runtime() {
    let src = r#"
region Camp;
state { loc: region = Camp; visits: int[0..2] = 0; }
actor Vespera { home: Camp; status: Alive; companion: true; in_party: true; }

title: Chat
location: Camp
requires: visits < 2
modifies: visits
---
<<interject Vespera once>>
    Vespera: First-time remark only. #line:vp_once
    <<emit OnceFired>>
<<endinterject>>
<<set visits += 1>>
===

invariant Bound: visits <= 2;
"#;
    let prog = compile_src(src);
    assert_eq!(prog.once_choice_count, 1);

    // Explicit ↔ Symbolic parity
    let exp = check_program_with_options(
        &prog,
        CheckOptions {
            max_states: 1000,
            use_symmetry: false,
            use_por: false,
        },
    );
    let sym = check_program_symbolic(&prog, SymbolicConfig::default()).unwrap();
    assert!(exp.overall_pass && sym.overall_pass);
    assert_eq!(sym.reachable_states_exact, Some(exp.states_explored as u128));
    assert!(exp.unreachable_interjections.is_empty());
    assert!(sym.unreachable_interjections.is_empty());

    // Canonical operational semantics: fires on 1st entry, skipped on 2nd entry!
    let s0 = prog.initial_state();
    let step1 = step_all_enabled(&prog, &s0)
        .into_iter()
        .find(|s| matches!(s.label, TransitionLabel::EnterDialogue { node_id: 0, .. }))
        .expect("1st Chat entry");
    assert_eq!(step1.dialogue_lines.len(), 1);
    assert_eq!(step1.emitted_events, vec!["OnceFired"]);
    let step2 = step_all_enabled(&prog, &step1.next_state)
        .into_iter()
        .find(|s| matches!(s.label, TransitionLabel::EnterDialogue { node_id: 0, .. }))
        .expect("2nd Chat entry");
    assert!(
        step2.dialogue_lines.is_empty(),
        "once interjection must not fire on 2nd visit"
    );
    assert!(step2.emitted_events.is_empty());
}

// ===========================================================================
// 4. Negative compile-time purity, frame, and validation tests
// ===========================================================================

#[test]
fn negative_compile_time_checks_for_actors_failsafes_and_interjections() {
    let bad_specs = [
        // 1. State mutation inside <<interject>>
        (
            "interject_set",
            r#"
region Camp;
state { loc: region = Camp; flag: bool = false; }
actor Shadow { home: Camp; companion: true; in_party: true; }
title: Scene
location: Camp
modifies: flag
---
<<interject Shadow>>
    <<set flag = true>>
<<endinterject>>
===
"#,
        ),
        // 2. Action call inside <<interject>>
        (
            "interject_do",
            r#"
region Camp;
state { loc: region = Camp; flag: bool = false; }
actor Shadow { home: Camp; companion: true; in_party: true; }
action Flip() { modifies flag; flag = true; }
title: Scene
location: Camp
modifies: flag
---
<<interject Shadow>>
    <<do Flip>>
<<endinterject>>
===
"#,
        ),
        // 3. Stateful `once` interjection inside `ambient` node
        (
            "ambient_once_interject",
            r#"
region Camp;
state { loc: region = Camp; }
actor Shadow { home: Camp; companion: true; in_party: true; }
ambient title: Bark
location: Camp
---
<<interject Shadow once>>
    Shadow: Quiet here.
<<endinterject>>
===
"#,
        ),
        // 4. Dead companion initialized `in_party: true` (violates I-Actor2)
        (
            "dead_in_party_init",
            r#"
region Camp;
state { loc: region = Camp; }
actor Shadow { home: Camp; status: Dead; companion: true; in_party: true; }
"#,
        ),
        // 5. Recruiting a non-companion actor
        (
            "recruit_non_companion",
            r#"
region Camp;
state { loc: region = Camp; }
actor Shadow { home: Camp; companion: true; }
actor King { home: Camp; companion: false; }
action BadRecruit() { modifies party; recruit(King); }
"#,
        ),
        // 6. Moving a stationary actor
        (
            "move_stationary",
            r#"
region A, B;
state { loc: region = A; }
actor Statue { home: A; stationary: true; }
action BadMove() { modifies Statue; move_actor(Statue, B); }
"#,
        ),
        // 7. Top-level interject targeting an undeclared slot
        (
            "unknown_interject_slot",
            r#"
region Camp;
state { loc: region = Camp; }
actor Shadow { home: Camp; companion: true; in_party: true; }
interject: Shadow
at: MissingSlot
---
Shadow: Hello?
===
"#,
        ),
        // 8. failsafe_completable with Alive adversary status
        (
            "failsafe_alive_adversary",
            r#"
region Camp;
state { loc: region = Camp; done: bool = false; }
actor Guide { home: Camp; }
failsafe_completable Bad: goal (done) adversary (Alive);
"#,
        ),
    ];

    for (label, src) in bad_specs {
        let parsed = parse_program(src);
        let failed = match parsed {
            Err(_) => true,
            Ok(ast) => compile_program(&ast).is_err(),
        };
        assert!(
            failed,
            "negative case '{label}' MUST be rejected at parse or compile time!"
        );
    }
}
