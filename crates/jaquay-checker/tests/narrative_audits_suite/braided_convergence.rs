use jaquay_checker::{
    CheckConfig, SymbolicConfig, Verdict, check_program, check_program_symbolic,
};
use jaquay_ir::compile_program;
use jaquay_lang::parse_program;

#[test]
fn illusion_of_choice_bug_fails_in_explicit_and_symbolic() {
    let src = r#"
region Plaza, Council;
enum Choice { None, Guild, Rebels }
enum Event { Pending, GenericSpeech }
enum Ally { Nobody, GuildAlly, RebelAlly }

state {
    location: region = Plaza;
    choice: Choice = None;
    council_done: bool = false;
    council_event: Event = Pending;
    ally_side: Ally = Nobody;
}

navmap {
    edge Plaza <-> Council when choice != None;
}

action PickGuild() {
    requires location == Plaza && choice == None;
    modifies choice;
    choice = Guild;
}

action PickRebels() {
    requires location == Plaza && choice == None;
    modifies choice;
    choice = Rebels;
}

// BUG: Illusion of choice — both Guild and Rebels produce the exact same event and ally!
title: CouncilScene
location: Council
requires: !council_done
modifies: council_done, council_event, ally_side
---
Herald: "Regardless of your banner, the council gives the exact same speech."
<<set council_event = GenericSpeech>>
<<set ally_side = Nobody>>
<<set council_done = true>>
===

meaningful_choice FactionMatters:
    choice == Guild vs choice == Rebels
    at council_done
    differ_on (council_event, ally_side);
"#;
    let prog = compile_program(&parse_program(src).unwrap()).unwrap();

    let exp = check_program(&prog, CheckConfig { max_states: 20_000 });
    assert!(!exp.overall_pass);
    let prop = exp.properties.iter().find(|p| p.name == "FactionMatters").unwrap();
    assert_eq!(prop.verdict, Verdict::Fail);
    assert!(prop.detail.contains("illusion of choice"), "{}", prop.detail);
    assert!(prop.trace_replayed);

    let sym = check_program_symbolic(&prog, SymbolicConfig::default()).unwrap();
    assert!(!sym.overall_pass);
    let sprop = sym.properties.iter().find(|p| p.name == "FactionMatters").unwrap();
    assert_eq!(sprop.verdict, Verdict::Fail);
    assert!(sprop.detail.contains("illusion of choice"), "{}", sprop.detail);
    assert!(sprop.trace_replayed);
}

#[test]
fn braided_jaquays_council_passes_strict_divergence_and_reaction_coverage_in_both_backends() {
    let src = r#"
region Hub, Sanctum, Council;
enum Faction { Neutral, Guild, Rebels }
enum Relic { Unclaimed, Returned, Stolen }
enum CouncilEvent {
    Pending,
    GuildCoronation,
    GuildTribunal,
    GuildSiege,
    RebelAccord,
    RebelUprising,
    RebelCoup,
}
enum AllySide { Nobody, CrownGuild, FreeRebels, RogueOutlaw }

state {
    location: region = Hub;
    faction: Faction = Neutral;
    relic: Relic = Unclaimed;
    warden_spared: bool = true;
    council_done: bool = false;
    council_event: CouncilEvent = Pending;
    ally_side: AllySide = Nobody;
    war_erupted: bool = false;
}

navmap {
    edge Hub <-> Sanctum when faction != Neutral;
    edge Hub <-> Council when faction != Neutral && relic != Unclaimed;
}

action PledgeGuild() {
    requires location == Hub && faction == Neutral;
    modifies faction;
    faction = Guild;
}

action PledgeRebels() {
    requires location == Hub && faction == Neutral;
    modifies faction;
    faction = Rebels;
}

action SpareAndReturnRelic() {
    requires location == Sanctum && relic == Unclaimed;
    modifies relic;
    relic = Returned;
}

action SlayWardenAndReturn() {
    requires location == Sanctum && relic == Unclaimed && warden_spared;
    modifies warden_spared, relic;
    warden_spared = false;
    relic = Returned;
}

action StealRelicInShadow() {
    requires location == Sanctum && relic == Unclaimed;
    modifies relic, warden_spared;
    relic = Stolen;
    warden_spared = false;
}

title: CouncilSummit
location: Council
requires: !council_done
modifies: council_done, council_event, ally_side, war_erupted
---
<<match (faction, relic, warden_spared) exhaustive_reachable>>
<<case (Guild, Returned, true)>>
    <<set council_event = GuildCoronation>>
    <<set ally_side = CrownGuild>>
    <<set war_erupted = false>>
<<case (Guild, Returned, false)>>
    <<set council_event = GuildTribunal>>
    <<set ally_side = CrownGuild>>
    <<set war_erupted = true>>
<<case (Guild, Stolen, false)>>
    <<set council_event = GuildSiege>>
    <<set ally_side = RogueOutlaw>>
    <<set war_erupted = true>>
<<case (Rebels, Returned, true)>>
    <<set council_event = RebelAccord>>
    <<set ally_side = FreeRebels>>
    <<set war_erupted = false>>
<<case (Rebels, Returned, false)>>
    <<set council_event = RebelUprising>>
    <<set ally_side = FreeRebels>>
    <<set war_erupted = true>>
<<case (Rebels, Stolen, false)>>
    <<set council_event = RebelCoup>>
    <<set ally_side = RogueOutlaw>>
    <<set war_erupted = true>>
<<endmatch>>
<<set council_done = true>>
===

meaningful_choice FactionReshapesSummit:
    faction == Guild vs faction == Rebels
    at council_done
    strictly_differ_on (council_event, ally_side);

meaningful_choice MercyReshapesPeace:
    warden_spared vs !warden_spared
    at council_done
    strictly_differ_on (war_erupted);

reaction_coverage SixBraidedOutcomes:
    at council_done
    over (council_event, ally_side, war_erupted)
    min_distinct 6;

no_softlock AlwaysReachesSummit: AG (EF council_done);
"#;
    let prog = compile_program(&parse_program(src).unwrap()).unwrap();

    let exp = check_program(&prog, CheckConfig { max_states: 50_000 });
    assert!(
        exp.overall_pass,
        "explicit failed: {:#?}\n{:#?}",
        exp.runtime_errors, exp.properties
    );
    assert!(exp.unreachable_match_arms.is_empty());
    assert_eq!(exp.convergence_audits.len(), 3);

    let sym = check_program_symbolic(&prog, SymbolicConfig::default()).unwrap();
    assert!(
        sym.overall_pass,
        "symbolic failed: {:#?}\n{:#?}",
        sym.runtime_errors, sym.properties
    );
    assert_eq!(sym.reachable_states_exact, Some(exp.states_explored as u128));
    assert_eq!(sym.convergence_audits.len(), 3);

    // Verify exact bit-for-bit outcome audit parity + kernel replay on every single outcome!
    for (ea, sa) in exp.convergence_audits.iter().zip(sym.convergence_audits.iter()) {
        assert_eq!(ea.property_name, sa.property_name);
        assert_eq!(ea.distinct_outcomes, sa.distinct_outcomes);
        let et: Vec<&Vec<String>> = ea.outcomes.iter().map(|o| &o.tuple).collect();
        let st: Vec<&Vec<String>> = sa.outcomes.iter().map(|o| &o.tuple).collect();
        assert_eq!(et, st, "audit tuples differ for {}", ea.property_name);
        for o in ea.outcomes.iter().chain(sa.outcomes.iter()) {
            assert!(o.trace_replayed, "witness failed replay for {:?}", o.tuple);
        }
    }
    assert_eq!(exp.convergence_audits[2].distinct_outcomes, 6);
}

#[test]
fn strict_vs_nonstrict_overlap_and_coverage_threshold_failure() {
    let src = r#"
region R;
enum Branch { None, A, B }
enum End { Pending, SharedFail, WinA, WinB }

state {
    location: region = R;
    branch: Branch = None;
    done: bool = false;
    ending: End = Pending;
}

action PickA() { requires branch == None; modifies branch; branch = A; }
action PickB() { requires branch == None; modifies branch; branch = B; }

action Resolve() {
    requires branch != None && !done;
    modifies done, ending;
    nondet {
        Good => {
            if branch == A { ending = WinA; } else { ending = WinB; }
            done = true;
        },
        Bad => {
            ending = SharedFail;
            done = true;
        },
    }
}

meaningful_choice NonStrictPasses:
    branch == A vs branch == B at done differ_on (ending);

meaningful_choice StrictCatchesOverlap:
    branch == A vs branch == B at done strictly_differ_on (ending);

reaction_coverage ThresholdTooHigh:
    at done over (ending) min_distinct 4;
"#;
    let prog = compile_program(&parse_program(src).unwrap()).unwrap();

    let exp = check_program(&prog, CheckConfig { max_states: 10_000 });
    let sym = check_program_symbolic(&prog, SymbolicConfig::default()).unwrap();

    for (name, want) in [
        ("NonStrictPasses", Verdict::Pass),
        ("StrictCatchesOverlap", Verdict::Fail),
        ("ThresholdTooHigh", Verdict::Fail),
    ] {
        let ep = exp.properties.iter().find(|p| p.name == name).unwrap();
        let sp = sym.properties.iter().find(|p| p.name == name).unwrap();
        assert_eq!(ep.verdict, want, "explicit {name}: {}", ep.detail);
        assert_eq!(sp.verdict, want, "symbolic {name}: {}", sp.detail);
        assert!(ep.trace_replayed, "explicit {name} trace not replayed");
        assert!(sp.trace_replayed, "symbolic {name} trace not replayed");
    }
}
