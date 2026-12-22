//! Severe verification tests for Issue #6 (`HostStateOracle`, combined DST fuzzer, and
//! delta-debugging trace shrinker):
//! 1. Bit-determinism: identical seeds yield identical reports, findings, shrunk traces, and witnesses.
//! 2. Interleaved `.jaq` + host bug discovery: catches a coupled invariant bug that requires BOTH
//!    a `.jaq` event/state transition AND a host-side card/economy action, plus a `.jaq` invariant
//!    violation, plus `SOMETIMES` host witnesses, with `trace_replayed == true`.
//! 3. Delta-debugging trace shrinker strips adversarial noise padding down to a minimal replayable
//!    interleaved counterexample without swapping the target failure.
//! 4. `NoOpOracle` runs cleanly on standalone `.jaq` specs.

use jaquay_checker::{
    CombinedStep, FuzzConfig, HostStateOracle, HostViolation, NoOpOracle, Verdict,
    fuzz_program_with_oracle, replay_combined_trace, shrink_combined_trace,
};
use jaquay_ir::{CompiledProgram, StepOutput, TransitionLabel, Value, WorldState, compile_program};
use jaquay_lang::parse_program;

const RPG_SPEC: &str = r#"
region Camp, Ruins, Sanctum;

state {
    loc: region = Camp;
    cursed: bool = false;
    sigils: int[0..3] = 0;
    noise: int[0..5] = 0;
}

navmap {
    edge Camp <-> Ruins when true;
    edge Ruins <-> Sanctum when sigils >= 1;
}

action GatherSigil() {
    requires at(Ruins);
    requires sigils < 3;
    modifies sigils;
    sigils += 1;
    emit SigilFound;
}

action TouchAltar() {
    requires at(Sanctum);
    requires !cursed;
    modifies cursed;
    cursed = true;
    emit AltarCursed;
}

action IdleChatter() {
    requires noise < 5;
    modifies noise;
    noise += 1;
}

invariant SigilsBounded: sigils <= 2;
"#;

#[derive(Debug, Clone, PartialEq, Eq)]
struct EconomyDeckHost {
    morale: i32,
    gold: i32,
    reckless_buff: bool,
    altar_seen: bool,
}

#[derive(Debug, Clone, PartialEq, Eq)]
enum HostAct {
    PlayRecklessCard,
    BuyTonic,
    RestAtCamp,
}

struct RpgOracle;

impl HostStateOracle for RpgOracle {
    type HostState = EconomyDeckHost;
    type HostAction = HostAct;

    fn initial_state(&self, _prog: &CompiledProgram, _world: &WorldState) -> EconomyDeckHost {
        EconomyDeckHost {
            morale: 3,
            gold: 2,
            reckless_buff: false,
            altar_seen: false,
        }
    }

    fn enabled_actions(
        &self,
        _prog: &CompiledProgram,
        world: &WorldState,
        host: &EconomyDeckHost,
    ) -> Vec<HostAct> {
        let mut acts = Vec::new();
        if !host.reckless_buff {
            acts.push(HostAct::PlayRecklessCard);
        }
        if host.gold >= 2 && host.morale < 3 {
            acts.push(HostAct::BuyTonic);
        }
        // Rest is only legal at Camp (region 0)
        if world.vars[0] == Value::Region(0) && host.morale < 3 {
            acts.push(HostAct::RestAtCamp);
        }
        acts
    }

    fn apply_host_action(
        &self,
        _prog: &CompiledProgram,
        world: &WorldState,
        host: &mut EconomyDeckHost,
        action: &HostAct,
    ) -> Result<(), String> {
        match action {
            HostAct::PlayRecklessCard => {
                if host.reckless_buff {
                    return Err("already active".into());
                }
                host.reckless_buff = true;
                // Coupled bug: playing RecklessCard AFTER touching the cursed Sanctum altar
                // drains 4 morale -> morale drops below 0!
                if host.altar_seen {
                    host.morale -= 4;
                }
                Ok(())
            }
            HostAct::BuyTonic => {
                if host.gold < 2 || host.morale >= 3 {
                    return Err("cannot buy tonic".into());
                }
                host.gold -= 2;
                host.morale = (host.morale + 2).min(3);
                Ok(())
            }
            HostAct::RestAtCamp => {
                if world.vars[0] != Value::Region(0) || host.morale >= 3 {
                    return Err("not at camp".into());
                }
                host.morale = 3;
                Ok(())
            }
        }
    }

    fn on_jaq_step(
        &self,
        _prog: &CompiledProgram,
        _pre_world: &WorldState,
        step: &StepOutput,
        host: &mut EconomyDeckHost,
    ) {
        for ev in &step.emitted_events {
            match ev.as_str() {
                "SigilFound" => host.gold += 1,
                "AltarCursed" => {
                    host.altar_seen = true;
                    // Also fails if RecklessCard was ALREADY active before touching the altar!
                    host.morale -= if host.reckless_buff { 4 } else { 1 };
                }
                _ => {}
            }
        }
    }

    fn check_invariants(
        &self,
        _prog: &CompiledProgram,
        _world: &WorldState,
        host: &EconomyDeckHost,
    ) -> Vec<HostViolation> {
        let mut out = Vec::new();
        if host.morale < 0 {
            out.push(HostViolation {
                name: "MoraleNonNegative".into(),
                detail: format!(
                    "morale collapsed to {} (reckless_buff={}, altar_seen={})",
                    host.morale, host.reckless_buff, host.altar_seen
                ),
            });
        }
        out
    }

    fn check_witnesses(
        &self,
        _prog: &CompiledProgram,
        _world: &WorldState,
        host: &EconomyDeckHost,
    ) -> Vec<String> {
        let mut w = Vec::new();
        if host.altar_seen {
            w.push("ReachedAltar".into());
        }
        if host.gold >= 4 {
            w.push("WealthyExplorer".into());
        }
        w
    }

    fn novelty_key(
        &self,
        _prog: &CompiledProgram,
        _world: &WorldState,
        host: &EconomyDeckHost,
    ) -> u64 {
        ((host.morale.max(-1) + 1) as u64)
            | ((host.reckless_buff as u64) << 8)
            | ((host.altar_seen as u64) << 9)
            | ((host.gold.min(5) as u64) << 12)
    }

    fn format_state(&self, host: &EconomyDeckHost) -> String {
        format!(
            "morale={}, gold={}, reckless={}, altar={}",
            host.morale, host.gold, host.reckless_buff, host.altar_seen
        )
    }
}

#[test]
fn host_state_oracle_is_bit_deterministic_and_catches_interleaved_and_jaq_bugs() {
    let prog = compile_program(&parse_program(RPG_SPEC).unwrap()).unwrap();
    let cfg = FuzzConfig {
        max_steps: 4_000,
        max_restarts: 80,
        max_depth: 40,
        seed: 0xDEAD_BEEF_CAFE_1234,
        ..FuzzConfig::default()
    };

    let rep1 = fuzz_program_with_oracle(&prog, cfg, &RpgOracle);
    let rep2 = fuzz_program_with_oracle(&prog, cfg, &RpgOracle);

    // 1. Bit-determinism across runs
    assert_eq!(rep1.steps_executed, rep2.steps_executed);
    assert_eq!(rep1.restarts_executed, rep2.restarts_executed);
    assert_eq!(rep1.unique_buckets_seen, rep2.unique_buckets_seen);
    assert_eq!(rep1.host_findings.len(), rep2.host_findings.len());
    assert_eq!(rep1.jaq_findings.len(), rep2.jaq_findings.len());
    assert_eq!(rep1.witnesses_reached, rep2.witnesses_reached);

    // 2. Host coupled invariant `MoraleNonNegative` MUST be caught, shrunk, and independently replayed!
    let morale_bug = rep1
        .host_findings
        .iter()
        .find(|f| f.report.name == "MoraleNonNegative")
        .expect("must catch coupled host+jaq MoraleNonNegative bug");
    assert_eq!(morale_bug.report.verdict, Verdict::Fail);
    assert!(morale_bug.report.trace_replayed);
    assert!(
        morale_bug.trace.len() <= 5,
        "shrunk trace should be minimal (<= 5 steps: Move Camp->Ruins, GatherSigil, Move Ruins->Sanctum, TouchAltar, PlayRecklessCard), got {}: {:?}",
        morale_bug.trace.len(),
        morale_bug.trace
    );
    let replayed = replay_combined_trace(&prog, &RpgOracle, &morale_bug.trace)
        .expect("shrunk host finding trace must replay cleanly");
    assert!(replayed.host.morale < 0);

    // 3. `.jaq` invariant `SigilsBounded` MUST also be caught and shrunk to 4 steps!
    let sigil_bug = rep1
        .jaq_findings
        .iter()
        .find(|f| f.report.name == "SigilsBounded")
        .expect("must catch .jaq SigilsBounded violation");
    assert!(sigil_bug.report.trace_replayed);
    assert_eq!(
        sigil_bug.trace.len(),
        4,
        "minimal trace for sigils == 3 is Move(Camp->Ruins) + 3x GatherSigil: {:?}",
        sigil_bug.trace
    );
    let replayed_jaq = replay_combined_trace(&prog, &RpgOracle, &sigil_bug.trace).unwrap();
    assert_eq!(replayed_jaq.world.vars[2], Value::Int(3));

    // 4. `SOMETIMES` witnesses MUST be recorded with valid replayable traces
    assert!(rep1.witnesses_reached.contains_key("ReachedAltar"));
    assert!(rep1.witnesses_reached.contains_key("WealthyExplorer"));
    for (tag, wtrace) in &rep1.witnesses_reached {
        let r = replay_combined_trace(&prog, &RpgOracle, wtrace)
            .unwrap_or_else(|e| panic!("witness {tag} trace failed replay: {e}"));
        assert!(RpgOracle.check_witnesses(&prog, &r.world, &r.host).contains(tag));
    }
}

#[test]
fn shrink_combined_trace_strips_adversarial_noise_down_to_minimal_counterexample() {
    let prog = compile_program(&parse_program(RPG_SPEC).unwrap()).unwrap();
    let idle = CombinedStep::Jaq(TransitionLabel::Action {
        action_id: 2, // IdleChatter
        branch: None,
        args: Vec::new(),
        picks: Vec::new(),
    });
    let gather = CombinedStep::Jaq(TransitionLabel::Action {
        action_id: 0, // GatherSigil
        branch: None,
        args: Vec::new(),
        picks: Vec::new(),
    });
    let touch = CombinedStep::Jaq(TransitionLabel::Action {
        action_id: 1, // TouchAltar
        branch: None,
        args: Vec::new(),
        picks: Vec::new(),
    });

    // Construct a 15-step noisy trace containing irrelevant moves, idle chatter, and trailing noise
    let noisy = vec![
        idle.clone(),
        idle.clone(),
        CombinedStep::Jaq(TransitionLabel::Move { from: 0, to: 1 }),
        CombinedStep::Jaq(TransitionLabel::Move { from: 1, to: 0 }),
        CombinedStep::Jaq(TransitionLabel::Move { from: 0, to: 1 }),
        idle.clone(),
        gather.clone(),
        CombinedStep::Jaq(TransitionLabel::Move { from: 1, to: 2 }),
        idle.clone(),
        touch,
        CombinedStep::Host(HostAct::PlayRecklessCard),
        CombinedStep::Jaq(TransitionLabel::Move { from: 2, to: 1 }),
        CombinedStep::Jaq(TransitionLabel::Move { from: 1, to: 0 }),
        idle,
    ];
    let orig = replay_combined_trace(&prog, &RpgOracle, &noisy).expect("noisy trace valid");
    assert!(orig.host.morale < 0);

    let shrunk = shrink_combined_trace(&prog, &RpgOracle, &noisy, |res, _| {
        res.violation.is_none()
            && RpgOracle
                .check_invariants(&prog, &res.world, &res.host)
                .iter()
                .any(|v| v.name == "MoraleNonNegative")
    });
    assert_eq!(
        shrunk.len(),
        5,
        "ddmin must strip all 9 noise steps leaving exact 5-step minimal bug: {shrunk:?}"
    );
    let rep = replay_combined_trace(&prog, &RpgOracle, &shrunk).expect("shrunk replays");
    assert!(rep.host.morale < 0);
}

#[test]
fn noop_oracle_works_cleanly_on_standalone_jaq_specs() {
    let prog = compile_program(&parse_program(RPG_SPEC).unwrap()).unwrap();
    let rep = fuzz_program_with_oracle(
        &prog,
        FuzzConfig {
            max_steps: 2_000,
            max_restarts: 40,
            max_depth: 25,
            seed: 7,
            ..FuzzConfig::default()
        },
        &NoOpOracle,
    );
    assert!(rep.host_findings.is_empty());
    assert!(rep.jaq_findings.iter().any(|f| f.report.name == "SigilsBounded"));
}
