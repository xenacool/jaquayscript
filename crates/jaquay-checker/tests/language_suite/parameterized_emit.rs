use jaquay_checker::{CheckConfig, SymbolicConfig, check_program, check_program_symbolic};
use jaquay_ir::{EffectArg, EmittedEffect, compile_program, step_all_enabled};
use jaquay_lang::parse_program;

#[test]
fn parameterized_emit_evaluates_string_and_typed_args_with_zero_state_cost() {
    let base_src = r#"
region Dockyard;
enum Faction { Guild, Syndicate }

state {
    location: region = Dockyard;
    faction: Faction = Guild;
    bonus: int[0..3] = 2;
    claimed: bool = false;
}

action ClaimBounty() {
    requires !claimed;
    modifies claimed;
    claimed = true;
}

title: Quartermaster
location: Dockyard
requires: claimed
---
QM: "Take your gear."
-> Accept saber
    QM: "Forged in the drydock."
===

reachable Claimed: claimed;
"#;

    let emit_src = r#"
region Dockyard;
enum Faction { Guild, Syndicate }

state {
    location: region = Dockyard;
    faction: Faction = Guild;
    bonus: int[0..3] = 2;
    claimed: bool = false;
}

action ClaimBounty() {
    requires !claimed;
    modifies claimed;
    claimed = true;
    emit BountyPaid;
    emit GrantReward("scrip", 100 + bonus * 50, faction, location, claimed);
}

title: Quartermaster
location: Dockyard
requires: claimed
---
QM: "Take your gear."
<<emit PlayCutscene("qm_intro")>>
-> Accept saber
    <<emit AcceptBenefactorArm("dockyard_boarding_saber")>>
    <<emit UnlockApparatus("tether", bonus + 1)>>
    QM: "Forged in the drydock."
===

reachable Claimed: claimed;
"#;

    let base_prog = compile_program(&parse_program(base_src).unwrap()).unwrap();
    let emit_prog = compile_program(&parse_program(emit_src).unwrap()).unwrap();

    // 1. Zero state-space cost in BOTH explicit BFS and symbolic ROBBD!
    let base_exp = check_program(&base_prog, CheckConfig::default());
    let emit_exp = check_program(&emit_prog, CheckConfig::default());
    assert!(emit_exp.overall_pass);
    assert_eq!(base_exp.states_explored, emit_exp.states_explored);

    let base_sym = check_program_symbolic(&base_prog, SymbolicConfig::default()).unwrap();
    let emit_sym = check_program_symbolic(&emit_prog, SymbolicConfig::default()).unwrap();
    assert!(emit_sym.overall_pass);
    assert_eq!(base_sym.state_bits, emit_sym.state_bits);
    assert_eq!(base_sym.reachable_states_exact, emit_sym.reachable_states_exact);

    // 2. Runtime step output preserves backward-compatible `emitted_events` AND structured `emitted_effects`.
    let init = emit_prog.initial_state();
    let steps = step_all_enabled(&emit_prog, &init);
    let claim = steps
        .into_iter()
        .find(|s| s.emitted_events.contains(&"GrantReward".to_string()))
        .expect("ClaimBounty step");
    assert_eq!(claim.emitted_events, vec!["BountyPaid", "GrantReward"]);
    assert_eq!(
        claim.emitted_effects,
        vec![
            EmittedEffect {
                name: "BountyPaid".into(),
                args: vec![],
            },
            EmittedEffect {
                name: "GrantReward".into(),
                args: vec![
                    EffectArg::Str("scrip".into()),
                    EffectArg::Int(200),
                    EffectArg::Enum {
                        enum_name: "Faction".into(),
                        variant: "Guild".into(),
                    },
                    EffectArg::Region("Dockyard".into()),
                    EffectArg::Bool(true),
                ],
            }
        ]
    );
    assert_eq!(
        claim.emitted_effects[1].to_string(),
        "GrantReward(\"scrip\", 200, Guild, Dockyard, true)"
    );

    // 3. Enter Yarn dialogue and verify parameterized <<emit>> on enter and on choice.
    let dlg_steps = step_all_enabled(&emit_prog, &claim.next_state);
    let enter = dlg_steps
        .into_iter()
        .find(|s| s.emitted_events == vec!["PlayCutscene"])
        .expect("EnterDialogue step");
    assert_eq!(
        enter.emitted_effects,
        vec![EmittedEffect {
            name: "PlayCutscene".into(),
            args: vec![EffectArg::Str("qm_intro".into())],
        }]
    );

    let choice_steps = step_all_enabled(&emit_prog, &enter.next_state);
    let accept = &choice_steps[0];
    assert_eq!(
        accept.emitted_events,
        vec!["AcceptBenefactorArm", "UnlockApparatus"]
    );
    assert_eq!(
        accept.emitted_effects,
        vec![
            EmittedEffect {
                name: "AcceptBenefactorArm".into(),
                args: vec![EffectArg::Str("dockyard_boarding_saber".into())],
            },
            EmittedEffect {
                name: "UnlockApparatus".into(),
                args: vec![EffectArg::Str("tether".into()), EffectArg::Int(3)],
            },
        ]
    );
}

#[test]
fn emit_expression_runtime_error_fails_closed_in_explicit_and_symbolic() {
    let action_err_src = r#"
region R;
state { location: region = R; d: int[0..2] = 0; }
action Boom() {
    emit Bad("x", 10 / d);
}
"#;
    let prog = compile_program(&parse_program(action_err_src).unwrap()).unwrap();
    let exp = check_program(&prog, CheckConfig::default());
    assert!(!exp.overall_pass);
    assert!(exp.runtime_errors[0].detail.contains("DivByZero"));
    assert!(exp.runtime_errors[0].trace_replayed);

    let sym = check_program_symbolic(&prog, SymbolicConfig::default()).unwrap();
    assert!(!sym.overall_pass);
    assert!(sym.runtime_errors[0].detail.contains("DivByZero"));
    assert!(sym.runtime_errors[0].trace_replayed);

    let yarn_err_src = r#"
region R;
state { location: region = R; d: int[0..2] = 0; }
title: Talk
location: R
---
<<emit Bad("y", 10 / d)>>
===
"#;
    let yprog = compile_program(&parse_program(yarn_err_src).unwrap()).unwrap();
    let yexp = check_program(&yprog, CheckConfig::default());
    assert!(!yexp.overall_pass);
    assert!(yexp.runtime_errors[0].detail.contains("DivByZero"));
    assert!(yexp.runtime_errors[0].trace_replayed);

    let ysym = check_program_symbolic(&yprog, SymbolicConfig::default()).unwrap();
    assert!(!ysym.overall_pass);
    assert!(ysym.runtime_errors[0].detail.contains("DivByZero"));
    assert!(ysym.runtime_errors[0].trace_replayed);
}
