use jaquay_checker::{
    CheckConfig, StateGraph, SymbolicConfig, Verdict, check_program, check_program_symbolic,
};
use jaquay_ir::{CompiledProgram, compile_program};
use jaquay_lang::parse_program;
use std::collections::HashSet;

/// Projects explicit `StateGraph` states onto the exact observable ROBBD bisimulation quotient
/// (stripping unobserved `entry_vars` while keeping `vars`, `visited_nodes`, `once_choices`,
/// `visit_counts`, `check_locks`, dialogue cursor position, `entry_measure`, and `saved_measures`).
fn projected_explicit_state_count(prog: &CompiledProgram) -> usize {
    let graph = StateGraph::explore(prog, CheckConfig { max_states: 100_000 });
    assert!(!graph.truncated);
    // Collect `old(var)` ids referenced in dialogue nodes.
    let mut old_ids = Vec::new();
    for n in &prog.nodes {
        if let Some(e) = &n.ensures {
            e.visit_preorder(|node| {
                if let jaquay_ir::IrExpr::OldVar(id) = node
                    && !old_ids.contains(id)
                {
                    old_ids.push(*id);
                }
            });
        }
    }
    old_ids.sort_unstable();

    let mut uniq = HashSet::new();
    for st in &graph.states {
        let dlg_key = st.dialogue.as_ref().map(|d| {
            let ev: Vec<_> = old_ids.iter().map(|&id| d.entry_vars[id as usize]).collect();
            (
                d.node_id,
                d.pc,
                d.detour_stack,
                d.entry_node,
                d.entry_measure,
                d.saved_measures.clone(),
                ev,
            )
        });
        uniq.insert((
            st.vars.clone(),
            st.visited_nodes,
            st.once_choices,
            st.visit_counts.clone(),
            st.check_locks.clone(),
            dlg_key,
        ));
    }
    uniq.len()
}

fn assert_full_parity(src: &str, expect_pass: bool) {
    let prog = compile_program(&parse_program(src).expect("parse")).expect("compile");
    let exp = check_program(&prog, CheckConfig { max_states: 100_000 });
    assert!(!exp.truncated);
    assert_eq!(
        exp.overall_pass, expect_pass,
        "explicit verdict mismatch:\nerrors={:#?}\nprops={:#?}",
        exp.runtime_errors, exp.properties
    );

    let sym = check_program_symbolic(&prog, SymbolicConfig::default())
        .expect("ROBBD symbolic verification should succeed");
    assert_eq!(
        sym.overall_pass, expect_pass,
        "symbolic verdict mismatch:\nerrors={:#?}\nprops={:#?}",
        sym.runtime_errors, sym.properties
    );

    let proj_count = projected_explicit_state_count(&prog);
    assert_eq!(
        sym.reachable_states_exact,
        Some(proj_count as u128),
        "ROBBD reachable state count {:?} != bisimulation-projected explicit count {}",
        sym.reachable_states_exact,
        proj_count
    );

    assert_eq!(exp.runtime_errors.is_empty(), sym.runtime_errors.is_empty());
    for err in exp.runtime_errors.iter().chain(sym.runtime_errors.iter()) {
        assert!(err.trace_replayed, "runtime error trace failed replay: {}", err.detail);
        assert!(!err.trace.is_empty());
    }
    assert_eq!(exp.properties.len(), sym.properties.len());
    for (ep, sp) in exp.properties.iter().zip(sym.properties.iter()) {
        assert_eq!(ep.name, sp.name);
        assert_eq!(
            ep.verdict, sp.verdict,
            "property '{}' explicit {:?} != symbolic {:?}",
            ep.name, ep.verdict, sp.verdict
        );
        if !ep.trace.is_empty() {
            assert!(ep.trace_replayed, "explicit '{}' trace failed replay", ep.name);
        }
        if !sp.trace.is_empty() {
            assert!(sp.trace_replayed, "symbolic '{}' trace failed replay", sp.name);
        }
    }
}

#[test]
fn white_check_lock_reopen_and_exhausted_softlock_parity() {
    // 1. Recoverable White Check: fails at skill=0, locks at watermark 0, reopens at skill=1,
    //    and has an alternate Crowbar bypass if skill maxes out at 1 and fails again.
    let recoverable = r#"
region VaultDoor, Workshop;

state {
    location: region = VaultDoor;
    skill: int[0..1] = 0;
    has_crowbar: bool = false;
    door_open: bool = false;
}

navmap {
    edge VaultDoor <-> Workshop;
}

action TrainSkill() {
    requires location == Workshop && skill < 1;
    modifies skill;
    skill = skill + 1;
}

action GrabCrowbar() {
    requires location == Workshop && !has_crowbar;
    modifies has_crowbar;
    has_crowbar = true;
}

title: ExamineDoor
location: VaultDoor
requires: !door_open
modifies: door_open
---
Narrator: "A heavy brass lock bars the vault."
-> Pick the lock <<white_check PickLock on skill>>
    <<pass>>
        <<set door_open = true>>
    <<fail>>
        Narrator: "The pick snaps; you'll need more skill."
    <<endcheck>>
-> Force with crowbar <<if has_crowbar>>
    <<set door_open = true>>
-> Step back
    <<stop>>
===

reachable DoorOpens: door_open;
no_softlock AlwaysOpenable: AG (EF door_open);
"#;
    assert_full_parity(recoverable, true);

    // 2. Exhausted White Check softlock: NO crowbar fallback! If the player fails PickLock at
    //    skill == 1 (max), watermark is permanently stuck at 1 and door_open becomes unreachable!
    let softlock = r#"
region VaultDoor, Workshop;

state {
    location: region = VaultDoor;
    skill: int[0..1] = 0;
    door_open: bool = false;
}

navmap {
    edge VaultDoor <-> Workshop;
}

action TrainSkill() {
    requires location == Workshop && skill < 1;
    modifies skill;
    skill = skill + 1;
}

title: ExamineDoor
location: VaultDoor
requires: !door_open
modifies: door_open
---
-> Pick the lock <<white_check PickLock on skill>>
    <<pass>>
        <<set door_open = true>>
    <<fail>>
        Narrator: "Stuck."
    <<endcheck>>
-> Step back
    <<stop>>
===

reachable DoorOpens: door_open;
no_softlock AlwaysOpenable: AG (EF door_open);
"#;
    assert_full_parity(softlock, false);
}

#[test]
fn red_check_failure_forward_and_softlock_parity() {
    // Failure-forward Red Check: failing Persuade locks it permanently, but unlocks Bribe path.
    let failure_forward = r#"
region Gate;
state {
    location: region = Gate;
    bribed: bool = false;
    passed_gate: bool = false;
}

title: GuardTalk
location: Gate
requires: !passed_gate
modifies: passed_gate, bribed
---
-> Persuade the guard <<red_check PersuadeGuard>>
    <<pass>>
        <<set passed_gate = true>>
    <<fail>>
        Guard: "Nice try. Pay the toll instead."
    <<endcheck>>
-> Pay toll
    <<set bribed = true>>
    <<set passed_gate = true>>
-> Leave
    <<stop>>
===

reachable GatePassed: passed_gate;
no_softlock AlwaysPassable: AG (EF passed_gate);
"#;
    assert_full_parity(failure_forward, true);

    // Softlock Red Check: failing Persuade leaves no alternative to reach passed_gate.
    let red_softlock = r#"
region Gate;
state {
    location: region = Gate;
    passed_gate: bool = false;
}

title: GuardTalk
location: Gate
requires: !passed_gate
modifies: passed_gate
---
-> Persuade the guard <<red_check PersuadeGuard>>
    <<pass>>
        <<set passed_gate = true>>
    <<fail>>
        Guard: "Never speaking to you again."
    <<endcheck>>
-> Leave
    <<stop>>
===

no_softlock AlwaysPassable: AG (EF passed_gate);
"#;
    assert_full_parity(red_softlock, false);
}

#[test]
fn decreases_measure_passing_and_failing_in_choice_and_detour_loops_parity() {
    // 1. Passing multi-turn Choice-paused loop + detour saving/restoring outer `decreases:` measure!
    let passing_loop = r#"
region Arena;
state {
    location: region = Arena;
    hp: int[0..3] = 3;
    done: bool = false;
}

title: Duel
location: Arena
requires: !done
modifies: hp, done
decreases: hp
---
<<if hp == 0>>
    <<set done = true>>
    <<stop>>
<<endif>>
-> Strike
    <<set hp = hp - 1>>
    <<detour Taunt>>
    <<jump Duel>>
-> Heavy strike <<if hp >= 2>>
    <<set hp = hp - 2>>
    <<jump Duel>>
===

title: Taunt
modifies: hp
---
-> Sneer
    <<return>>
===

reachable DuelEnds: done;
no_softlock AlwaysFinishes: AG (EF done);
"#;
    assert_full_parity(passing_loop, true);

    // 2. Failing non-decreasing loop: stalls without decrementing `hp` -> DecreasesFailed!
    let failing_stall = r#"
region Arena;
state {
    location: region = Arena;
    hp: int[0..2] = 2;
    done: bool = false;
}

title: DuelBug
location: Arena
requires: !done
modifies: hp, done
decreases: hp
---
<<if hp == 0>>
    <<set done = true>>
    <<stop>>
<<endif>>
-> Strike
    <<set hp = hp - 1>>
    <<jump DuelBug>>
-> Stall (BUG: does not decrease hp!)
    <<jump DuelBug>>
===

reachable DuelEnds: done;
"#;
    assert_full_parity(failing_stall, false);

    // 3. Verify failing runtime error mentions `DecreasesFailed` in BOTH explicit and ROBBD.
    let prog = compile_program(&parse_program(failing_stall).unwrap()).unwrap();
    let exp = check_program(&prog, CheckConfig { max_states: 10_000 });
    let sym = check_program_symbolic(&prog, SymbolicConfig::default()).unwrap();
    assert_eq!(exp.runtime_errors[0].verdict, Verdict::Fail);
    assert_eq!(sym.runtime_errors[0].verdict, Verdict::Fail);
    assert!(exp.runtime_errors[0].detail.contains("DecreasesFailed"), "{}", exp.runtime_errors[0].detail);
    assert!(sym.runtime_errors[0].detail.contains("DecreasesFailed"), "{}", sym.runtime_errors[0].detail);
    assert!(exp.runtime_errors[0].trace_replayed);
    assert!(sym.runtime_errors[0].trace_replayed);

    // 4. Failing negative measure: `decreases: hp - 1` hits `-1` when `hp == 0` on loop edge!
    let failing_neg = r#"
region Arena;
state {
    location: region = Arena;
    hp: int[0..2] = 2;
}

title: NegLoop
location: Arena
modifies: hp
decreases: hp - 1
---
<<if hp > 0>>
    <<set hp = hp - 1>>
    <<jump NegLoop>>
<<endif>>
<<stop>>
===
"#;
    assert_full_parity(failing_neg, false);
}
